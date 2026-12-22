// implementations/dj_sweeper/src/main.rs
//
// Untrusted high-speed Rust sweeper, bounded-BFS verifier, and Lean 4 witness
// compiler for the Discrete Jacobian program.
//
// Trust model (strictly stronger than trusted-compiler codegen):
//   Nothing in this Rust binary is in the Trusted Computing Base.
//   Every discovered collision or imported JSON certificate is compiled into
//   explicit finite witnesses (`used`, `bindTbl`, `perm`, `inv`, `maxPerms`)
//   that are independently verified by the zero-dependency Lean 4.36.0 kernel
//   in `proofs/DiscreteJacobian/`.
//
// Zero external crates (`std` only) — builds offline in ~1 second.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

// ============================================================================
// 1. Minimal Self-Contained JSON Parser & Value AST
// ============================================================================

#[derive(Debug, Clone)]
enum Json {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        if let Json::Obj(kvs) = self {
            for (k, v) in kvs {
                if k == key {
                    return Some(v);
                }
            }
        }
        None
    }
    fn as_str(&self) -> Option<&str> {
        if let Json::Str(s) = self { Some(s.as_str()) } else { None }
    }
    fn as_i64(&self) -> Option<i64> {
        if let Json::Num(n) = self { Some(*n) } else { None }
    }
    fn as_bool(&self) -> Option<bool> {
        if let Json::Bool(b) = self { Some(*b) } else { None }
    }
    fn as_arr(&self) -> Option<&[Json]> {
        if let Json::Arr(a) = self { Some(a.as_slice()) } else { None }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { bytes: s.as_bytes(), pos: 0 }
    }
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\n' | b'\r' | b'\t' => self.pos += 1,
                _ => break,
            }
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }
    fn parse_val(&mut self) -> Result<Json, String> {
        let b = self.peek().ok_or("unexpected EOF")?;
        match b {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => Ok(Json::Str(self.parse_str()?)),
            b't' => {
                self.expect_lit(b"true")?;
                Ok(Json::Bool(true))
            }
            b'f' => {
                self.expect_lit(b"false")?;
                Ok(Json::Bool(false))
            }
            b'n' => {
                self.expect_lit(b"null")?;
                Ok(Json::Null)
            }
            b'-' | b'0'..=b'9' => self.parse_num(),
            _ => Err(format!("unexpected byte '{}' at {}", b as char, self.pos)),
        }
    }
    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("expected literal at {}", self.pos))
        }
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".into());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.bytes.get(self.pos).ok_or("eof in escape")?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        _ => out.push(esc as char),
                    }
                }
                _ => out.push(b as char),
            }
        }
        Err("unterminated string".into())
    }
    fn parse_num(&mut self) -> Result<Json, String> {
        self.skip_ws();
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        // Skip optional fractional/exponent part if present
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        let n: i64 = s.split('.').next().unwrap_or("0").parse().map_err(|e: std::num::ParseIntError| e.to_string())?;
        Ok(Json::Num(n))
    }
    fn parse_arr(&mut self) -> Result<Json, String> {
        self.skip_ws();
        self.pos += 1; // '['
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
            }
        }
    }
    fn parse_obj(&mut self) -> Result<Json, String> {
        self.skip_ws();
        self.pos += 1; // '{'
        let mut kvs = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Obj(kvs));
        }
        loop {
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at {}", self.pos));
            }
            self.pos += 1;
            let v = self.parse_val()?;
            kvs.push((k, v));
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Obj(kvs));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
            }
        }
    }
}

fn parse_json(s: &str) -> Result<Json, String> {
    let mut p = JsonParser::new(s);
    p.parse_val()
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            _ => out.push(ch),
        }
    }
    out.push('"');
    out
}

// ============================================================================
// 2. Core Discrete Jacobian Graph / Rewrite Engine (Exact Match to Lean 4)
// ============================================================================

type Edge = (usize, usize);
type State = Vec<Edge>;

#[derive(Debug, Clone)]
struct Rule {
    lhs: Vec<Edge>,
    rhs: Vec<Edge>,
    var_names: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Policy {
    MinSucc,
    MaxSucc,
}

impl Policy {
    fn as_lean(&self) -> &'static str {
        match self {
            Policy::MinSucc => ".minSucc",
            Policy::MaxSucc => ".maxSucc",
        }
    }
    fn as_str(&self) -> &'static str {
        match self {
            Policy::MinSucc => "min-successor",
            Policy::MaxSucc => "max-successor",
        }
    }
}

fn sort_state(s: &[Edge]) -> State {
    let mut out = s.to_vec();
    out.sort();
    out
}

fn active_verts(s: &[Edge]) -> Vec<usize> {
    let mut vs: Vec<usize> = s.iter().flat_map(|&(a, b)| [a, b]).collect();
    vs.sort();
    vs.dedup();
    vs
}

fn max_vert(s: &[Edge]) -> usize {
    s.iter().fold(0usize, |acc, &(a, b)| acc.max(a.max(b)))
}

fn side_vars(es: &[Edge]) -> Vec<usize> {
    active_verts(es)
}

fn rule_fresh_vars(r: &Rule) -> Vec<usize> {
    let lhs_v: BTreeSet<usize> = side_vars(&r.lhs).into_iter().collect();
    side_vars(&r.rhs).into_iter().filter(|v| !lhs_v.contains(v)).collect()
}

fn is_syntactic_d1(r: &Rule) -> bool {
    let rhs_v: BTreeSet<usize> = side_vars(&r.rhs).into_iter().collect();
    side_vars(&r.lhs).into_iter().all(|v| rhs_v.contains(&v))
}

fn map_state(perm: &[usize], s: &[Edge]) -> State {
    let apply = |v: usize| -> usize { perm.get(v).copied().unwrap_or(v) };
    s.iter().map(|&(a, b)| (apply(a), apply(b))).collect()
}

/// Build a total finite permutation table `(perm, inv)` of length `dom_len`
/// from a partial injective map `pairs: (src -> dst)` on vertices `< dom_len`.
fn complete_bijection(pairs: &[(usize, usize)], min_len: usize) -> (Vec<usize>, Vec<usize>) {
    let mut n = min_len;
    for &(a, b) in pairs {
        n = n.max(a + 1).max(b + 1);
    }
    let mut perm = vec![usize::MAX; n];
    let mut used_dst = vec![false; n];
    for &(a, b) in pairs {
        perm[a] = b;
        used_dst[b] = true;
    }
    let mut next_free = 0usize;
    for a in 0..n {
        if perm[a] == usize::MAX {
            while used_dst[next_free] {
                next_free += 1;
            }
            perm[a] = next_free;
            used_dst[next_free] = true;
        }
    }
    let mut inv = vec![0usize; n];
    for (a, &b) in perm.iter().enumerate() {
        inv[b] = a;
    }
    (perm, inv)
}

/// Fast canonical form + achieving bijection `(canon_state, perm, inv)`
/// using image-first branch-and-bound!
fn canonical_with_perm(s: &[Edge]) -> (State, Vec<usize>, Vec<usize>) {
    let vs = active_verts(s);
    let n = vs.len();
    if n == 0 {
        return (vec![], vec![], vec![]);
    }
    let mut best_state: Option<State> = None;
    let mut best_pairs: Vec<(usize, usize)> = Vec::new();
    let max_v = vs.iter().copied().max().unwrap_or(0) + 1;
    let mut pm = vec![usize::MAX; max_v];
    let rem = vs.clone();

    fn dfs(
        s: &[Edge],
        img: usize,
        n: usize,
        pm: &mut [usize],
        rem: &[usize],
        best_state: &mut Option<State>,
        best_pairs: &mut Vec<(usize, usize)>,
    ) {
        // Compute optimistic lower bound
        let mut lb: State = s
            .iter()
            .map(|&(a, b)| {
                let fa = if pm[a] == usize::MAX { img } else { pm[a] };
                let fb = if pm[b] == usize::MAX { img } else { pm[b] };
                (fa, fb)
            })
            .collect();
        lb.sort();
        if let Some(ref best) = best_state {
            if &lb >= best {
                return;
            }
        }
        if img == n {
            *best_state = Some(lb);
            best_pairs.clear();
            for (v, &c) in pm.iter().enumerate() {
                if c != usize::MAX {
                    best_pairs.push((v, c));
                }
            }
            return;
        }
        for i in 0..rem.len() {
            let v = rem[i];
            pm[v] = img;
            let mut next_rem = Vec::with_capacity(rem.len() - 1);
            next_rem.extend_from_slice(&rem[..i]);
            next_rem.extend_from_slice(&rem[i + 1..]);
            dfs(s, img + 1, n, pm, &next_rem, best_state, best_pairs);
            pm[v] = usize::MAX;
        }
    }

    dfs(s, 0, n, &mut pm, &rem, &mut best_state, &mut best_pairs);
    let canon = best_state.unwrap();
    let (perm, inv) = complete_bijection(&best_pairs, max_v);
    (canon, perm, inv)
}

fn canonical(s: &[Edge]) -> State {
    canonical_with_perm(s).0
}

/// Find an explicit bijection `(perm, inv)` such that `sort(map(perm, s)) == sort(t)`.
fn find_iso_perm(s: &[Edge], t: &[Edge]) -> Option<(Vec<usize>, Vec<usize>)> {
    if s.len() != t.len() {
        return None;
    }
    let (cs, ps, _invs) = canonical_with_perm(s);
    let (ct, _pt, invt) = canonical_with_perm(t);
    if cs != ct {
        return None;
    }
    // Compose `invt ∘ ps`: sends s -> cs (= ct) -> t
    let n = ps.len().max(invt.len());
    let apply = |p: &[usize], x: usize| p.get(x).copied().unwrap_or(x);
    let mut perm = vec![0usize; n];
    for x in 0..n {
        perm[x] = apply(&invt, apply(&ps, x));
    }
    let mut inv = vec![0usize; n];
    for (x, &y) in perm.iter().enumerate() {
        inv[y] = x;
    }
    debug_assert_eq!(sort_state(&map_state(&perm, s)), sort_state(t));
    Some((perm, inv))
}

/// Exact match to Lean's `extendBind`
fn extend_bind(bind: &[(usize, usize)], pat: Edge, edge: Edge) -> Option<Vec<(usize, usize)>> {
    let step = |b: &[(usize, usize)], pv: usize, sv: usize| -> Option<Vec<(usize, usize)>> {
        if let Some(&(_, v)) = b.iter().find(|&&(k, _)| k == pv) {
            if v == sv { Some(b.to_vec()) } else { None }
        } else if b.iter().any(|&(_, v)| v == sv) {
            None
        } else {
            let mut nb = Vec::with_capacity(b.len() + 1);
            nb.push((pv, sv));
            nb.extend_from_slice(b);
            Some(nb)
        }
    };
    let b1 = step(bind, pat.0, edge.0)?;
    step(&b1, pat.1, edge.1)
}

/// Exact match to Lean's `enumMatchesAux` (identical enumeration order!)
fn enum_matches_aux(
    s: &[Edge],
    pats: &[Edge],
    used_rev: &[usize],
    bind: &[(usize, usize)],
    out: &mut Vec<(Vec<usize>, Vec<(usize, usize)>)>,
) {
    if pats.is_empty() {
        let mut used = used_rev.to_vec();
        used.reverse();
        out.push((used, bind.to_vec()));
        return;
    }
    let pat = pats[0];
    for (idx, &e) in s.iter().enumerate() {
        if used_rev.contains(&idx) {
            continue;
        }
        if let Some(bind_next) = extend_bind(bind, pat, e) {
            let mut next_used = Vec::with_capacity(used_rev.len() + 1);
            next_used.push(idx);
            next_used.extend_from_slice(used_rev);
            enum_matches_aux(s, &pats[1..], &next_used, &bind_next, out);
        }
    }
}

fn lookup_bind(tbl: &[(usize, usize)], v: usize) -> usize {
    tbl.iter().find(|&&(k, _)| k == v).map(|&(_, val)| val).unwrap_or(v)
}

/// Exact match to Lean's `buildCanonicalResult`
fn build_canonical_result(
    r: &Rule,
    s: &[Edge],
    used: &[usize],
    lhs_bind: &[(usize, usize)],
) -> (State, Vec<(usize, usize)>) {
    let fresh_base = max_vert(s) + 1;
    let fresh_v = rule_fresh_vars(r);
    let mut full_bind = lhs_bind.to_vec();
    for (i, &v) in fresh_v.iter().enumerate() {
        full_bind.push((v, fresh_base + i));
    }
    let mut res: State = s
        .iter()
        .enumerate()
        .filter(|(j, _)| !used.contains(j))
        .map(|(_, &e)| e)
        .collect();
    for &(a, b) in &r.rhs {
        res.push((lookup_bind(&full_bind, a), lookup_bind(&full_bind, b)));
    }
    (res, full_bind)
}

fn all_concrete_successors(r: &Rule, s: &[Edge]) -> Vec<(Vec<usize>, Vec<(usize, usize)>, State)> {
    let mut raw = Vec::new();
    enum_matches_aux(s, &r.lhs, &[], &[], &mut raw);
    raw.into_iter()
        .map(|(used, lhs_bind)| {
            let (res, full_bind) = build_canonical_result(r, s, &used, &lhs_bind);
            (used, full_bind, res)
        })
        .collect()
}

fn canonical_successors(rules: &[Rule], s: &[Edge]) -> BTreeSet<State> {
    let mut out = BTreeSet::new();
    for r in rules {
        for (_, _, succ) in all_concrete_successors(r, s) {
            out.insert(canonical(&succ));
        }
    }
    out
}

fn bounded_unreachable(
    src: &[Edge],
    dst_canon: &[Edge],
    rules: &[Rule],
    max_states: usize,
    max_verts: usize,
) -> bool {
    let src_c = canonical(src);
    if src_c.as_slice() == dst_canon {
        return false;
    }
    let mut seen: HashSet<State> = HashSet::new();
    let mut queue: VecDeque<State> = VecDeque::new();
    seen.insert(src_c.clone());
    queue.push_back(src_c);
    while let Some(st) = queue.pop_front() {
        if seen.len() >= max_states {
            break;
        }
        if active_verts(&st).len() > max_verts {
            continue;
        }
        for img in canonical_successors(rules, &st) {
            if img.as_slice() == dst_canon {
                return false;
            }
            if seen.len() < max_states && seen.insert(img.clone()) {
                queue.push_back(img);
            }
        }
    }
    true
}

fn has_semantic_d1_violation(r: &Rule, s: &[Edge]) -> bool {
    let rev = Rule {
        lhs: r.rhs.clone(),
        rhs: r.lhs.clone(),
        var_names: r.var_names.clone(),
    };
    for (used, full_bind, res) in all_concrete_successors(r, s) {
        let keep_len = s.len() - used.len();
        let co_idx: BTreeSet<usize> = (keep_len..res.len()).collect();
        let mut preds: BTreeSet<State> = BTreeSet::new();
        for (rev_used, _, pred) in all_concrete_successors(&rev, &res) {
            let set_u: BTreeSet<usize> = rev_used.iter().copied().collect();
            if set_u == co_idx {
                preds.insert(canonical(&pred));
                if preds.len() > 1 {
                    let _ = full_bind;
                    return true;
                }
            }
        }
    }
    false
}

// ============================================================================
// 3. Parsing Certificate / Rule JSONs
// ============================================================================

fn parse_state_json(v: &Json) -> Result<State, String> {
    let arr = v.as_arr().ok_or("state not array")?;
    let mut out = Vec::with_capacity(arr.len());
    for e in arr {
        let ea = e.as_arr().ok_or("edge not array")?;
        if ea.len() != 2 {
            return Err("only arity-2 edges supported".into());
        }
        out.push((
            ea[0].as_i64().ok_or("edge[0] not int")? as usize,
            ea[1].as_i64().ok_or("edge[1] not int")? as usize,
        ));
    }
    Ok(out)
}

fn parse_rule_json(v: &Json) -> Result<Rule, String> {
    let pair = v.as_arr().ok_or("rule not array")?;
    if pair.len() != 2 {
        return Err("rule must be [lhs, rhs]".into());
    }
    let mut var_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut var_names: Vec<String> = Vec::new();
    let parse_side = |side: &Json,
                      vm: &mut BTreeMap<String, usize>,
                      vn: &mut Vec<String>|
     -> Result<Vec<Edge>, String> {
        let arr = side.as_arr().ok_or("rule side not array")?;
        let mut out = Vec::with_capacity(arr.len());
        for e in arr {
            let ea = e.as_arr().ok_or("pat edge not array")?;
            if ea.len() != 2 {
                return Err("only binary pattern edges supported".into());
            }
            let mut ids = [0usize; 2];
            for k in 0..2 {
                let name = if let Some(s) = ea[k].as_str() {
                    s.to_string()
                } else if let Some(n) = ea[k].as_i64() {
                    format!("v{}", n)
                } else {
                    return Err("invalid var".into());
                };
                let next_id = vm.len();
                let id = *vm.entry(name.clone()).or_insert_with(|| {
                    vn.push(name);
                    next_id
                });
                ids[k] = id;
            }
            out.push((ids[0], ids[1]));
        }
        Ok(out)
    };
    let lhs = parse_side(&pair[0], &mut var_map, &mut var_names)?;
    let rhs = parse_side(&pair[1], &mut var_map, &mut var_names)?;
    Ok(Rule { lhs, rhs, var_names })
}

// ============================================================================
// 4. Lean 4 Witness Emission Helpers
// ============================================================================

#[derive(Debug, Clone)]
struct StepWitnessData {
    used: Vec<usize>,
    bind_tbl: Vec<(usize, usize)>,
    perm: Vec<usize>,
    inv: Vec<usize>,
}

fn find_step_witness(r: &Rule, src: &[Edge], target: &[Edge]) -> Option<StepWitnessData> {
    for (used, full_bind, res) in all_concrete_successors(r, src) {
        if let Some((perm, inv)) = find_iso_perm(&res, target) {
            return Some(StepWitnessData {
                used,
                bind_tbl: full_bind,
                perm,
                inv,
            });
        }
    }
    None
}

fn fmt_nat_list(xs: &[usize]) -> String {
    let inner: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", inner.join(", "))
}

fn fmt_pair_list(xs: &[(usize, usize)]) -> String {
    let inner: Vec<String> = xs.iter().map(|(a, b)| format!("({}, {})", a, b)).collect();
    format!("[{}]", inner.join(", "))
}

fn fmt_step_witness(w: &StepWitnessData) -> String {
    format!(
        "{{ used := {}, bindTbl := {}, perm := {}, inv := {} }}",
        fmt_nat_list(&w.used),
        fmt_pair_list(&w.bind_tbl),
        fmt_nat_list(&w.perm),
        fmt_nat_list(&w.inv)
    )
}

fn fmt_perm_witness(p: &[usize], inv: &[usize]) -> String {
    format!("{{ perm := {}, inv := {} }}", fmt_nat_list(p), fmt_nat_list(inv))
}

fn to_pascal_ident(stem: &str) -> String {
    let mut out = String::new();
    for part in stem.split(|c: char| !c.is_ascii_alphanumeric()) {
        if part.is_empty() {
            continue;
        }
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false) {
        out.insert(0, 'C');
    }
    out
}

struct EmittedCert {
    id: String,
    module_name: String,
    theorem_name: String,
    kind: String,
    policy: String,
    d1: bool,
    d3: bool,
    source_path: String,
    bfs_status: String,
    lean_indep_kind: String,
}

fn build_closed_cone_side(
    r: &Rule,
    src: &[Edge],
    forbid: &[Edge],
    max_cone: usize,
) -> Option<(String, String)> {
    let c_forbid = canonical(forbid);
    let mut cone_states: Vec<State> = Vec::new();
    let mut cone_idx: HashMap<State, usize> = HashMap::new();
    let mut q: VecDeque<State> = VecDeque::new();

    for (_, _, t0) in all_concrete_successors(r, src) {
        let ct = canonical(&t0);
        if ct == c_forbid {
            return None;
        }
        if !cone_idx.contains_key(&ct) {
            if cone_states.len() >= max_cone {
                return None;
            }
            let idx = cone_states.len();
            cone_idx.insert(ct.clone(), idx);
            cone_states.push(ct.clone());
            q.push_back(ct);
        }
    }
    while let Some(cur) = q.pop_front() {
        for (_, _, t0) in all_concrete_successors(r, &cur) {
            let ct = canonical(&t0);
            if ct == c_forbid {
                return None;
            }
            if !cone_idx.contains_key(&ct) {
                if cone_states.len() >= max_cone {
                    return None;
                }
                let idx = cone_states.len();
                cone_idx.insert(ct.clone(), idx);
                cone_states.push(ct.clone());
                q.push_back(ct);
            }
        }
    }

    let build_map = |st: &[Edge]| -> Option<String> {
        let mut entries = Vec::new();
        for (_, _, t0) in all_concrete_successors(r, st) {
            let ct = canonical(&t0);
            let &idx = cone_idx.get(&ct)?;
            let (p, inv) = find_iso_perm(&cone_states[idx], &t0)?;
            entries.push(format!("({}, {})", idx, fmt_perm_witness(&p, &inv)));
        }
        Some(format!("[{}]", entries.join(", ")))
    };

    let src_map = build_map(src)?;
    let mut cone_entries = Vec::new();
    for cst in &cone_states {
        let smap = build_map(cst)?;
        cone_entries.push(format!(
            "{{ state := {}, succMap := {} }}",
            fmt_pair_list(cst),
            smap
        ));
    }
    Some((format!("[{}]", cone_entries.join(", ")), src_map))
}

fn build_indep_witness_lean(
    r: &Rule,
    s1: &[Edge],
    s2: &[Edge],
) -> Result<(String, &'static str), String> {
    if is_syntactic_d1(r) && !rule_fresh_vars(r).is_empty() && active_verts(s1).len() == active_verts(s2).len() {
        return Ok((".freshVars".to_string(), "UNCOND_FRESH_VARS"));
    }
    if r.lhs.len() < r.rhs.len() && s1.len() == s2.len() {
        return Ok((".edgeGrowth".to_string(), "UNCOND_EDGE_GROWTH"));
    }
    let c1 = canonical(s1);
    let c2 = canonical(s2);
    let term_side = |src: &[Edge], forbid_c: &[Edge]| -> bool {
        all_concrete_successors(r, src).into_iter().all(|(_, _, t)| {
            canonical(&t).as_slice() != forbid_c && all_concrete_successors(r, &t).is_empty()
        })
    };
    if term_side(s1, &c2) && term_side(s2, &c1) {
        return Ok((".terminal".to_string(), "UNCOND_TERMINAL_SUCCS"));
    }
    if let (Some((cone1, map1)), Some((cone2, map2))) = (
        build_closed_cone_side(r, s1, s2, 32),
        build_closed_cone_side(r, s2, s1, 32),
    ) {
        return Ok((
            format!(".closedCone {} {} {} {}", cone1, map1, cone2, map2),
            "UNCOND_CLOSED_CONE",
        ));
    }
    Err("Could not construct unconditional Lean independence witness for state pair".into())
}

fn emit_r1_lean(
    mod_name: &str,
    thm_name: &str,
    source_desc: &str,
    r: &Rule,
    policy: Policy,
    s1: &[Edge],
    s2: &[Edge],
    w_canon: &[Edge],
) -> Result<(String, bool, bool, &'static str), String> {
    let d1 = is_syntactic_d1(r);
    let d3 = d1 && r.lhs.len() == r.rhs.len() && rule_fresh_vars(r).is_empty();
    let step1 = find_step_witness(r, s1, w_canon)
        .ok_or_else(|| format!("{}: no step witness from state1 to claimed_image", mod_name))?;
    let step2 = find_step_witness(r, s2, w_canon)
        .ok_or_else(|| format!("{}: no step witness from state2 to claimed_image", mod_name))?;
    let (indep_lean, indep_kind) = build_indep_witness_lean(r, s1, s2)
        .map_err(|e| format!("{}: {}", mod_name, e))?;

    let mut max_perms1 = Vec::new();
    let mut max_perms2 = Vec::new();
    if policy == Policy::MaxSucc {
        for (_, _, t0) in all_concrete_successors(r, s1) {
            let (ct, p, inv) = canonical_with_perm(&t0);
            if ct.as_slice() > w_canon {
                return Err(format!("{}: s1 has successor > claimed_image under maxSucc", mod_name));
            }
            max_perms1.push((p, inv));
        }
        for (_, _, t0) in all_concrete_successors(r, s2) {
            let (ct, p, inv) = canonical_with_perm(&t0);
            if ct.as_slice() > w_canon {
                return Err(format!("{}: s2 has successor > claimed_image under maxSucc", mod_name));
            }
            max_perms2.push((p, inv));
        }
    }

    let mp1_str = max_perms1
        .iter()
        .map(|(p, inv)| fmt_perm_witness(p, inv))
        .collect::<Vec<_>>()
        .join(", ");
    let mp2_str = max_perms2
        .iter()
        .map(|(p, inv)| fmt_perm_witness(p, inv))
        .collect::<Vec<_>>()
        .join(", ");

    let (thm_type, sound_fn) = if d3 {
        ("ValidD3R1Collision", "checkD3R1Collision_sound")
    } else if d1 {
        ("ValidD1R1Collision", "checkD1R1Collision_sound")
    } else {
        ("ValidR1Collision", "checkR1Collision_sound")
    };

    let extra_neg_d1 = if !d1 {
        format!(
            "\ntheorem {}_not_d1 : ¬ IsSyntacticD1 rule := by\n  intro h\n  have hc := (checkSyntacticD1_iff rule).mpr h\n  exact Bool.noConfusion hc\n",
            thm_name
        )
    } else {
        String::new()
    };

    let lean = format!(
        "/-
  Auto-generated by `dj_sweeper` from {source_desc}.
  Certifies: non-isomorphism, UNCONDITIONAL infinite-depth independence ({indep_kind}),
  global Semantic D1 (when D1), exact D3 census-preservation (when D3), canonical image,
  step legality, and universal policy optimality in the Lean 4.36.0 kernel.
-/
import DiscreteJacobian.Witness

namespace DiscreteJacobian.Certs.{mod_name}

def rule : Rule := {{ lhs := {lhs}, rhs := {rhs} }}
def state1 : State := {s1}
def state2 : State := {s2}
def image : State := {img}

def witness : R1Witness := {{
  step1 := {st1}
  step2 := {st2}
  indep := {indep}
  maxPerms1 := [{mp1}]
  maxPerms2 := [{mp2}]
}}

theorem {thm_name} : {thm_type} rule {pol} state1 state2 image :=
  {sound_fn} rule {pol} state1 state2 image witness (by decide)
{extra}
end DiscreteJacobian.Certs.{mod_name}
",
        source_desc = source_desc,
        indep_kind = indep_kind,
        mod_name = mod_name,
        lhs = fmt_pair_list(&r.lhs),
        rhs = fmt_pair_list(&r.rhs),
        s1 = fmt_pair_list(s1),
        s2 = fmt_pair_list(s2),
        img = fmt_pair_list(w_canon),
        st1 = fmt_step_witness(&step1),
        st2 = fmt_step_witness(&step2),
        indep = indep_lean,
        mp1 = mp1_str,
        mp2 = mp2_str,
        thm_name = thm_name,
        thm_type = thm_type,
        pol = policy.as_lean(),
        sound_fn = sound_fn,
        extra = extra_neg_d1,
    );
    Ok((lean, d1, d3, indep_kind))
}

fn emit_r2_lean(
    mod_name: &str,
    thm_name: &str,
    source_desc: &str,
    r: &Rule,
    seed1: &[Edge],
    seed2: &[Edge],
    path1: &[State],
    path2: &[State],
    witness_state: &[Edge],
) -> Result<(String, &'static str), String> {
    let build_steps = |path: &[State]| -> Result<Vec<(State, StepWitnessData)>, String> {
        let mut out = Vec::new();
        for i in 0..path.len() - 1 {
            let sw = find_step_witness(r, &path[i], &path[i + 1])
                .ok_or_else(|| format!("{}: illegal R2 path step {}", mod_name, i))?;
            out.push((path[i + 1].clone(), sw));
        }
        Ok(out)
    };
    let steps1 = build_steps(path1)?;
    let steps2 = build_steps(path2)?;
    let (indep_lean, indep_kind) = build_indep_witness_lean(r, seed1, seed2)
        .map_err(|e| format!("{}: {}", mod_name, e))?;
    let fmt_steps = |steps: &[(State, StepWitnessData)]| -> String {
        steps
            .iter()
            .map(|(st, sw)| {
                format!(
                    "{{ nextState := {}, step := {} }}",
                    fmt_pair_list(st),
                    fmt_step_witness(sw)
                )
            })
            .collect::<Vec<_>>()
            .join(",\n    ")
    };

    let lean = format!(
        "/-
  Auto-generated by `dj_sweeper` from {source_desc}.
  Certifies global Semantic D1, distinct seeds, UNCONDITIONAL mutual unreachability
  ({indep_kind}, which also entails seed1/seed2 non-1-step reachability), legal multi-step
  paths (>=2 steps), AND full cumulative cross-depth CR11 disjointness (< max k1 k2) in the
  Lean 4.36.0 kernel.
-/
import DiscreteJacobian.Witness

namespace DiscreteJacobian.Certs.{mod_name}

def rule : Rule := {{ lhs := {lhs}, rhs := {rhs} }}
def seed1 : State := {s1}
def seed2 : State := {s2}
def mergeWitness : State := {w}

def witness : R2Witness := {{
  path1 := [
    {p1}
  ]
  path2 := [
    {p2}
  ]
  indep := {indep}
}}

theorem {thm_name} : ValidR2DeepMerge rule {k1} {k2} seed1 seed2 mergeWitness :=
  checkR2DeepMerge_sound rule seed1 seed2 mergeWitness witness (by decide)

end DiscreteJacobian.Certs.{mod_name}
",
        source_desc = source_desc,
        indep_kind = indep_kind,
        mod_name = mod_name,
        lhs = fmt_pair_list(&r.lhs),
        rhs = fmt_pair_list(&r.rhs),
        s1 = fmt_pair_list(seed1),
        s2 = fmt_pair_list(seed2),
        w = fmt_pair_list(witness_state),
        p1 = fmt_steps(&steps1),
        p2 = fmt_steps(&steps2),
        indep = indep_lean,
        thm_name = thm_name,
        k1 = steps1.len(),
        k2 = steps2.len(),
    );
    Ok((lean, indep_kind))
}

// ============================================================================
// 5. Subcommand: compile-certs (All existing phase1/*.json -> Lean 4 + Registry)
// ============================================================================

fn cmd_compile_certs(phase1_dir: &Path, proofs_dir: &Path, specs_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let certs_lean_dir = proofs_dir.join("DiscreteJacobian").join("Certs");
    fs::create_dir_all(&certs_lean_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(specs_dir).map_err(|e| e.to_string())?;

    let mut json_files: Vec<PathBuf> = fs::read_dir(phase1_dir)
        .map_err(|e| e.to_string())?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("json"))
        .collect();
    json_files.sort();

    let mut emitted: Vec<EmittedCert> = Vec::new();
    let mut neg_d1_theorems: Vec<String> = Vec::new();

    for path in &json_files {
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let mod_name = to_pascal_ident(stem);
        let thm_name = format!("{}_certified", stem.replace('-', "_"));
        let raw = fs::read_to_string(path).map_err(|e| e.to_string())?;
        let val = parse_json(&raw)?;
        let kind = val.get("kind").and_then(|v| v.as_str()).ok_or("missing kind")?;
        let rules_arr = val.get("rules").and_then(|v| v.as_arr()).ok_or("missing rules")?;
        if rules_arr.len() != 1 {
            return Err(format!("{}: expected 1 rule", stem));
        }
        let rule = parse_rule_json(&rules_arr[0])?;

        match kind {
            "R1-collision" => {
                let pol_s = val.get("policy").and_then(|v| v.as_str()).ok_or("missing policy")?;
                let policy = match pol_s {
                    "min-successor" => Policy::MinSucc,
                    "max-successor" => Policy::MaxSucc,
                    _ => return Err(format!("{}: unknown policy {}", stem, pol_s)),
                };
                let s1 = parse_state_json(val.get("state1").ok_or("missing state1")?)?;
                let s2 = parse_state_json(val.get("state2").ok_or("missing state2")?)?;
                let claimed = parse_state_json(val.get("claimed_image").ok_or("missing claimed_image")?)?;
                let w_canon = canonical(&claimed);

                // Always run Rust bounded-BFS independence audit (never skip unbounded certs!)
                let (ms, mv) = if let Some(b) = val.get("independence_bounds") {
                    (
                        b.get("max_states").and_then(|x| x.as_i64()).unwrap_or(2000) as usize,
                        b.get("max_verts").and_then(|x| x.as_i64()).unwrap_or(7) as usize,
                    )
                } else if let Some(b) = val.get("reachability").and_then(|r| r.get("bounds")) {
                    (
                        b.get("max_states").and_then(|x| x.as_i64()).unwrap_or(2000) as usize,
                        b.get("max_verts").and_then(|x| x.as_i64()).unwrap_or(7) as usize,
                    )
                } else {
                    (2000usize, 7usize)
                };
                let c1 = canonical(&s1);
                let c2 = canonical(&s2);
                let u12 = bounded_unreachable(&s1, &c2, &[rule.clone()], ms, mv);
                let u21 = bounded_unreachable(&s2, &c1, &[rule.clone()], ms, mv);
                let bfs_status = if u12 && u21 {
                    format!("INDEPENDENT (BFS {},{})", ms, mv)
                } else {
                    return Err(format!("{}: BFS independence failed ({}, {})", stem, u12, u21));
                };

                // Enforce Semantic D1 check on both preimage states for every D1 rule
                if is_syntactic_d1(&rule) {
                    if has_semantic_d1_violation(&rule, &s1) || has_semantic_d1_violation(&rule, &s2) {
                        return Err(format!("{}: semantic D1 violation on s1/s2!", stem));
                    }
                }

                let (lean_src, d1, d3, indep_kind) = emit_r1_lean(
                    &mod_name,
                    &thm_name,
                    &format!("phase1/{}.json", stem),
                    &rule,
                    policy,
                    &s1,
                    &s2,
                    &w_canon,
                )?;
                fs::write(certs_lean_dir.join(format!("{}.lean", mod_name)), lean_src)
                    .map_err(|e| e.to_string())?;
                if !d1 {
                    neg_d1_theorems.push(format!(
                        "DiscreteJacobian.Certs.{}.{}_not_d1",
                        mod_name, thm_name
                    ));
                }
                emitted.push(EmittedCert {
                    id: stem.to_string(),
                    module_name: mod_name,
                    theorem_name: thm_name,
                    kind: kind.to_string(),
                    policy: policy.as_str().to_string(),
                    d1,
                    d3,
                    source_path: format!("phase1/{}.json", stem),
                    bfs_status,
                    lean_indep_kind: indep_kind.to_string(),
                });
            }
            "R2-deep-merge" => {
                let seed1 = parse_state_json(val.get("seed1").ok_or("missing seed1")?)?;
                let seed2 = parse_state_json(val.get("seed2").ok_or("missing seed2")?)?;
                let witness = parse_state_json(val.get("witness").ok_or("missing witness")?)?;
                let parse_path = |k: &str| -> Result<Vec<State>, String> {
                    val.get(k)
                        .and_then(|v| v.as_arr())
                        .ok_or_else(|| format!("missing {}", k))?
                        .iter()
                        .map(parse_state_json)
                        .collect()
                };
                let p1 = parse_path("path1")?;
                let p2 = parse_path("path2")?;
                let (ms, mv) = if let Some(b) = val.get("reachability_bounds") {
                    (
                        b.get("max_states").and_then(|x| x.as_i64()).unwrap_or(2000) as usize,
                        b.get("max_verts").and_then(|x| x.as_i64()).unwrap_or(7) as usize,
                    )
                } else {
                    (2000usize, 7usize)
                };
                let c1 = canonical(&seed1);
                let c2 = canonical(&seed2);
                let u12 = bounded_unreachable(&seed1, &c2, &[rule.clone()], ms, mv);
                let u21 = bounded_unreachable(&seed2, &c1, &[rule.clone()], ms, mv);
                let bfs_status = if u12 && u21 {
                    format!("INDEPENDENT (BFS {},{})", ms, mv)
                } else {
                    return Err(format!("{}: R2 BFS reachability failed", stem));
                };
                if is_syntactic_d1(&rule) {
                    if has_semantic_d1_violation(&rule, &seed1) || has_semantic_d1_violation(&rule, &seed2) {
                        return Err(format!("{}: semantic D1 violation on seed1/seed2!", stem));
                    }
                }

                let (lean_src, indep_kind) = emit_r2_lean(
                    &mod_name,
                    &thm_name,
                    &format!("phase1/{}.json", stem),
                    &rule,
                    &seed1,
                    &seed2,
                    &p1,
                    &p2,
                    &witness,
                )?;
                fs::write(certs_lean_dir.join(format!("{}.lean", mod_name)), lean_src)
                    .map_err(|e| e.to_string())?;
                emitted.push(EmittedCert {
                    id: stem.to_string(),
                    module_name: mod_name,
                    theorem_name: thm_name,
                    kind: kind.to_string(),
                    policy: "multiway".to_string(),
                    d1: is_syntactic_d1(&rule),
                    d3: is_syntactic_d1(&rule) && rule.lhs.len() == rule.rhs.len() && rule_fresh_vars(&rule).is_empty(),
                    source_path: format!("phase1/{}.json", stem),
                    bfs_status,
                    lean_indep_kind: indep_kind.to_string(),
                });
            }
            _ => return Err(format!("{}: unknown kind {}", stem, kind)),
        }
    }

    // Write AllCerts.lean
    let mut all_certs_src = String::from(
        "/- Auto-generated index importing every Lean 4 kernel-verified certificate. -/\n",
    );
    for c in &emitted {
        all_certs_src.push_str(&format!("import DiscreteJacobian.Certs.{}\n", c.module_name));
    }
    fs::write(
        proofs_dir.join("DiscreteJacobian").join("AllCerts.lean"),
        all_certs_src,
    )
    .map_err(|e| e.to_string())?;

    // Update DiscreteJacobian.lean root to include GlobalRigidity + Q5MinCoherence + AllCerts + Q5PolicySeparation
    fs::write(
        proofs_dir.join("DiscreteJacobian.lean"),
        "import DiscreteJacobian.Semantics\nimport DiscreteJacobian.Canonical\nimport DiscreteJacobian.Witness\nimport DiscreteJacobian.GlobalRigidity\nimport DiscreteJacobian.Q5MinCoherence\nimport DiscreteJacobian.AllCerts\nimport DiscreteJacobian.Q5PolicySeparation\n",
    )
    .map_err(|e| e.to_string())?;

    // Write VerifyAxioms.lean
    let mut va = String::from(
        "import DiscreteJacobian\n\n\
         -- Kernel Axiom Audit: prints every axiom depended upon by every generic soundness\n\
         -- theorem, global rigidity / Q5 theorem, AND every certified collision/deep-merge theorem.\n\
         -- Zero `sorryAx`, zero `Lean.ofReduceBool` (no `native_decide`), zero custom axioms.\n\
         #print axioms DiscreteJacobian.checkR1Collision_sound\n\
         #print axioms DiscreteJacobian.checkD1R1Collision_sound\n\
         #print axioms DiscreteJacobian.checkD3R1Collision_sound\n\
         #print axioms DiscreteJacobian.checkR2DeepMerge_sound\n\
         #print axioms DiscreteJacobian.checkGloballySemanticD1_sound\n\
         #print axioms DiscreteJacobian.checkUncondIndep_sound\n\
         #print axioms DiscreteJacobian.d3Strict_preserves_counts\n\
         #print axioms DiscreteJacobian.checkIsCanonical_sound\n\
         #print axioms DiscreteJacobian.stepIso_mem_allConcreteSuccessors\n\
         #print axioms DiscreteJacobian.all_25_orbit_replay_holdouts_globally_no_independent_collision\n\
         #print axioms DiscreteJacobian.holdout_49_globally_injective\n\
         #print axioms DiscreteJacobian.isFMinImage_unique\n\
         #print axioms DiscreteJacobian.grower_loop_head_fmin_globally_injective\n\
         #print axioms DiscreteJacobian.grower_loop_tail_fmin_globally_injective\n\
         #print axioms DiscreteJacobian.grower_double_edge_fmin_globally_injective\n\
         #print axioms DiscreteJacobian.grower_pend_out_fmin_globally_injective\n\
         #print axioms DiscreteJacobian.grower_pend_in_fmin_globally_injective\n\
         #print axioms DiscreteJacobian.q5_all_five_growers_fmin_globally_injective\n\
         #print axioms DiscreteJacobian.q5_growers_fmin_nonvacuous\n\
         #print axioms DiscreteJacobian.q5_min_vs_max_policy_separation\n\n",
    );
    for c in &emitted {
        va.push_str(&format!(
            "#print axioms DiscreteJacobian.Certs.{}.{}\n",
            c.module_name, c.theorem_name
        ));
    }
    for t in &neg_d1_theorems {
        va.push_str(&format!("#print axioms {}\n", t));
    }
    va.push_str(&format!(
        "\ndef main : IO Unit := do\n  IO.println \"[Lean 4.36.0 Kernel Verified] {} certified theorems + 20 core/global/Q5 theorems built.\"\n",
        emitted.len() + neg_d1_theorems.len()
    ));
    fs::write(proofs_dir.join("VerifyAxioms.lean"), va).map_err(|e| e.to_string())?;

    // Write specifications/registry.json (phase1 base; pipeline appends SweepSplice54 + Holdouts)
    let mut reg = String::from("{\n  \"schema_version\": \"1.1.0\",\n  \"certified_count\": ");
    reg.push_str(&emitted.len().to_string());
    reg.push_str(",\n  \"certificates\": [\n");
    for (i, c) in emitted.iter().enumerate() {
        reg.push_str(&format!(
            "    {{\"id\": {}, \"kind\": {}, \"policy\": {}, \"semantic_d1\": {}, \"d3_strict\": {}, \"lean_independence\": {}, \"source\": {}, \"lean_module\": {}, \"lean_theorem\": {}, \"bfs_independence\": {}}}",
            json_escape(&c.id),
            json_escape(&c.kind),
            json_escape(&c.policy),
            c.d1,
            c.d3,
            json_escape(&c.lean_indep_kind),
            json_escape(&c.source_path),
            json_escape(&format!("DiscreteJacobian.Certs.{}", c.module_name)),
            json_escape(&c.theorem_name),
            json_escape(&c.bfs_status),
        ));
        if i + 1 < emitted.len() {
            reg.push(',');
        }
        reg.push('\n');
    }
    reg.push_str("  ]\n}\n");
    fs::write(specs_dir.join("registry.json"), reg).map_err(|e| e.to_string())?;

    println!(
        "[dj_sweeper] Compiled & audited {} certificates in {:.1} ms",
        emitted.len(),
        t0.elapsed().as_secs_f64() * 1000.0
    );
    for c in &emitted {
        println!(
            "  OK {:26} | {:13} | {:13} | d1={:<5} d3={:<5} | {:21} | {}",
            c.id, c.kind, c.policy, c.d1, c.d3, c.lean_indep_kind, c.bfs_status
        );
    }
    Ok(())
}

// ============================================================================
// 6. Subcommand: sweep (Live Exhaustive Sweep from Spec -> JSON + Lean 4!)
// ============================================================================

fn enumerate_canonical_graphs(
    n_verts: usize,
    n_edges: usize,
    allow_multi: bool,
) -> Vec<State> {
    let mut all_edges = Vec::with_capacity(n_verts * n_verts);
    for a in 0..n_verts {
        for b in 0..n_verts {
            all_edges.push((a, b));
        }
    }
    let mut seen: BTreeSet<State> = BTreeSet::new();
    let mut cur: State = Vec::with_capacity(n_edges);

    fn rec(
        start_idx: usize,
        rem_edges: usize,
        all_edges: &[Edge],
        n_verts: usize,
        allow_multi: bool,
        cur: &mut State,
        seen: &mut BTreeSet<State>,
    ) {
        if rem_edges == 0 {
            if active_verts(cur).len() == n_verts {
                seen.insert(canonical(cur));
            }
            return;
        }
        for i in start_idx..all_edges.len() {
            cur.push(all_edges[i]);
            let next_start = if allow_multi { i } else { i + 1 };
            rec(next_start, rem_edges - 1, all_edges, n_verts, allow_multi, cur, seen);
            cur.pop();
        }
    }

    rec(0, n_edges, &all_edges, n_verts, allow_multi, &mut cur, &mut seen);
    seen.into_iter().collect()
}

fn cmd_sweep(spec_path: &Path, emit_lean_path: Option<&Path>, emit_json_path: Option<&Path>) -> Result<(), String> {
    let t0 = Instant::now();
    let raw = fs::read_to_string(spec_path).map_err(|e| e.to_string())?;
    let val = parse_json(&raw)?;
    let name = val.get("name").and_then(|v| v.as_str()).unwrap_or("sweep_rule");
    let rule = parse_rule_json(val.get("rule").ok_or("spec missing 'rule'")?)?;
    let pol_s = val.get("policy").and_then(|v| v.as_str()).unwrap_or("min-successor");
    let policy = match pol_s {
        "min-successor" => Policy::MinSucc,
        "max-successor" => Policy::MaxSucc,
        _ => return Err(format!("unknown policy {}", pol_s)),
    };
    let n_verts = val.get("num_verts").and_then(|v| v.as_i64()).unwrap_or(4) as usize;
    let n_edges = val.get("num_edges").and_then(|v| v.as_i64()).unwrap_or(3) as usize;
    let allow_multi = val.get("allow_multigraph").and_then(|v| v.as_bool()).unwrap_or(false);
    let max_bfs_states = val.get("bfs_max_states").and_then(|v| v.as_i64()).unwrap_or(2000) as usize;
    let max_bfs_verts = val.get("bfs_max_verts").and_then(|v| v.as_i64()).unwrap_or(7) as usize;

    let d1 = is_syntactic_d1(&rule);
    println!(
        "[dj_sweeper sweep] spec='{}' |V|={} |E|={} multi={} policy={} syntactic_d1={}",
        name, n_verts, n_edges, allow_multi, pol_s, d1
    );

    let states = enumerate_canonical_graphs(n_verts, n_edges, allow_multi);
    println!("  Enumerated {} canonical states in {:.1} ms", states.len(), t0.elapsed().as_secs_f64() * 1000.0);

    // Semantic D1 check across swept tier
    let sem_d1_violations = states.iter().filter(|s| has_semantic_d1_violation(&rule, s)).count();
    println!("  Semantic D1 violations on tier: {}", sem_d1_violations);

    let mut fibers: HashMap<State, Vec<State>> = HashMap::new();
    for s in &states {
        let succs = canonical_successors(&[rule.clone()], s);
        if succs.is_empty() {
            continue;
        }
        let img = match policy {
            Policy::MinSucc => succs.iter().next().unwrap().clone(),
            Policy::MaxSucc => succs.iter().next_back().unwrap().clone(),
        };
        fibers.entry(img).or_default().push(s.clone());
    }

    let mut indep_hits: Vec<(State, State, State)> = Vec::new();
    let mut downstream_hits = 0usize;
    let mut orbit_hits = 0usize;

    for (img, preimages) in &fibers {
        if preimages.len() < 2 {
            continue;
        }
        for i in 0..preimages.len() {
            for j in (i + 1)..preimages.len() {
                let s1 = &preimages[i];
                let s2 = &preimages[j];
                let u12 = bounded_unreachable(s1, s2, &[rule.clone()], max_bfs_states, max_bfs_verts);
                let u21 = bounded_unreachable(s2, s1, &[rule.clone()], max_bfs_states, max_bfs_verts);
                match (u12, u21) {
                    (true, true) => indep_hits.push((s1.clone(), s2.clone(), img.clone())),
                    (false, false) => orbit_hits += 1,
                    _ => downstream_hits += 1,
                }
            }
        }
    }
    indep_hits.sort();

    println!(
        "  Collisions found in {:.1} ms: INDEPENDENT={} DOWNSTREAM={} ORBIT={}",
        t0.elapsed().as_secs_f64() * 1000.0,
        indep_hits.len(),
        downstream_hits,
        orbit_hits
    );

    if let Some((s1, s2, img)) = indep_hits.first() {
        println!("  First INDEPENDENT collision:");
        println!("    state1 = {:?}", s1);
        println!("    state2 = {:?}", s2);
        println!("    image  = {:?}", img);

        if let Some(jpath) = emit_json_path {
            let fmt_e_json = |es: &[Edge]| -> String {
                let parts: Vec<String> = es.iter().map(|(a, b)| format!("[{}, {}]", a, b)).collect();
                format!("[{}]", parts.join(", "))
            };
            let fmt_r_side = |es: &[Edge]| -> String {
                let parts: Vec<String> = es
                    .iter()
                    .map(|&(a, b)| format!("[\"v{}\", \"v{}\"]", a, b))
                    .collect();
                format!("[{}]", parts.join(", "))
            };
            let cert_json = format!(
                "{{\n  \"kind\": \"R1-collision\",\n  \"policy\": {},\n  \"rules\": [[{}, {}]],\n  \"state1\": {},\n  \"state2\": {},\n  \"claimed_image\": {},\n  \"independence_bounds\": {{\"max_states\": {}, \"max_verts\": {}}},\n  \"note\": \"Discovered by dj_sweeper from {}\"\n}}\n",
                json_escape(pol_s),
                fmt_r_side(&rule.lhs),
                fmt_r_side(&rule.rhs),
                fmt_e_json(s1),
                fmt_e_json(s2),
                fmt_e_json(img),
                max_bfs_states,
                max_bfs_verts,
                name
            );
            fs::write(jpath, cert_json).map_err(|e| e.to_string())?;
            println!("  Wrote JSON certificate: {}", jpath.display());
        }

        if let Some(lpath) = emit_lean_path {
            let mod_name = to_pascal_ident(lpath.file_stem().unwrap().to_str().unwrap());
            let thm_name = format!("{}_swept_certified", name.replace('-', "_"));
            let (lean_src, _, _, _) = emit_r1_lean(
                &mod_name,
                &thm_name,
                &format!("live sweep of {}", spec_path.display()),
                &rule,
                policy,
                s1,
                s2,
                img,
            )?;
            fs::write(lpath, lean_src).map_err(|e| e.to_string())?;
            println!("  Wrote Lean 4 witness:   {}", lpath.display());
        }
    }
    Ok(())
}

// ============================================================================
// 7. Subcommand: q5-stress (High-Tier Rust Stress of Q5 Min-Coherence & Holdouts)
// ============================================================================

/// Layer-by-layer canonical multigraph enumeration: all non-isomorphic directed
/// multigraphs with `<= max_verts` vertices and `1..=max_edges` edges (exact match
/// to `phase1/search.py:enumerate_states`, ~5000x faster!).
fn enumerate_census_le(max_verts: usize, max_edges: usize) -> Vec<State> {
    let mut all_states: Vec<State> = Vec::new();
    let mut layer: Vec<State> = vec![vec![]];
    for _e in 1..=max_edges {
        let mut next_set: HashSet<State> = HashSet::new();
        for s in &layer {
            let k = active_verts(s).len();
            let a_max = (k + 1).min(max_verts);
            for a in 0..a_max {
                let b_max = if a == k { (k + 2).min(max_verts) } else { (k + 1).min(max_verts) };
                for b in 0..b_max {
                    let mut cand = s.clone();
                    cand.push((a, b));
                    next_set.insert(canonical(&cand));
                }
            }
        }
        let mut next_layer: Vec<State> = next_set.into_iter().collect();
        next_layer.sort();
        all_states.extend(next_layer.iter().cloned());
        layer = next_layer;
    }
    all_states.sort();
    all_states
}

/// Fast `f_min` / `f_max` collision test over a precomputed census `states`.
/// For strictly edge-growing rules (`|R| > |L|`), same-edge-count distinct preimages
/// are unconditionally mutually unreachable (INDEPENDENT); for non-growing rules we
/// check bounded BFS independence.
fn stress_rule_on_states(
    rule: &Rule,
    policy: Policy,
    states: &[State],
    is_grower: bool,
) -> (usize, Option<(State, State, State)>) {
    let mut fibers: HashMap<State, Vec<State>> = HashMap::new();
    for s in states {
        let succs = canonical_successors(&[rule.clone()], s);
        if succs.is_empty() {
            continue;
        }
        let img = match policy {
            Policy::MinSucc => succs.iter().next().unwrap().clone(),
            Policy::MaxSucc => succs.iter().next_back().unwrap().clone(),
        };
        fibers.entry(img).or_default().push(s.clone());
    }
    let mut indep_images = 0usize;
    let mut first_hit: Option<(State, State, State)> = None;
    for (img, pre) in &fibers {
        if pre.len() < 2 {
            continue;
        }
        let mut found_in_fiber = false;
        for i in 0..pre.len() {
            for j in (i + 1)..pre.len() {
                let s1 = &pre[i];
                let s2 = &pre[j];
                let indep = if is_grower && s1.len() == s2.len() {
                    true
                } else {
                    bounded_unreachable(s1, s2, &[rule.clone()], 2000, 7)
                        && bounded_unreachable(s2, s1, &[rule.clone()], 2000, 7)
                };
                if indep {
                    if !found_in_fiber {
                        indep_images += 1;
                        found_in_fiber = true;
                    }
                    let cand = (s1.clone(), s2.clone(), img.clone());
                    if first_hit.is_none() || cand < *first_hit.as_ref().unwrap() {
                        first_hit = Some(cand);
                    }
                    break;
                }
            }
            if found_in_fiber {
                break;
            }
        }
    }
    (indep_images, first_hit)
}

fn strip_pendant_core(s: &[Edge]) -> State {
    let mut edges = s.to_vec();
    loop {
        let mut removed = false;
        for i in 0..edges.len() {
            let (v, w) = edges[i];
            if v == w {
                continue;
            }
            let indeg = edges.iter().filter(|&&(_, b)| b == w).count();
            let outdeg = edges.iter().filter(|&&(a, _)| a == w).count();
            if outdeg == 0 && indeg == 1 {
                edges.remove(i);
                removed = true;
                break;
            }
        }
        if !removed {
            break;
        }
    }
    canonical(&edges)
}

fn cmd_q5_stress(out_dir: &Path, proofs_dir: &Path) -> Result<(), String> {
    let t_start = Instant::now();
    fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let certs_lean_dir = proofs_dir.join("DiscreteJacobian").join("Certs");
    fs::create_dir_all(&certs_lean_dir).map_err(|e| e.to_string())?;

    let growers: Vec<(&str, Rule)> = vec![
        ("grower_loop_tail", Rule { lhs: vec![(0, 1)], rhs: vec![(0, 0), (0, 1)], var_names: vec!["v0".into(), "v1".into()] }),
        ("grower_loop_head", Rule { lhs: vec![(0, 1)], rhs: vec![(0, 1), (1, 1)], var_names: vec!["v0".into(), "v1".into()] }),
        ("grower_double_edge", Rule { lhs: vec![(0, 1)], rhs: vec![(0, 1), (0, 1)], var_names: vec!["v0".into(), "v1".into()] }),
        ("grower_pend_out", Rule { lhs: vec![(0, 1)], rhs: vec![(0, 1), (1, 2)], var_names: vec!["v0".into(), "v1".into(), "v2".into()] }),
        ("grower_pend_in", Rule { lhs: vec![(0, 1)], rhs: vec![(0, 1), (2, 0)], var_names: vec!["v0".into(), "v1".into(), "v2".into()] }),
    ];

    let mut report = String::from("{\n  \"schema_version\": \"1.0.0\",\n  \"global_censuses\": [\n");
    let mut discovered_certs: Vec<(String, String, String)> = Vec::new();

    // Part A: High-tier global multigraph censuses — pushing past Python's (5,6)/(6,5) wall to (7,6) and (6,7)!
    let tiers: Vec<(usize, usize)> = vec![(5, 6), (6, 5), (7, 5), (6, 6), (7, 6), (5, 7), (6, 7)];
    let mut first_rec = true;
    for &(mv, me) in &tiers {
        let tc = Instant::now();
        let states = enumerate_census_le(mv, me);
        let enum_ms = tc.elapsed().as_secs_f64() * 1000.0;
        println!(
            "\n=== Global census (<= {}V, <= {}E): {} canonical multigraphs ({:.1} ms) ===",
            mv, me, states.len(), enum_ms
        );
        for (rname, rule) in &growers {
            let tr = Instant::now();
            let (min_hits, min_ex) = stress_rule_on_states(rule, Policy::MinSucc, &states, true);
            let min_ms = tr.elapsed().as_secs_f64() * 1000.0;
            println!(
                "  {:18} | f_min | hits={:<5} | {:.1} ms{}",
                rname,
                min_hits,
                min_ms,
                if min_hits > 0 { "  <-- !! REFUTED MIN-COHERENCE !!" } else { "  (coherent)" }
            );
            if !first_rec {
                report.push_str(",\n");
            }
            first_rec = false;
            report.push_str(&format!(
                "    {{\"rule\": {}, \"tier\": [{}, {}], \"census\": {}, \"policy\": \"min-successor\", \"independent_collision_images\": {}, \"ms\": {:.1}}}",
                json_escape(rname), mv, me, states.len(), min_hits, min_ms
            ));

            if let Some((s1, s2, img)) = min_ex {
                let id = format!("q5_refute_{}_{}_{}", rname, mv, me);
                let mod_name = to_pascal_ident(&id);
                let thm_name = format!("{}_certified", id);
                let (lean_src, _, _, _) = emit_r1_lean(
                    &mod_name,
                    &thm_name,
                    &format!("Q5 Rust stress ({},{})", mv, me),
                    rule,
                    Policy::MinSucc,
                    &s1,
                    &s2,
                    &img,
                )?;
                let lpath = certs_lean_dir.join(format!("{}.lean", mod_name));
                fs::write(&lpath, lean_src).map_err(|e| e.to_string())?;
                println!("    >>> EMITTED LEAN 4 COUNTEREXAMPLE: {}", lpath.display());
                discovered_certs.push((id, mod_name, thm_name));
            }
        }
    }

    // Part B: Exhaustive decoration-stratum search across ALL 805 pendant-free cores up to (<=5V, <=5E)!
    println!("\n=== Exhaustive Decoration-Stratum Stress for Pendant Growers (ALL <=5V,<=5E cores, |V| <= 7) ===");
    let td = Instant::now();
    let base_5_5 = enumerate_census_le(5, 5);
    let mut cores: Vec<State> = vec![vec![]];
    let mut core_set: HashSet<State> = HashSet::new();
    core_set.insert(vec![]);
    for s in &base_5_5 {
        if strip_pendant_core(s) == *s && core_set.insert(s.clone()) {
            cores.push(s.clone());
        }
    }
    println!("  Total pendant-free cores (ALL <=5V, <=5E incl. empty): {}", cores.len());

    let pend_out = &growers[3].1;
    let pend_in = &growers[4].1;
    let max_dec_verts = 7usize;
    let mut total_dec_checked = 0usize;
    let mut dec_collisions = 0usize;

    for core in &cores {
        let cv = active_verts(core).len();
        let kmax = if cv <= 3 { 4 } else if cv == 4 { 3 } else { 2 };
        let mut layer: Vec<State> = vec![core.clone()];
        for k in 1..=kmax {
            let mut nxt: HashSet<State> = HashSet::new();
            for s in &layer {
                let vs = active_verts(s);
                let nv = vs.len();
                let fresh = vs.last().map(|&v| v + 1).unwrap_or(0);
                if nv + 1 <= max_dec_verts {
                    for &v in &vs {
                        let mut c = s.clone();
                        c.push((v, fresh));
                        nxt.insert(canonical(&c));
                    }
                }
                if nv + 2 <= max_dec_verts {
                    let mut c = s.clone();
                    c.push((fresh, fresh + 1));
                    nxt.insert(canonical(&c));
                }
            }
            layer = nxt.into_iter().collect();
            layer.sort();
            if layer.is_empty() {
                break;
            }
            // Test PEND_OUT directly
            total_dec_checked += layer.len();
            let (h_out, ex_out) = stress_rule_on_states(pend_out, Policy::MinSucc, &layer, true);
            if h_out > 0 {
                dec_collisions += h_out;
                if let Some((s1, s2, img)) = ex_out {
                    let id = format!("q5_refute_pend_out_dec_{}_{}", cv, k);
                    let mod_name = to_pascal_ident(&id);
                    let thm_name = format!("{}_certified", id);
                    let (lean_src, _, _, _) = emit_r1_lean(
                        &mod_name, &thm_name, "Q5 decoration stress (pend_out)",
                        pend_out, Policy::MinSucc, &s1, &s2, &img,
                    )?;
                    fs::write(certs_lean_dir.join(format!("{}.lean", mod_name)), lean_src).map_err(|e| e.to_string())?;
                    println!("  !! REFUTED PEND_OUT at core_v={} k={}: {:?}", cv, k, (s1, s2, img));
                    discovered_certs.push((id, mod_name, thm_name));
                }
            }
            // Test PEND_IN on edge-reversed layer
            let rev_layer: Vec<State> = layer
                .iter()
                .map(|s| canonical(&s.iter().map(|&(a, b)| (b, a)).collect::<Vec<_>>()))
                .collect();
            total_dec_checked += rev_layer.len();
            let (h_in, ex_in) = stress_rule_on_states(pend_in, Policy::MinSucc, &rev_layer, true);
            if h_in > 0 {
                dec_collisions += h_in;
                if let Some((s1, s2, img)) = ex_in {
                    let id = format!("q5_refute_pend_in_dec_{}_{}", cv, k);
                    let mod_name = to_pascal_ident(&id);
                    let thm_name = format!("{}_certified", id);
                    let (lean_src, _, _, _) = emit_r1_lean(
                        &mod_name, &thm_name, "Q5 decoration stress (pend_in)",
                        pend_in, Policy::MinSucc, &s1, &s2, &img,
                    )?;
                    fs::write(certs_lean_dir.join(format!("{}.lean", mod_name)), lean_src).map_err(|e| e.to_string())?;
                    println!("  !! REFUTED PEND_IN at core_v={} k={}: {:?}", cv, k, (s1, s2, img));
                    discovered_certs.push((id, mod_name, thm_name));
                }
            }
        }
    }
    let dec_ms = td.elapsed().as_secs_f64() * 1000.0;
    println!(
        "  Decoration stress finished in {:.1} ms: checked {} decorated states (2 x {}) across ALL {} cores (<=5V,<=5E; decorated |V|<=7, succ |V|<=8), f_min collisions = {}",
        dec_ms, total_dec_checked, total_dec_checked / 2, cores.len(), dec_collisions
    );

    report.push_str(&format!(
        "\n  ],\n  \"decoration_stress\": {{\"cores\": {}, \"core_scope\": \"all pendant-free <=5V,<=5E incl. empty\", \"max_verts\": {}, \"decorated_states_checked\": {}, \"unique_decorated_per_direction\": {}, \"f_min_collisions\": {}, \"ms\": {:.1}}},\n  \"refutations_emitted\": {},\n  \"total_secs\": {:.2}\n}}\n",
        cores.len(), max_dec_verts, total_dec_checked, total_dec_checked / 2, dec_collisions, dec_ms,
        discovered_certs.len(), t_start.elapsed().as_secs_f64()
    ));
    let report_path = out_dir.join("q5_rust_stress_report.json");
    fs::write(&report_path, report).map_err(|e| e.to_string())?;
    println!("\n[q5-stress] Wrote full report to {} ({:.2} s total)", report_path.display(), t_start.elapsed().as_secs_f64());
    Ok(())
}

fn cmd_holdouts_stress(jsonl_path: &Path, out_dir: &Path, proofs_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let certs_lean_dir = proofs_dir.join("DiscreteJacobian").join("Certs");
    fs::create_dir_all(&certs_lean_dir).map_err(|e| e.to_string())?;

    let raw = fs::read_to_string(jsonl_path).map_err(|e| e.to_string())?;
    let mut non_ia_rules: Vec<(usize, Rule, String)> = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let val = parse_json(line)?;
        let ia = val.get("ia").and_then(|v| v.as_bool()).unwrap_or(false);
        if !ia {
            let r = parse_rule_json(val.get("rule").ok_or("missing rule")?)?;
            let raw_rule = format!("{:?}->{:?}", r.lhs, r.rhs);
            non_ia_rules.push((idx, r, raw_rule));
        }
    }
    println!(
        "=== Sweeping ALL {} non-IA (4,4) holdouts at (<=5V, <=5E) and (<=5V, <=6E) under f_min & f_max ===",
        non_ia_rules.len()
    );
    let states_55 = enumerate_census_le(5, 5);
    let states_56 = enumerate_census_le(5, 6);
    println!("  Censuses ready: (5,5)={} states, (5,6)={} states ({:.1} ms)",
        states_55.len(), states_56.len(), t0.elapsed().as_secs_f64() * 1000.0);

    let mut hits_55_min = 0usize;
    let mut hits_55_max = 0usize;
    let mut hits_56_min = 0usize;
    let mut hits_56_max = 0usize;
    let mut sem_d1_total_violations = 0usize;
    let mut m55_vals: Vec<usize> = Vec::new();
    let mut x55_vals: Vec<usize> = Vec::new();
    let mut m56_vals: Vec<usize> = Vec::new();
    let mut x56_vals: Vec<usize> = Vec::new();
    let mut new_certs: Vec<String> = Vec::new();
    let mut per_rule_json: Vec<String> = Vec::new();

    for (idx, rule, desc) in &non_ia_rules {
        // Explicit Semantic D1 verification across all 1,603 states of (5,5)
        let sem_v = states_55.iter().filter(|s| has_semantic_d1_violation(rule, s)).count();
        sem_d1_total_violations += sem_v;
        if sem_v > 0 {
            return Err(format!("Holdout #{} failed Semantic D1 ({} violations at (5,5))", idx, sem_v));
        }

        let is_grower = rule.rhs.len() > rule.lhs.len();
        let (m55, ex_m55) = stress_rule_on_states(rule, Policy::MinSucc, &states_55, is_grower);
        let (x55, ex_x55) = stress_rule_on_states(rule, Policy::MaxSucc, &states_55, is_grower);
        let (m56, ex_m56) = stress_rule_on_states(rule, Policy::MinSucc, &states_56, is_grower);
        let (x56, ex_x56) = stress_rule_on_states(rule, Policy::MaxSucc, &states_56, is_grower);
        if m55 > 0 { hits_55_min += 1; m55_vals.push(m55); }
        if x55 > 0 { hits_55_max += 1; x55_vals.push(x55); }
        if m56 > 0 { hits_56_min += 1; m56_vals.push(m56); }
        if x56 > 0 { hits_56_max += 1; x56_vals.push(x56); }

        if m55 > 0 || x55 > 0 || m56 > 0 || x56 > 0 {
            println!(
                "  !! HOLD-OUT #{} COLLIDED ({}): (5,5) min={} max={} | (5,6) min={} max={} | semD1_viol={}",
                idx, desc, m55, x55, m56, x56, sem_v
            );
            per_rule_json.push(format!(
                "    {{\"index\": {}, \"rule\": {}, \"images_55_min\": {}, \"images_55_max\": {}, \"images_56_min\": {}, \"images_56_max\": {}, \"semantic_d1_violations_55\": {}}}",
                idx, json_escape(desc), m55, x55, m56, x56, sem_v
            ));
            // Emit Lean 4 certificate for the smallest collision!
            let chosen = if let Some(ex) = ex_m55 {
                Some(("min55", Policy::MinSucc, ex))
            } else if let Some(ex) = ex_m56 {
                Some(("min56", Policy::MinSucc, ex))
            } else if let Some(ex) = ex_x55 {
                Some(("max55", Policy::MaxSucc, ex))
            } else if let Some(ex) = ex_x56 {
                Some(("max56", Policy::MaxSucc, ex))
            } else {
                None
            };
            if let Some((tag, pol, (s1, s2, img))) = chosen {
                let id = format!("holdout_{}_{}", idx, tag);
                let mod_name = to_pascal_ident(&id);
                let thm_name = format!("{}_certified", id);
                let (lean_src, _, _, _) = emit_r1_lean(
                    &mod_name, &thm_name,
                    &format!("non-IA holdout #{} swept at {}", idx, tag),
                    rule, pol, &s1, &s2, &img,
                )?;
                let lpath = certs_lean_dir.join(format!("{}.lean", mod_name));
                fs::write(&lpath, lean_src).map_err(|e| e.to_string())?;
                println!("    >>> EMITTED LEAN 4 CERT: {}", lpath.display());
                new_certs.push(format!("{}|{}|{}", id, mod_name, thm_name));
            }
        }
    }
    let range_json = |vs: &[usize]| -> String {
        if vs.is_empty() {
            "[0, 0]".into()
        } else {
            format!("[{}, {}]", vs.iter().min().unwrap(), vs.iter().max().unwrap())
        }
    };
    println!(
        "\n[holdouts-stress] Done in {:.2} s: {} non-IA holdouts tested (0 semantic-D1 violations at (5,5)) -> colliding rules: (5,5) min={} {} max={} {} | (5,6) min={} {} max={} {} | Lean certs emitted: {}",
        t0.elapsed().as_secs_f64(),
        non_ia_rules.len(),
        hits_55_min, range_json(&m55_vals),
        hits_55_max, range_json(&x55_vals),
        hits_56_min, range_json(&m56_vals),
        hits_56_max, range_json(&x56_vals),
        new_certs.len()
    );
    let summary = format!(
        "{{\n  \"non_ia_holdouts_tested\": {},\n  \"semantic_d1_violations_at_5_5\": {},\n  \"census_5_5\": {},\n  \"census_5_6\": {},\n  \"colliding_rules_5_5_min\": {},\n  \"colliding_rules_5_5_max\": {},\n  \"colliding_rules_5_6_min\": {},\n  \"colliding_rules_5_6_max\": {},\n  \"image_range_5_5_min\": {},\n  \"image_range_5_5_max\": {},\n  \"image_range_5_6_min\": {},\n  \"image_range_5_6_max\": {},\n  \"lean_certs_emitted\": {},\n  \"secs\": {:.2},\n  \"colliding_entries\": [\n{}\n  ]\n}}\n",
        non_ia_rules.len(), sem_d1_total_violations, states_55.len(), states_56.len(),
        hits_55_min, hits_55_max, hits_56_min, hits_56_max,
        range_json(&m55_vals), range_json(&x55_vals),
        range_json(&m56_vals), range_json(&x56_vals),
        new_certs.len(), t0.elapsed().as_secs_f64(),
        per_rule_json.join(",\n")
    );
    fs::write(out_dir.join("holdouts_43_rust_report.json"), summary).map_err(|e| e.to_string())?;
    Ok(())
}

// ============================================================================
// 8. Subcommand: verify (Single JSON certificate check)
// ============================================================================

fn cmd_verify(cert_path: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let raw = fs::read_to_string(cert_path).map_err(|e| e.to_string())?;
    let val = parse_json(&raw)?;
    let kind = val.get("kind").and_then(|v| v.as_str()).ok_or("missing kind")?;
    let rules_arr = val.get("rules").and_then(|v| v.as_arr()).ok_or("missing rules")?;
    let rule = parse_rule_json(&rules_arr[0])?;

    if kind == "R1-collision" {
        let pol_s = val.get("policy").and_then(|v| v.as_str()).ok_or("missing policy")?;
        let policy = if pol_s == "min-successor" { Policy::MinSucc } else { Policy::MaxSucc };
        let s1 = parse_state_json(val.get("state1").ok_or("missing state1")?)?;
        let s2 = parse_state_json(val.get("state2").ok_or("missing state2")?)?;
        let claimed = canonical(&parse_state_json(val.get("claimed_image").ok_or("missing claimed_image")?)?);
        let c1 = canonical(&s1);
        let c2 = canonical(&s2);
        let im1 = canonical_successors(&[rule.clone()], &s1);
        let im2 = canonical_successors(&[rule.clone()], &s2);
        let f1 = if policy == Policy::MinSucc { im1.iter().next() } else { im1.iter().next_back() };
        let f2 = if policy == Policy::MinSucc { im2.iter().next() } else { im2.iter().next_back() };
        let ok_dist = c1 != c2;
        let ok_img = f1 == Some(&claimed) && f2 == Some(&claimed);
        let (ms, mv) = if let Some(b) = val.get("independence_bounds") {
            (
                b.get("max_states").and_then(|x| x.as_i64()).unwrap_or(2000) as usize,
                b.get("max_verts").and_then(|x| x.as_i64()).unwrap_or(7) as usize,
            )
        } else {
            (2000usize, 7usize)
        };
        let ok_bfs = bounded_unreachable(&s1, &c2, &[rule.clone()], ms, mv)
            && bounded_unreachable(&s2, &c1, &[rule.clone()], ms, mv);
        let sem_d1_ok = !is_syntactic_d1(&rule)
            || (!has_semantic_d1_violation(&rule, &s1) && !has_semantic_d1_violation(&rule, &s2));
        println!(
            "CONFIRMED={} distinct={} policy_match={} bfs={} d1={} sem_d1_ok={} ({:.2} ms)",
            ok_dist && ok_img && ok_bfs && sem_d1_ok,
            ok_dist,
            ok_img,
            ok_bfs,
            is_syntactic_d1(&rule),
            sem_d1_ok,
            t0.elapsed().as_secs_f64() * 1000.0
        );
        if !(ok_dist && ok_img && ok_bfs && sem_d1_ok) {
            return Err("certificate rejected".into());
        }
    } else if kind == "R2-deep-merge" {
        let seed1 = parse_state_json(val.get("seed1").ok_or("missing seed1")?)?;
        let seed2 = parse_state_json(val.get("seed2").ok_or("missing seed2")?)?;
        let w = canonical(&parse_state_json(val.get("witness").ok_or("missing witness")?)?);
        let parse_path = |k: &str| -> Result<Vec<State>, String> {
            val.get(k)
                .and_then(|v| v.as_arr())
                .ok_or_else(|| format!("missing {}", k))?
                .iter()
                .map(parse_state_json)
                .collect()
        };
        let p1 = parse_path("path1")?;
        let p2 = parse_path("path2")?;
        let c1 = canonical(&seed1);
        let c2 = canonical(&seed2);
        let ok_dist = c1 != c2;
        let ok_len = p1.len() >= 3 && p2.len() >= 3;
        let ok_ends = !p1.is_empty()
            && !p2.is_empty()
            && canonical(&p1[0]) == c1
            && canonical(&p2[0]) == c2
            && canonical(p1.last().unwrap()) == w
            && canonical(p2.last().unwrap()) == w;
        let check_path_steps = |p: &[State]| -> bool {
            p.windows(2).all(|pair| {
                let succs = canonical_successors(&[rule.clone()], &pair[0]);
                succs.contains(&canonical(&pair[1]))
            })
        };
        let ok_steps = check_path_steps(&p1) && check_path_steps(&p2);
        let pre1: BTreeSet<State> = p1[..p1.len().saturating_sub(1)].iter().map(|s| canonical(s)).collect();
        let pre2: BTreeSet<State> = p2[..p2.len().saturating_sub(1)].iter().map(|s| canonical(s)).collect();
        let ok_pre_disj = pre1.is_disjoint(&pre2);

        // Full CR11 disjointness across every depth < max(len(p1), len(p2)) - 1
        let claimed = p1.len().max(p2.len()).saturating_sub(1);
        let mut fut1: BTreeSet<State> = [c1.clone()].into_iter().collect();
        let mut fut2: BTreeSet<State> = [c2.clone()].into_iter().collect();
        let mut fr1: Vec<State> = vec![c1.clone()];
        let mut fr2: Vec<State> = vec![c2.clone()];
        let mut ok_cr11 = true;
        for _ in 1..claimed {
            let mut n1: Vec<State> = Vec::new();
            for st in &fr1 {
                for nxt in canonical_successors(&[rule.clone()], st) {
                    if fut1.insert(nxt.clone()) {
                        n1.push(nxt);
                    }
                }
            }
            let mut n2: Vec<State> = Vec::new();
            for st in &fr2 {
                for nxt in canonical_successors(&[rule.clone()], st) {
                    if fut2.insert(nxt.clone()) {
                        n2.push(nxt);
                    }
                }
            }
            fr1 = n1;
            fr2 = n2;
            if !fut1.is_disjoint(&fut2) {
                ok_cr11 = false;
                break;
            }
        }
        let (ms, mv) = if let Some(b) = val.get("reachability_bounds") {
            (
                b.get("max_states").and_then(|x| x.as_i64()).unwrap_or(2000) as usize,
                b.get("max_verts").and_then(|x| x.as_i64()).unwrap_or(7) as usize,
            )
        } else {
            (2000usize, 7usize)
        };
        let ok_bfs = bounded_unreachable(&seed1, &c2, &[rule.clone()], ms, mv)
            && bounded_unreachable(&seed2, &c1, &[rule.clone()], ms, mv);
        let ok = ok_dist && ok_len && ok_ends && ok_steps && ok_pre_disj && ok_cr11 && ok_bfs;
        println!(
            "CONFIRMED={} distinct={} len>=2={} ends={} steps={} pre_disj={} cr11_depth<{}={} bfs={} ({:.2} ms)",
            ok, ok_dist, ok_len, ok_ends, ok_steps, ok_pre_disj, claimed, ok_cr11, ok_bfs,
            t0.elapsed().as_secs_f64() * 1000.0
        );
        if !ok {
            return Err("R2 certificate rejected".into());
        }
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage:");
        eprintln!("  dj_sweeper compile-certs <phase1_dir> <proofs_dir> <specs_dir>");
        eprintln!("  dj_sweeper sweep <spec.json> [--emit-lean <out.lean>] [--emit-json <out.json>]");
        eprintln!("  dj_sweeper verify <cert.json>");
        process::exit(1);
    }
    let res = match args[1].as_str() {
        "compile-certs" => {
            if args.len() != 5 {
                Err("expected: compile-certs <phase1_dir> <proofs_dir> <specs_dir>".into())
            } else {
                cmd_compile_certs(Path::new(&args[2]), Path::new(&args[3]), Path::new(&args[4]))
            }
        }
        "sweep" => {
            if args.len() < 3 {
                Err("expected: sweep <spec.json> [--emit-lean ...] [--emit-json ...]".into())
            } else {
                let mut emit_lean: Option<PathBuf> = None;
                let mut emit_json: Option<PathBuf> = None;
                let mut i = 3;
                while i < args.len() {
                    match args[i].as_str() {
                        "--emit-lean" if i + 1 < args.len() => {
                            emit_lean = Some(PathBuf::from(&args[i + 1]));
                            i += 2;
                        }
                        "--emit-json" if i + 1 < args.len() => {
                            emit_json = Some(PathBuf::from(&args[i + 1]));
                            i += 2;
                        }
                        other => {
                            eprintln!("Unknown arg: {}", other);
                            process::exit(1);
                        }
                    }
                }
                cmd_sweep(Path::new(&args[2]), emit_lean.as_deref(), emit_json.as_deref())
            }
        }
        "verify" => {
            if args.len() != 3 {
                Err("expected: verify <cert.json>".into())
            } else {
                cmd_verify(Path::new(&args[2]))
            }
        }
        "q5-stress" => {
            if args.len() != 4 {
                Err("expected: q5-stress <out_dir> <proofs_dir>".into())
            } else {
                cmd_q5_stress(Path::new(&args[2]), Path::new(&args[3]))
            }
        }
        "holdouts-stress" => {
            if args.len() != 5 {
                Err("expected: holdouts-stress <ia_holdouts_4_4.jsonl> <out_dir> <proofs_dir>".into())
            } else {
                cmd_holdouts_stress(Path::new(&args[2]), Path::new(&args[3]), Path::new(&args[4]))
            }
        }
        other => Err(format!("unknown subcommand '{}'", other)),
    };
    if let Err(e) = res {
        eprintln!("ERROR: {}", e);
        process::exit(1);
    }
}
