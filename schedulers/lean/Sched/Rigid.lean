/-
  Sched/Rigid.lean -- rules that only rearrange edges.

  `rigid_rules`: let the left-hand side `L` be connected and let `L` without its loops have no automorphism except
  the identity.  If the rule has a reversible scheduler, then it changes nothing or it adds edges.
-/
import Sched.Graded
namespace Sched

/-- Without its loops, `L` has no automorphism except the identity. -/
def Rigid (L : Graph) : Prop := ∀ π, IsAut (nl L) π → ∀ x, V (nl L) x → π x = x

/-! ### tools -/

theorem V_nl {G : Graph} {v : Nat} : V (nl G) v → V G v := by
  rintro ⟨e, he, hv⟩; exact ⟨e, (List.mem_filter.1 he).1, hv⟩

theorem conn_nl {G : Graph} (h : Conn G) : Conn (nl G) := by
  rintro P hP ⟨w, hw, hPw⟩ v hv
  refine h P (fun e he => ?_) ⟨w, V_nl hw, hPw⟩ v (V_nl hv)
  by_cases h1 : e.1 = e.2
  · rw [h1]
  · exact hP e (List.mem_filter.2 ⟨he, by simp [h1]⟩)

theorem conn_of_nl {G : Graph} (h : Conn (nl G)) (hcov : ∀ v, V G v → V (nl G) v) : Conn G := by
  rintro P hP ⟨w, hw, hPw⟩ v hv
  exact h P (fun e he => hP e (List.mem_filter.1 he).1) ⟨w, hcov w hw, hPw⟩ v (hcov v hv)

/-- an injective renaming cannot make the set of vertices smaller -/
theorem verts_le_of_inj {G H : Graph} {f : Nat → Nat} (hf : InjOn f (V G)) (h : ∀ v, V G v → V H (f v)) :
    (verts G).length ≤ (verts H).length := by
  apply pigeonhole (fun a b : Nat => f a = b) (fun a b : Nat => a = b)
  · exact verts_nodup G
  · intro v hv; exact ⟨f v, mem_verts.2 (h v (mem_verts.1 hv)), rfl⟩
  · intro a ha b hb n h1 h2; exact hf a b (mem_verts.1 ha) (mem_verts.1 hb) (h1.trans h2.symm)

theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hP⟩ := h; exact ih m hm hP
    · exact ⟨n, hn, fun m hm hP => h ⟨m, hm, hP⟩⟩

/-- all lists of `n` edges from a list -/
def edgeLists (E : List Edge) : Nat → List Graph
  | 0 => [[]]
  | n+1 => E.flatMap fun e => (edgeLists E n).map (e :: ·)

theorem mem_edgeLists {E : List Edge} : ∀ {G : Graph}, (∀ e ∈ G, e ∈ E) → G ∈ edgeLists E G.length
  | [], _ => List.mem_cons_self
  | e :: G, h => List.mem_flatMap.2 ⟨e, h e List.mem_cons_self, List.mem_map.2
      ⟨G, mem_edgeLists (fun d hd => h d (List.mem_cons_of_mem _ hd)), rfl⟩⟩

/-- Up to isomorphism there are only finitely many graphs with a given number of edges. -/
theorem finitely_many (n : Nat) : ∃ U : List Graph, ∀ G : Graph, G.length = n → ∃ K ∈ U, Iso G K := by
  let N := List.range (2 * n)
  let E : List Edge := N.flatMap fun a => N.map fun b => (a, b)
  refine ⟨edgeLists E n, fun G hG => ?_⟩
  let φ : Nat → Nat := fun v => (verts G).idxOf v
  have hlt : ∀ v, V G v → φ v < 2 * n := by
    intro v hv
    have h1 := List.idxOf_lt_length_iff.2 (mem_verts.2 hv)
    have h2 := verts_le G
    show (verts G).idxOf v < 2 * n
    omega
  have hinj : InjOn φ (V G) := by
    intro x y hx hy hxy
    have h1 := List.idxOf_lt_length_iff.2 (mem_verts.2 hx)
    have h2 := List.idxOf_lt_length_iff.2 (mem_verts.2 hy)
    have e1 : (verts G)[(verts G).idxOf x] = x := List.getElem_idxOf h1
    have e2 : (verts G)[(verts G).idxOf y] = y := List.getElem_idxOf h2
    have hxy : (verts G).idxOf x = (verts G).idxOf y := hxy
    rw [← e1, ← e2]; simp only [hxy]
  refine ⟨G.map (ren φ), ?_, φ, hinj, List.Perm.refl _⟩
  have h1 : (G.map (ren φ)).length = n := by rw [List.length_map]; exact hG
  rw [← h1]
  apply mem_edgeLists
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  exact List.mem_flatMap.2 ⟨φ d.1, List.mem_range.2 (hlt _ (V_fst hd)),
    List.mem_map.2 ⟨φ d.2, List.mem_range.2 (hlt _ (V_snd hd)), rfl⟩⟩

theorem marks_length (B : Nat) (xs : List Nat) : (marks B xs).length = B * (xs.map (· + 1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (List.replicate (B * (x + 1)) (x, x) ++ marks B xs).length = _
    rw [List.length_append, List.length_replicate, ih, List.map_cons, List.sum_cons, ← Nat.mul_add]

/-! ### the theorem -/

section
variable {r : Rule} (hc : Conn r.lhs) (hrig : Rigid r.lhs) (cov : ∀ x, V r.lhs x → V (nl r.lhs) x)
  (covR : ∀ x, V r.rhs x → V (nl r.rhs) x) (same : ∀ x, V r.rhs x ↔ V r.lhs x) (hiso : Iso (nl r.lhs) (nl r.rhs))
  (hlen : r.lhs.length = r.rhs.length)

/-- What stays true along a run: without loops the graph is a copy of `L` without loops, and every vertex has another edge. -/
def Inv (r : Rule) (G : Graph) : Prop := Iso (nl r.lhs) (nl G) ∧ ∀ v, V G v → V (nl G) v

theorem inv_match {G H C : Graph} {m : Nat → Nat} (hG : Inv r G) (h : StepAt r G H C m) :
    nl C = [] ∧ (nl G).Perm ((nl r.lhs).map (ren m)) := by
  have im : InjOn m (V r.lhs) := fun a b ha hb => h.inj a b (Or.inl ha) (Or.inl hb)
  have a1 := nl_perm h.src
  rw [nl_append, nl_map im] at a1
  have a2 := a1.length_eq
  have a3 := hG.1.length
  rw [List.length_append, List.length_map] at a2
  have a4 : nl C = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [a4, List.nil_append] at a1
  exact ⟨a4, a1⟩

include covR same hiso in
theorem inv_step {G H : Graph} (hG : Inv r G) (hs : Step r G H) : Inv r H := by
  obtain ⟨C, m, h⟩ := hs
  obtain ⟨hC, hn⟩ := inv_match hG h
  have im : InjOn m (V r.rhs) := fun a b ha hb => h.inj a b (Or.inr ha) (Or.inr hb)
  have a1 := nl_perm h.tgt
  rw [nl_append, hC, List.nil_append, nl_map im] at a1
  refine ⟨hiso.trans (Iso.trans ⟨m, fun x y hx hy => im x y (V_nl hx) (V_nl hy), List.Perm.refl _⟩ (Iso.of_perm a1.symm)), ?_⟩
  intro v hv
  have key : ∀ x, V r.rhs x → V (nl H) (m x) := fun x hx => (V_perm a1).2 (V_map.2 ⟨x, covR x hx, rfl⟩)
  rcases V_append.1 ((V_perm h.tgt).1 hv) with h1 | h1
  · have h2 : V G v := (V_perm h.src).2 (V_append.2 (Or.inl h1))
    obtain ⟨x, hx, rfl⟩ := V_map.1 ((V_perm hn).1 (hG.2 v h2))
    exact key x ((same x).2 (V_nl hx))
  · obtain ⟨x, hx, rfl⟩ := V_map.1 h1
    exact key x hx

include hrig cov same in
/-- There is only one match, so there is only one successor. -/
theorem inv_unique {G H H' C C' : Graph} {m m' : Nat → Nat} (hG : Inv r G) (h : StepAt r G H C m) (h' : StepAt r G H' C' m') :
    (∀ x, V r.lhs x → m x = m' x) ∧ H.Perm H' := by
  have im : InjOn m (V r.lhs) := fun a b ha hb => h.inj a b (Or.inl ha) (Or.inl hb)
  have im' : InjOn m' (V r.lhs) := fun a b ha hb => h'.inj a b (Or.inl ha) (Or.inl hb)
  obtain ⟨_, a1⟩ := inv_match hG h
  obtain ⟨_, a2⟩ := inv_match hG h'
  obtain ⟨ψ, hψ⟩ := exists_leftInv im'
  have onto : ∀ x, V (nl r.lhs) x → ∃ y, V (nl r.lhs) y ∧ m' y = m x := by
    intro x hx
    exact V_map.1 ((V_perm a2).1 ((V_perm a1).2 (V_map.2 ⟨x, hx, rfl⟩)))
  have hπ : IsAut (nl r.lhs) (fun x => ψ (m x)) := by
    constructor
    · intro x y hx hy hxy
      obtain ⟨x', hx', e1⟩ := onto x hx
      obtain ⟨y', hy', e2⟩ := onto y hy
      have hxy : ψ (m x) = ψ (m y) := hxy
      rw [← e1, ← e2, hψ x' (V_nl hx'), hψ y' (V_nl hy')] at hxy
      exact im x y (V_nl hx) (V_nl hy) (by rw [← e1, ← e2, hxy])
    · rw [← map_ren_ren]
      refine ((a1.symm.trans a2).map (ren ψ)).trans ?_
      rw [map_ren_ren, map_ren_id (f := fun x => ψ (m' x)) (fun v hv => hψ v (V_nl hv))]
  have hm : ∀ x, V r.lhs x → m x = m' x := by
    intro x hx
    have h1 := hrig _ hπ x (cov x hx)
    obtain ⟨y, hy, e⟩ := onto x (cov x hx)
    have h2 : ψ (m x) = x := h1
    rw [← e, hψ y (V_nl hy)] at h2
    rw [← e, h2]
  refine ⟨hm, ?_⟩
  have e1 : r.lhs.map (ren m) = r.lhs.map (ren m') := map_ren_congr hm
  have e2 : r.rhs.map (ren m) = r.rhs.map (ren m') := map_ren_congr (fun x hx => hm x ((same x).1 hx))
  have hC : C.Perm C' := by
    have := h.src.symm.trans h'.src
    rw [e1] at this
    exact (List.perm_append_right_iff _).1 this
  refine h.tgt.trans (List.Perm.trans ?_ h'.tgt.symm)
  rw [e2]; exact hC.append_right _

/-- `L` with many loops at every vertex, `B * (x+1)` at the vertex `x` -/
def start (r : Rule) (B : Nat) : Graph := marks B (verts r.lhs) ++ r.lhs

theorem marks_nl (B : Nat) (xs : List Nat) : nl (marks B xs) = [] := by
  apply nl_nil
  intro e he
  obtain ⟨x, _, rfl⟩ := marks_mem he
  simp

theorem start_verts {B : Nat} {v : Nat} (hv : V (start r B) v) : V r.lhs v := by
  rcases V_append.1 hv with ⟨e, he, h⟩ | h
  · obtain ⟨x, hx, rfl⟩ := marks_mem he
    rcases h with rfl | rfl <;> exact mem_verts.1 hx
  · exact h

include cov in
theorem start_inv (B : Nat) : Inv r (start r B) := by
  have e : nl (start r B) = nl r.lhs := by rw [start, nl_append, marks_nl, List.nil_append]
  refine ⟨by rw [e]; exact Iso.refl _, fun v hv => ?_⟩
  rw [e]; exact cov v (start_verts hv)

include same in
theorem start_step (B : Nat) : StepAt r (start r B) (marks B (verts r.lhs) ++ r.rhs) (marks B (verts r.lhs)) id := by
  refine ⟨fun _ _ _ _ h => h, fun x hx => absurd ((same x).1 hx.1) hx.2, ?_, ?_⟩
  · rw [map_ren_id (G := r.lhs) (f := id) (fun _ _ => rfl)]; exact List.Perm.refl _
  · rw [map_ren_id (G := r.rhs) (f := id) (fun _ _ => rfl)]

include hrig cov same hlen in
/-- If the first step from `start` leads to an isomorphic graph, the rule changes nothing. -/
theorem start_fixed {B : Nat} (hB : 2 * r.lhs.length < B) {H : Graph} (hs : Step r (start r B) H) (hi : Iso (start r B) H) :
    r.lhs.Perm r.rhs := by
  obtain ⟨C, m, h⟩ := hs
  have h1 := (inv_unique hrig cov same (start_inv cov B) h (start_step same B)).2
  obtain ⟨φ, hφ, hp⟩ := hi.trans (Iso.of_perm h1)
  have hid : ∀ x, V (start r B) x → φ x = x := by
    intro x hx
    have hxL := start_verts hx
    have hy : V r.lhs (φ x) := by
      rcases V_append.1 ((V_perm hp).1 (V_map.2 ⟨x, hx, rfl⟩)) with ⟨e, he, h⟩ | h
      · obtain ⟨z, hz, rfl⟩ := marks_mem he
        rcases h with h | h <;> exact h ▸ mem_verts.1 hz
      · exact (same _).1 h
    have e1 := count_map_ren hφ (x, x) ⟨hx, hx⟩ (start r B) (fun _ h => h)
    rw [hp.count_eq, start, List.count_append, List.count_append, marks_count_loop B (verts_nodup _) (mem_verts.2 hxL)] at e1
    have e2 : (marks B (verts r.lhs)).count (ren φ (x, x)) = B * (φ x + 1) :=
      marks_count_loop B (verts_nodup _) (mem_verts.2 hy)
    rw [e2] at e1
    have b1 : r.lhs.count (x, x) ≤ r.lhs.length := List.count_le_length
    have b2 : r.rhs.count (ren φ (x, x)) ≤ r.rhs.length := List.count_le_length
    have hlt : ∀ {a b : Nat}, a < b → B * (a + 1) + B ≤ B * (b + 1) := by
      intro a b hab
      have := Nat.mul_le_mul_left B (show a + 1 + 1 ≤ b + 1 by omega)
      rwa [Nat.mul_succ] at this
    rcases Nat.lt_trichotomy (φ x) x with h2 | h2 | h2
    · have := hlt h2; omega
    · exact h2
    · have := hlt h2; omega
  rw [map_ren_id hid] at hp
  exact (List.perm_append_left_iff _).1 hp

end

/-- **Rules that only rearrange edges.**  Let the left-hand side be connected and rigid without its loops, and let both
    sides have the same number of edges.  If the rule has a reversible scheduler, it changes nothing. -/
theorem rigid_same_length {r : Rule} (hc : Conn r.lhs) (hne : r.lhs ≠ []) (hrig : Rigid r.lhs)
    (hlen : r.lhs.length = r.rhs.length) (h : ∃ s : Scheduler r, s.Reversible) : r.lhs.Perm r.rhs := by
  classical
  obtain ⟨keep, _, h3⟩ := connected_rules hc hne h
  obtain ⟨nocreate, hiso⟩ := h3 hlen
  have same : ∀ x, V r.rhs x ↔ V r.lhs x := fun x => ⟨nocreate x, keep x⟩
  by_cases hnl : ∃ e ∈ r.lhs, e.1 ≠ e.2
  · have cov := conn_cover hc hnl
    have covR : ∀ x, V r.rhs x → V (nl r.rhs) x := by
      -- both sides have equally many vertices with non-loop edges
      intro x hx
      apply Classical.byContradiction
      intro hno
      obtain ⟨f, hf, hp⟩ := hiso
      have h1 : (verts (nl r.lhs)).length ≤ (verts (nl r.rhs)).length :=
        verts_le_of_inj hf (fun v hv => (V_perm hp).1 (V_map.2 ⟨v, hv, rfl⟩))
      have h2 : (x :: verts (nl r.rhs)).length ≤ (verts (nl r.lhs)).length := by
        apply pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b)
        · exact List.nodup_cons.2 ⟨fun h => hno (mem_verts.1 h), verts_nodup _⟩
        · intro v hv
          refine ⟨v, mem_verts.2 ?_, rfl⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact cov v (nocreate v hx)
          · exact cov v (nocreate v (V_nl (mem_verts.1 hv)))
        · intro a _ b _ n h1 h2; exact h1.trans h2.symm
      rw [List.length_cons] at h2; omega
    -- facts about the graphs that satisfy the invariant
    have hconn : ∀ G, Inv r G → Conn G := fun G hG => conn_of_nl (conn_iso (conn_nl hc) hG.1) hG.2
    have uniq : ∀ {G H H' : Graph}, Inv r G → Step r G H → Step r G H' → Iso H H' := by
      rintro G H H' hG ⟨C, m, h⟩ ⟨C', m', h'⟩
      exact Iso.of_perm (inv_unique hrig cov same hG h h').2
    let B := 2 * r.lhs.length + 1
    have act : ∀ B, Active r (start r B) := fun B => ⟨_, _, _, start_step same B⟩
    -- not all runs from both graphs halt
    have hrun : ∃ b, B ≤ b ∧ ¬ Halts r (start r b) := by
      apply Classical.byContradiction
      intro hno
      have hh : ∀ b, B ≤ b → Halts r (start r b) := fun b hb => Classical.byContradiction (fun h => hno ⟨b, hb, h⟩)
      refine halting_connected hc (hconn _ (start_inv cov B)) (hconn _ (start_inv cov (B+1))) (act B) (act (B+1)) ?_
        (hh B (Nat.le_refl _)) (hh (B+1) (by omega)) h
      intro hi
      have e := hi.length
      rw [start, start, List.length_append, List.length_append, marks_length, marks_length] at e
      obtain ⟨d, hd, _⟩ := hnl
      have : 0 < ((verts r.lhs).map (· + 1)).sum := by
        have h1 : d.1 ∈ verts r.lhs := mem_verts.2 (V_fst hd)
        obtain ⟨l1, l2, h2⟩ := List.append_of_mem h1
        rw [h2]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
      have e2 : (B + 1) * ((verts r.lhs).map (· + 1)).sum = B * ((verts r.lhs).map (· + 1)).sum + ((verts r.lhs).map (· + 1)).sum :=
        Nat.succ_mul _ _
      rw [e2] at e; omega
    obtain ⟨b, hb, hrun⟩ := hrun
    have hrun : ∃ f : Nat → Graph, f 0 = start r b ∧ ∀ n, Step r (f n) (f (n+1)) := Classical.byContradiction hrun
    obtain ⟨f, f0, fs⟩ := hrun
    have finv : ∀ n, Inv r (f n) := by
      intro n
      induction n with
      | zero => rw [f0]; exact start_inv cov b
      | succ n ih => exact inv_step covR same hiso ih (fs n)
    have flen : ∀ n, (f n).length = (f 0).length := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => have := step_length (fs n); omega
    obtain ⟨s, hs⟩ := h
    have back : ∀ i j, Iso (f (i+1)) (f (j+1)) → Iso (f i) (f j) := by
      intro i j hi
      have a1 : Active r (f i) := ⟨_, fs i⟩
      have a2 : Active r (f j) := ⟨_, fs j⟩
      exact hs _ _ a1 a2 ((uniq (finv i) (s.step _ a1) (fs i)).trans (hi.trans (uniq (finv j) (fs j) (s.step _ a2))))
    have shift : ∀ i d, Iso (f i) (f (i + d)) → Iso (f 0) (f d) := by
      intro i
      induction i with
      | zero => intro d h; rwa [Nat.zero_add] at h
      | succ i ih => intro d h; exact ih d (back i (i + d) (by rwa [show i + 1 + d = i + d + 1 by omega] at h))
    -- the run returns to its first graph
    have hret : ∃ p, 1 ≤ p ∧ Iso (f 0) (f p) := by
      obtain ⟨U, hU⟩ := finitely_many (f 0).length
      apply Classical.byContradiction
      intro hno
      have hpw : ((List.range (U.length + 1)).map f).Pairwise (fun G H => ¬ Iso G H) := by
        rw [List.pairwise_map]
        refine List.pairwise_lt_range.imp ?_
        intro i j hij hi
        refine hno ⟨j - i, by omega, shift i (j - i) ?_⟩
        rwa [show i + (j - i) = j by omega]
      have := length_le_of_cover hpw (N := U) (by
        intro G hG
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hG
        exact hU _ (flen i))
      rw [List.length_map, List.length_range] at this; omega
    obtain ⟨p, ⟨hp1, hpi⟩, hmin⟩ := exists_least hret
    by_cases hp : p = 1
    · subst hp
      have h1 := fs 0
      rw [f0] at h1 hpi
      exact start_fixed hrig cov same hlen (by omega) h1 hpi
    · -- a cycle of length at least two
      exfalso
      have dist : ∀ i j, i < p → j < p → Iso (f i) (f j) → i = j := by
        have key : ∀ i j, i < j → j < p → ¬ Iso (f i) (f j) := by
          intro i j hij hj hi
          refine hmin (j - i) (by omega) ⟨by omega, shift i (j - i) ?_⟩
          rwa [show i + (j - i) = j by omega]
        intro i j hi hj hij
        rcases Nat.lt_trichotomy i j with h1 | h1 | h1
        · exact absurd hij (key i j h1 hj)
        · exact h1
        · exact absurd hij.symm (key j i h1 hi)
      let l := (List.range p).map f
      have mem : ∀ K, K ∈ l ↔ ∃ i, i < p ∧ f i = K := by
        intro K; simp only [l, List.mem_map, List.mem_range]
      have hpw : l.Pairwise (fun G H => ¬ Iso G H) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro i j hi hj hij hiso
        have := dist i j (List.mem_range.1 hi) (List.mem_range.1 hj) hiso; omega
      -- the next graph of the cycle
      have next : ∀ i, i < p → Iso (f (i+1)) (f ((i+1) % p)) := by
        intro i hi
        by_cases h1 : i + 1 = p
        · rw [h1, Nat.mod_self]; exact hpi.symm
        · rw [Nat.mod_eq_of_lt (by omega)]; exact Iso.refl _
      let g : Graph → Nat := fun K => if h : ∃ i, i < p ∧ f i = K then Classical.choose h else 0
      have hgf : ∀ i, i < p → g (f i) = i := by
        intro i hi
        have h1 : ∃ j, j < p ∧ f j = f i := ⟨i, hi, rfl⟩
        have h2 := Classical.choose_spec h1
        have h3 : g (f i) = Classical.choose h1 := dite_eq_left h1
        rw [h3]
        exact dist _ _ h2.1 hi (by rw [h2.2]; exact Iso.refl _)
      have hl : l ≠ [] := by
        intro h0
        have : l.length = 0 := by rw [h0]; rfl
        simp [l] at this; omega
      refine graded_connected hne hc hl hpw ?_ ?_ ?_ (p := p) (by omega) g ?_ ⟨s, hs⟩
      · intro K hK; obtain ⟨i, _, rfl⟩ := (mem K).1 hK; exact hconn _ (finv i)
      · intro K hK; obtain ⟨i, _, rfl⟩ := (mem K).1 hK; exact ⟨_, fs i⟩
      · intro K hK H hst
        obtain ⟨i, hi, rfl⟩ := (mem K).1 hK
        exact ⟨f ((i+1) % p), (mem _).2 ⟨_, Nat.mod_lt _ (by omega), rfl⟩, (uniq (finv i) hst (fs i)).trans (next i hi)⟩
      · intro K hK H hst K' hK' hi'
        obtain ⟨i, hi, rfl⟩ := (mem K).1 hK
        obtain ⟨j, hj, rfl⟩ := (mem K').1 hK'
        rw [hgf i hi, hgf j hj, Nat.mod_eq_of_lt hj]
        exact dist _ _ hj (Nat.mod_lt _ (by omega)) (hi'.symm.trans ((uniq (finv i) hst (fs i)).trans (next i hi)))
  · -- only loops: there is only one vertex
    have loop : ∀ e ∈ r.lhs, e.1 = e.2 := fun e he => Classical.byContradiction (fun h => hnl ⟨e, he, h⟩)
    obtain ⟨e, L, hr⟩ := List.exists_cons_of_ne_nil hne
    have he : e ∈ r.lhs := by rw [hr]; exact List.mem_cons_self
    have one : ∀ x, V r.lhs x → x = e.1 :=
      hc (fun x => x = e.1) (fun d hd => by rw [loop d hd]) ⟨e.1, V_fst he, rfl⟩
    have h1 : r.lhs = List.replicate r.lhs.length (e.1, e.1) := by
      rw [List.eq_replicate_iff]
      exact ⟨rfl, fun d hd => Prod.ext (one _ (V_fst hd)) (one _ (V_snd hd))⟩
    have h2 : r.rhs = List.replicate r.rhs.length (e.1, e.1) := by
      rw [List.eq_replicate_iff]
      exact ⟨rfl, fun d hd => Prod.ext (one _ (nocreate _ (V_fst hd))) (one _ (nocreate _ (V_snd hd)))⟩
    rw [h1, h2, hlen]

/-- **Reversible rules with a connected rigid left-hand side change nothing or add edges.** -/
theorem rigid_rules {r : Rule} (hc : Conn r.lhs) (hne : r.lhs ≠ []) (hrig : Rigid r.lhs) (h : ∃ s : Scheduler r, s.Reversible) :
    r.lhs.Perm r.rhs ∨ r.lhs.length < r.rhs.length := by
  have h1 := (connected_rules hc hne h).2.1
  by_cases h2 : r.lhs.length = r.rhs.length
  · exact Or.inl (rigid_same_length hc hne hrig h2 h)
  · exact Or.inr (by omega)

end Sched
