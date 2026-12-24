/-
  Sched/Losing.lean -- a rule that creates no vertex and loses loops, or loses edges that are not loops,
  has no reversible scheduler (`losing_rule`).

  All graphs on `n = 2w` vertices are counted, where `w` is the number of variables of the left-hand side.
  There are at least `W ^ n²` of them up to isomorphism with multiplicities of order `W`, but in an inactive
  graph two multiplicities are bounded, and a run ends after at most `t = O(W)` steps.
-/
import Sched.Halting
namespace Sched

/-! ### loops and other edges -/

/-- `cnt true` counts the loops, `cnt false` the other edges. -/
def cnt (b : Bool) (G : Graph) : Nat := G.countP (fun e => (e.1 == e.2) == b)

theorem cnt_perm {b : Bool} {G H : Graph} (h : G.Perm H) : cnt b G = cnt b H := h.countP_eq _
theorem cnt_append {b : Bool} {G H : Graph} : cnt b (G ++ H) = cnt b G + cnt b H := List.countP_append

theorem cnt_map {b : Bool} {f : Nat → Nat} : ∀ {G : Graph}, InjOn f (V G) → cnt b (G.map (ren f)) = cnt b G
  | [], _ => rfl
  | e :: G, h => by
    have ih := cnt_map (b := b) (G := G) (fun x y hx hy => h x y (V_cons.2 (Or.inr hx)) (V_cons.2 (Or.inr hy)))
    have he : ((ren f e).1 == (ren f e).2) = (e.1 == e.2) := by
      by_cases h1 : e.1 = e.2
      · simp [ren, h1]
      · have h2 : ¬ f e.1 = f e.2 := fun h3 => h1 (h _ _ (V_cons.2 (Or.inl (Or.inl rfl))) (V_cons.2 (Or.inl (Or.inr rfl))) h3)
        show (f e.1 == f e.2) = (e.1 == e.2)
        rw [beq_eq_false_iff_ne.2 h2, beq_eq_false_iff_ne.2 h1]
    simp only [cnt] at ih ⊢
    rw [List.map_cons, List.countP_cons, List.countP_cons, ih, he]

theorem cnt_iso {b : Bool} {G H : Graph} (h : Iso G H) : cnt b G = cnt b H := by
  obtain ⟨f, hf, hp⟩ := h
  rw [← cnt_perm hp, cnt_map hf]

theorem cnt_le_length (b : Bool) (G : Graph) : cnt b G ≤ G.length := List.countP_le_length

theorem count_le_cnt (G : Graph) (e : Edge) : G.count e ≤ cnt (e.1 == e.2) G := by
  rw [List.count]
  apply List.countP_mono_left
  intro d _ hd
  have : d = e := by simpa using hd
  subst this; simp

/-! ### graphs given by multiplicities -/

def gr (P : List Edge) (μ : Edge → Nat) : Graph := P.flatMap (fun e => List.replicate (μ e) e)

theorem gr_cons (e : Edge) (P : List Edge) (μ : Edge → Nat) : gr (e :: P) μ = List.replicate (μ e) e ++ gr P μ := rfl

theorem gr_congr {P : List Edge} {μ ν : Edge → Nat} (h : ∀ e ∈ P, μ e = ν e) : gr P μ = gr P ν := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rw [gr_cons, gr_cons, h e List.mem_cons_self, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]

theorem gr_perm {P Q : List Edge} (h : P.Perm Q) (μ : Edge → Nat) : (gr P μ).Perm (gr Q μ) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons e _ ih => rw [gr_cons, gr_cons]; exact ih.append_left _
  | swap e d P =>
    rw [gr_cons, gr_cons, gr_cons, gr_cons, ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mem_gr {P : List Edge} {μ : Edge → Nat} {e : Edge} (h : e ∈ gr P μ) : e ∈ P := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 h
  rw [List.eq_of_mem_replicate he]; exact hd

theorem count_gr {μ : Edge → Nat} : ∀ {P : List Edge}, P.Nodup → ∀ {e : Edge}, e ∈ P → (gr P μ).count e = μ e
  | d :: P, hP, e, he => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hP
    rw [gr_cons, List.count_append, List.count_replicate]
    by_cases h : e = d
    · subst h
      rw [List.count_eq_zero_of_not_mem (fun h => h1 (mem_gr h))]; simp
    · have h' : ¬ d = e := fun h' => h h'.symm
      rcases List.mem_cons.1 he with h3 | h3
      · exact absurd h3 h
      · rw [count_gr h2 h3]; simp [h']

theorem gr_length_le {P : List Edge} {μ : Edge → Nat} {M : Nat} (h : ∀ e ∈ P, μ e ≤ M) : (gr P μ).length ≤ P.length * M := by
  induction P with
  | nil => simp [gr]
  | cons e P ih =>
    rw [gr_cons, List.length_append, List.length_replicate, List.length_cons, Nat.succ_mul]
    have h1 := h e List.mem_cons_self
    have h2 := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    omega

/-- the pairs of numbers below `n` -/
def pos (n : Nat) : List Edge := (List.range n).flatMap (fun i => (List.range n).map (fun j => (i, j)))

theorem mem_pos {n : Nat} {e : Edge} : e ∈ pos n ↔ e.1 < n ∧ e.2 < n := by
  simp only [pos, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨hi, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨e.1, h1, e.2, h2, rfl⟩

theorem pos_aux (n : Nat) : ∀ m, ((List.range m).flatMap (fun i => (List.range n).map (fun j => ((i, j) : Edge)))).Nodup ∧
    ((List.range m).flatMap (fun i => (List.range n).map (fun j => ((i, j) : Edge)))).length = m * n
  | 0 => by simp
  | m+1 => by
    obtain ⟨h1, h2⟩ := pos_aux n m
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨List.nodup_append.2 ⟨h1, ?_, ?_⟩, ?_⟩
    · exact (List.nodup_range).map _ (fun a b hab h => hab (congrArg Prod.snd h))
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
      obtain ⟨i, hi, j, _, rfl⟩ := ha
      obtain ⟨j', _, h⟩ := hb
      have := congrArg Prod.fst h; simp at this; omega
    · rw [List.length_append, h2, List.length_map, List.length_range, Nat.succ_mul]

theorem pos_nodup (n : Nat) : (pos n).Nodup := (pos_aux n n).1
theorem pos_length (n : Nat) : (pos n).length = n * n := (pos_aux n n).2

/-- A graph on the vertices below `n` is given by its multiplicities. -/
theorem gr_count {n : Nat} {G : Graph} (h : ∀ v, V G v → v < n) : G.Perm (gr (pos n) (fun e => G.count e)) := by
  apply List.perm_iff_count.2
  intro e
  by_cases he : e ∈ pos n
  · rw [count_gr (pos_nodup n) he]
  · have h1 : e ∉ G := fun hG => he (mem_pos.2 ⟨h _ (V_fst hG), h _ (V_snd hG)⟩)
    rw [List.count_eq_zero_of_not_mem h1, List.count_eq_zero_of_not_mem (fun h2 => he (mem_gr h2))]

/-! ### all functions with values at most `M` -/

def funs : List Edge → Nat → List (Edge → Nat)
  | [], _ => [fun _ => 0]
  | e :: P, M => (List.range (M+1)).flatMap (fun k => (funs P M).map (fun f x => if x = e then k else f x))

theorem flatMap_length_eq {α β : Type} {f : α → List β} {B : Nat} : ∀ {l : List α}, (∀ a ∈ l, (f a).length = B) →
    (l.flatMap f).length = l.length * B
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      flatMap_length_eq (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons, Nat.succ_mul]; omega

theorem flatMap_length_le {α β : Type} {f : α → List β} {B : Nat} : ∀ {l : List α}, (∀ a ∈ l, (f a).length ≤ B) →
    (l.flatMap f).length ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := flatMap_length_le (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem funs_length : ∀ (P : List Edge) (M : Nat), (funs P M).length = (M+1) ^ P.length
  | [], M => by simp [funs]
  | e :: P, M => by
    rw [funs, flatMap_length_eq (B := (M+1) ^ P.length), List.length_range, List.length_cons, Nat.pow_succ, Nat.mul_comm]
    intro k _; rw [List.length_map]; exact funs_length P M

theorem funs_le : ∀ {P : List Edge} {M : Nat} {f : Edge → Nat}, f ∈ funs P M → ∀ e, f e ≤ M
  | [], M, f, h, e => by simp only [funs, List.mem_singleton] at h; subst h; exact Nat.zero_le _
  | d :: P, M, f, h, e => by
    simp only [funs, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨k, hk, g, hg, rfl⟩ := h
    show (if e = d then k else g e) ≤ M
    split
    · omega
    · exact funs_le hg e

theorem funs_cover : ∀ {P : List Edge} {M : Nat} (μ : Edge → Nat), (∀ e ∈ P, μ e ≤ M) → ∃ f ∈ funs P M, ∀ e ∈ P, f e = μ e
  | [], _, _, _ => ⟨fun _ => 0, by simp [funs], by simp⟩
  | d :: P, M, μ, h => by
    obtain ⟨g, hg, h1⟩ := funs_cover (P := P) μ (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨fun x => if x = d then μ d else g x, ?_, ?_⟩
    · simp only [funs, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨μ d, by have := h d List.mem_cons_self; omega, g, hg, rfl⟩
    · intro e he
      show (if e = d then μ d else g e) = μ e
      by_cases hed : e = d
      · rw [ite_eq_left hed, hed]
      · rw [ite_eq_right hed]
        rcases List.mem_cons.1 he with h2 | h2
        · exact absurd h2 hed
        · exact h1 e h2

theorem funs_distinct : ∀ {P : List Edge} (M : Nat), P.Nodup → (funs P M).Pairwise (fun f g => ∃ e ∈ P, f e ≠ g e)
  | [], M, _ => by simp [funs]
  | d :: P, M, hP => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hP
    have ih := funs_distinct M h2
    have key : ∀ m, ((List.range m).flatMap (fun k => (funs P M).map (fun f x => if x = d then k else f x))).Pairwise
        (fun f g => ∃ e ∈ d :: P, f e ≠ g e) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.pairwise_append.2 ⟨ihm, ?_, ?_⟩
        · refine ih.map _ ?_
          rintro f g ⟨e, he, hne⟩
          refine ⟨e, List.mem_cons_of_mem _ he, ?_⟩
          have hed : ¬ e = d := fun h => h1 (h ▸ he)
          show (if e = d then m else f e) ≠ (if e = d then m else g e)
          rw [ite_eq_right hed, ite_eq_right hed]; exact hne
        · intro f hf g hg
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hf hg
          obtain ⟨k, hk, f', _, rfl⟩ := hf
          obtain ⟨g', _, rfl⟩ := hg
          refine ⟨d, List.mem_cons_self, ?_⟩
          show (if d = d then k else f' d) ≠ (if d = d then m else g' d)
          rw [ite_eq_left rfl, ite_eq_left rfl]; omega
    exact key (M+1)

/-! ### many graphs -/

/-- loops at `j` in the range from `(j+1)W` to `(j+2)W - 1`, other multiplicities below `W` -/
def rigid (W : Nat) (f : Edge → Nat) (e : Edge) : Nat := (if e.1 = e.2 then (e.1 + 1) * W else 0) + f e

theorem rigid_iso {n W : Nat} (hW : 0 < W) {f g : Edge → Nat} (hf : ∀ e, f e < W) (hg : ∀ e, g e < W)
    (hi : Iso (gr (pos n) (rigid W f)) (gr (pos n) (rigid W g))) : ∀ e ∈ pos n, f e = g e := by
  obtain ⟨φ, hφ, hp⟩ := hi
  have cf : ∀ {h : Edge → Nat} {e : Edge}, e ∈ pos n → (gr (pos n) (rigid W h)).count e = rigid W h e :=
    fun he => count_gr (pos_nodup n) he
  have hV : ∀ {h : Edge → Nat} {v : Nat}, V (gr (pos n) (rigid W h)) v → v < n := by
    rintro h v ⟨e, he, hv⟩
    have := mem_pos.1 (mem_gr he)
    rcases hv with rfl | rfl
    · exact this.1
    · exact this.2
  have hV' : ∀ v, v < n → V (gr (pos n) (rigid W f)) v := by
    intro v hv
    have h1 := cf (h := f) (mem_pos.2 ⟨hv, hv⟩ : (v,v) ∈ pos n)
    have h2 : 0 < rigid W f (v,v) := by
      simp only [rigid, ite_true]
      have : 0 < (v+1) * W := Nat.mul_pos (Nat.succ_pos v) hW
      omega
    exact V_fst (List.count_pos_iff.1 (by omega : 0 < (gr (pos n) (rigid W f)).count (v,v)))
  have fix : ∀ v, V (gr (pos n) (rigid W f)) v → φ v = v := by
    intro v hv
    have hvn := hV hv
    have hw : φ v < n := hV ((V_perm hp).1 (V_map.2 ⟨v, hv, rfl⟩))
    have h1 : (gr (pos n) (rigid W g)).count (φ v, φ v) = (gr (pos n) (rigid W f)).count (v,v) := by
      rw [← hp.count_eq]
      exact count_map_ren hφ (v,v) ⟨hv, hv⟩ _ (fun _ h => h)
    rw [cf (mem_pos.2 ⟨hw, hw⟩), cf (mem_pos.2 ⟨hvn, hvn⟩)] at h1
    simp only [rigid, ite_true] at h1
    have a1 := hf (v,v)
    have a2 := hg (φ v, φ v)
    rcases Nat.lt_trichotomy (φ v) v with h2 | h2 | h2
    · have h3 : (φ v + 1 + 1) * W ≤ (v + 1) * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at h3; omega
    · exact h2
    · have h3 : (v + 1 + 1) * W ≤ (φ v + 1) * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.succ_mul] at h3; omega
  rw [map_ren_id fix] at hp
  intro e he
  have h1 := hp.count_eq e
  rw [cf he, cf he] at h1
  simp only [rigid] at h1; omega

/-! ### the theorem -/

/-- If a run loses value one at a time, there are at most `t+1` times as many graphs as inactive ones. -/
theorem levels_bound (F : List Graph) (π : Graph → Nat) (I : Nat) (h : ∀ q, F.countP (fun G => decide (π G = q)) ≤ I) :
    ∀ t, F.countP (fun G => decide (π G < t)) ≤ t * I
  | 0 => by simp
  | t+1 => by
    have h1 := levels_bound F π I h t
    have h2 := countP_split (fun G => π G < t + 1) (fun G => π G < t) F
    have h3 : F.countP (fun G => decide (π G < t + 1 ∧ π G < t)) = F.countP (fun G => decide (π G < t)) :=
      List.countP_congr (by intro G _; simp only [decide_eq_true_eq]; omega)
    have h4 : F.countP (fun G => decide (π G < t + 1 ∧ ¬ π G < t)) = F.countP (fun G => decide (π G = t)) :=
      List.countP_congr (by intro G _; simp only [decide_eq_true_eq]; omega)
    have h5 := h t
    rw [Nat.succ_mul]; omega

theorem fits_active {r : Rule} {G : Graph} (k : Nat)
    (h : ∀ e : Edge, k ≤ e.1 → e.1 < k + (verts r.lhs).length → k ≤ e.2 → e.2 < k + (verts r.lhs).length → r.lhs.length ≤ G.count e) :
    Active r G := by
  let m : Nat → Nat := fun x => k + (verts r.lhs).idxOf x
  have hm : InjOn m (V r.lhs) := by
    intro x y hx hy hxy
    have h1 : (verts r.lhs).idxOf x = (verts r.lhs).idxOf y := by simp only [m] at hxy; omega
    have h2 := List.idxOf_lt_length_of_mem (mem_verts.2 hx)
    have h3 := List.idxOf_lt_length_of_mem (mem_verts.2 hy)
    have h4 : (verts r.lhs)[(verts r.lhs).idxOf x] = x := List.getElem_idxOf h2
    have h5 : (verts r.lhs)[(verts r.lhs).idxOf y] = y := List.getElem_idxOf h3
    rw [← h4, ← h5]; congr 1
  have hr : ∀ x, V r.lhs x → k ≤ m x ∧ m x < k + (verts r.lhs).length := by
    intro x hx
    have := List.idxOf_lt_length_of_mem (mem_verts.2 hx)
    simp only [m]; omega
  obtain ⟨C, hC⟩ := exists_compl (r.lhs.map (ren m)) G (by
    intro e
    by_cases he : e ∈ r.lhs.map (ren m)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      have h1 := hr _ (V_fst hd)
      have h2 := hr _ (V_snd hd)
      have h3 := h (ren m d) h1.1 h1.2 h2.1 h2.2
      have h4 : (r.lhs.map (ren m)).count (ren m d) ≤ (r.lhs.map (ren m)).length := List.count_le_length
      rw [List.length_map] at h4; omega
    · rw [List.count_eq_zero_of_not_mem he]; exact Nat.zero_le _)
  obtain ⟨m', _, hs⟩ := step_of_match hm hC
  exact ⟨_, _, _, hs⟩

/-- **A rule that creates no vertex and loses loops, or loses other edges, has no reversible scheduler.** -/
theorem losing_rule {r : Rule} (hno : ∀ v, V r.rhs v → V r.lhs v) (b : Bool) (hlt : cnt b r.rhs < cnt b r.lhs) :
    ¬ ∃ s : Scheduler r, s.Reversible := by
  classical
  rintro ⟨s, hs⟩
  let w := (verts r.lhs).length
  let n := w + w
  let P := pos n
  let ℓ := r.lhs.length
  let β := cnt (!b) r.rhs
  -- constants: `K` and the final contradiction
  let K := 2 * ((1 + β) * ((n * n) * (n + 1)))
  let c := (n * n) * ((n * n) * (ℓ * ℓ))
  let W := c * K ^ (n * n - 1) + 1
  let t := (n * n) * ((n + 1) * W)
  let B := (1 + β) * t
  have hℓ : 1 ≤ ℓ := by
    have h1 := cnt_le_length b r.lhs
    show 1 ≤ r.lhs.length; omega
  have hw : 1 ≤ w := by
    obtain ⟨e, L, hr⟩ := List.exists_cons_of_ne_nil (l := r.lhs) (by intro h; have h1 : ℓ = 0 := by show r.lhs.length = 0; rw [h]; rfl
                                                                     omega)
    have : e.1 ∈ verts r.lhs := mem_verts.2 (V_fst (by rw [hr]; exact List.mem_cons_self))
    exact List.length_pos_of_mem this
  have hn : 1 ≤ n := by show 1 ≤ w + w; omega
  have hnn : 2 ≤ n * n := by
    have : 2 * 1 ≤ n * n := Nat.mul_le_mul (by show 2 ≤ w + w; omega) hn
    omega
  have hW : 0 < W := Nat.succ_pos _
  have hP : P.length = n * n := pos_length n
  have htB : t ≤ B := by
    show t ≤ (1 + β) * t
    rw [Nat.add_mul]; omega
  -- the closed set of graphs
  let Good : Graph → Prop := fun G => cnt b G ≤ t ∧ cnt (!b) G + β * cnt b G ≤ B
  obtain ⟨F, fP, fM, fC⟩ := exists_reps (((funs P B).map (gr P)).filter (fun G => decide (Good G)))
  have fG : ∀ G ∈ F, (∀ v, V G v → v < n) ∧ Good G := by
    intro G hG
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (fM G hG)
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 h1
    refine ⟨?_, of_decide_eq_true h2⟩
    rintro v ⟨e, he, hv⟩
    have := mem_pos.1 (mem_gr he)
    rcases hv with rfl | rfl
    · exact this.1
    · exact this.2
  have small : ∀ G, Good G → ∀ e, G.count e ≤ B := by
    intro G hG e
    have h1 := count_le_cnt G e
    obtain ⟨h2, h3⟩ := hG
    by_cases hb : (e.1 == e.2) = b
    · rw [hb] at h1; omega
    · have hb' : (e.1 == e.2) = !b := by cases b <;> simp_all
      rw [hb'] at h1; omega
  have fI : ∀ G, (∀ v, V G v → v < n) → Good G → ∃ K ∈ F, Iso G K := by
    intro G hV hG
    obtain ⟨f, hf, h1⟩ := funs_cover (P := P) (M := B) (fun e => G.count e) (fun e _ => small G hG e)
    have hp : G.Perm (gr P f) := (gr_count hV).trans (List.Perm.of_eq (gr_congr (fun e he => (h1 e he).symm)))
    have hG' : Good (gr P f) := ⟨by rw [← cnt_perm hp]; exact hG.1, by rw [← cnt_perm hp, ← cnt_perm hp]; exact hG.2⟩
    obtain ⟨K, hK, hi⟩ := fC (gr P f) (List.mem_filter.2 ⟨List.mem_map.2 ⟨f, hf, rfl⟩, decide_eq_true hG'⟩)
    exact ⟨K, hK, (Iso.of_perm hp).trans hi⟩
  -- how a step changes the numbers
  have change : ∀ {G H}, Step r G H → cnt b H + 1 ≤ cnt b G ∧ cnt (!b) H ≤ cnt (!b) G + β ∧ ∀ v, V H v → V G v := by
    rintro G H ⟨C, m, h⟩
    have e1 : ∀ b', cnt b' G = cnt b' C + cnt b' r.lhs := by
      intro b'; rw [cnt_perm h.src, cnt_append, cnt_map (fun x y hx hy => h.inj x y (Or.inl hx) (Or.inl hy))]
    have e2 : ∀ b', cnt b' H = cnt b' C + cnt b' r.rhs := by
      intro b'; rw [cnt_perm h.tgt, cnt_append, cnt_map (fun x y hx hy => h.inj x y (Or.inr hx) (Or.inr hy))]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, e2]; omega
    · rw [e1, e2]; show _ + β ≤ _; omega
    · intro v hv
      rcases V_append.1 ((V_perm h.tgt).1 hv) with h1 | h1
      · exact (V_perm h.src).2 (V_append.2 (Or.inl h1))
      · obtain ⟨x, hx, rfl⟩ := V_map.1 h1
        exact (V_perm h.src).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hno x hx, rfl⟩)))
  have closed : ∀ G ∈ F, ∀ H, Step r G H → ∃ K ∈ F, Iso H K := by
    intro G hG H hst
    obtain ⟨h1, h2, h3⟩ := change hst
    obtain ⟨h4, h5, h6⟩ := fG G hG
    refine fI H (fun v hv => h4 v (h3 v hv)) ⟨by omega, ?_⟩
    have h7 : β * (cnt b H + 1) ≤ β * cnt b G := Nat.mul_le_mul_left β h1
    rw [Nat.mul_succ] at h7; omega
  -- each level has at most as many graphs as there are inactive graphs
  let I := F.countP (fun G => decide (¬ Active r G))
  have level : ∀ q, F.countP (fun G => decide (cnt b G = q)) ≤ I := by
    intro q
    have main := count_lemma s hs F fP closed (fun G => cnt b G < q) (fun G => cnt b G ≤ q) (fun G h => by omega)
      (fun G H K h hst hi => by have h1 := (change hst).1; have h2 := cnt_iso (b := b) hi; omega)
    have h1 : F.countP (fun G => decide (cnt b G = q)) = F.countP (fun G => decide (cnt b G ≤ q ∧ ¬ cnt b G < q)) :=
      List.countP_congr (by intro G _; simp only [decide_eq_true_eq]; omega)
    have h2 : F.countP (fun G => decide (cnt b G ≤ q ∧ ¬ Active r G)) ≤ I :=
      List.countP_mono_left (by intro G _ h; simp only [decide_eq_true_eq] at h ⊢; exact h.2)
    omega
  have total : F.length ≤ (t + 1) * I := by
    have h1 := levels_bound F (cnt b) I level (t + 1)
    have h2 : F.countP (fun G => decide (cnt b G < t + 1)) = F.length := by
      apply List.countP_eq_length.2
      intro G hG; have := (fG G hG).2.1; simp only [decide_eq_true_eq]; omega
    omega
  -- there are many graphs
  have many : W ^ (n * n) ≤ F.length := by
    have h1 : ((funs P (W - 1)).map (fun f => gr P (rigid W f))).length = W ^ (n * n) := by
      rw [List.length_map, funs_length, hP, Nat.sub_add_cancel hW]
    rw [← h1]
    apply length_le_of_cover
    · refine (List.Pairwise.and_mem.1 (funs_distinct (W - 1) (pos_nodup n))).map _ ?_
      rintro f g ⟨hf, hg, e, he, hne⟩ hi
      exact hne (rigid_iso hW (fun d => by have := funs_le hf d; omega) (fun d => by have := funs_le hg d; omega) hi e he)
    · intro G hG
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hG
      have hfW := funs_le hf
      have hb : ∀ e ∈ P, rigid W f e ≤ (n + 1) * W := by
        intro e he
        have h2 := (mem_pos.1 he).1
        have h3 := hfW e
        have h4 : (e.1 + 1) * W ≤ n * W := Nat.mul_le_mul_right W h2
        rw [Nat.succ_mul]
        simp only [rigid]
        split <;> omega
      have hlen := gr_length_le hb
      rw [hP] at hlen
      apply fI
      · rintro v ⟨e, he, hv⟩
        have := mem_pos.1 (mem_gr he)
        rcases hv with rfl | rfl
        · exact this.1
        · exact this.2
      · have h5 := cnt_le_length b (gr P (rigid W f))
        have h6 := cnt_le_length (!b) (gr P (rigid W f))
        have h7 : β * cnt b (gr P (rigid W f)) ≤ β * t := Nat.mul_le_mul_left β (Nat.le_trans h5 hlen)
        refine ⟨Nat.le_trans h5 hlen, ?_⟩
        show _ ≤ (1 + β) * t
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.le_trans h6 hlen) h7
  -- there are few inactive graphs
  have few : I ≤ c * (B + 1) ^ (n * n - 2) := by
    let N : List Graph := P.flatMap (fun e₁ => (P.erase e₁).flatMap (fun e₂ => (List.range ℓ).flatMap (fun k₁ =>
      (List.range ℓ).flatMap (fun k₂ => (funs ((P.erase e₁).erase e₂) B).map (fun f =>
        List.replicate k₁ e₁ ++ (List.replicate k₂ e₂ ++ gr ((P.erase e₁).erase e₂) f))))))
    have hN : N.length ≤ c * (B + 1) ^ (n * n - 2) := by
      have h1 : N.length ≤ P.length * (P.length * (ℓ * (ℓ * (B + 1) ^ (n * n - 2)))) := by
        apply flatMap_length_le
        intro e₁ he₁
        have g1 : (P.erase e₁).length = P.length - 1 := List.length_erase_of_mem he₁
        refine Nat.le_trans (flatMap_length_le (B := ℓ * (ℓ * (B + 1) ^ (n * n - 2))) ?_) (Nat.mul_le_mul_right _ (by omega))
        intro e₂ he₂
        have g2 : ((P.erase e₁).erase e₂).length = n * n - 2 := by
          rw [List.length_erase_of_mem he₂, g1, hP]; omega
        have g3 : (List.range ℓ).length = ℓ := List.length_range
        rw [flatMap_length_eq (B := ℓ * (B + 1) ^ (n * n - 2)), g3]
        · exact Nat.le_refl _
        intro k₁ _
        rw [flatMap_length_eq (B := (B + 1) ^ (n * n - 2)), g3]
        intro k₂ _
        rw [List.length_map, funs_length, g2]
      rw [hP] at h1
      have h2 : n * n * (n * n * (ℓ * (ℓ * (B + 1) ^ (n * n - 2)))) = c * (B + 1) ^ (n * n - 2) := by
        show _ = n * n * (n * n * (ℓ * ℓ)) * _
        simp only [Nat.mul_assoc]
      omega
    refine Nat.le_trans ?_ hN
    show F.countP _ ≤ _
    rw [List.countP_eq_length_filter]
    apply length_le_of_cover (fP.filter _)
    intro G hG
    obtain ⟨hG, hd⟩ := List.mem_filter.1 hG
    have hd : ¬ Active r G := of_decide_eq_true hd
    obtain ⟨hV, hg⟩ := fG G hG
    -- the left-hand side fits on neither half
    have half : ∀ k, k + w ≤ n → ∃ e ∈ P, (k ≤ e.1 ∧ e.1 < k + w) ∧ G.count e < ℓ := by
      intro k hk
      apply Classical.byContradiction
      intro hno'
      apply hd
      apply fits_active k
      intro e h1 h2 h3 h4
      apply Nat.le_of_not_lt
      intro h5
      exact hno' ⟨e, mem_pos.2 ⟨by omega, by omega⟩, ⟨h1, h2⟩, h5⟩
    obtain ⟨e₁, m₁, r₁, l₁⟩ := half 0 (by show 0 + w ≤ w + w; omega)
    obtain ⟨e₂, m₂, r₂, l₂⟩ := half w (Nat.le_refl _)
    have hne : e₂ ≠ e₁ := by intro h; subst h; omega
    have m₂' : e₂ ∈ P.erase e₁ := (List.mem_erase_of_ne hne).2 m₂
    obtain ⟨f, hf, h1⟩ := funs_cover (P := (P.erase e₁).erase e₂) (M := B) (fun e => G.count e) (fun e _ => small G hg e)
    refine ⟨List.replicate (G.count e₁) e₁ ++ (List.replicate (G.count e₂) e₂ ++ gr ((P.erase e₁).erase e₂) f), ?_, ?_⟩
    · simp only [N, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨e₁, m₁, e₂, m₂', G.count e₁, l₁, G.count e₂, l₂, f, hf, rfl⟩
    · apply Iso.of_perm
      refine (gr_count hV).trans ?_
      have hp : P.Perm (e₁ :: e₂ :: (P.erase e₁).erase e₂) :=
        (List.perm_cons_erase m₁).trans ((List.perm_cons_erase m₂').cons e₁)
      refine (gr_perm hp _).trans ?_
      rw [gr_cons, gr_cons, gr_congr h1]
  -- comparison
  have hK : 1 ≤ K := by
    show 1 ≤ 2 * ((1 + β) * ((n * n) * (n + 1)))
    have : 0 < (1 + β) * ((n * n) * (n + 1)) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.succ_pos n))
    omega
  have ht1 : 1 ≤ t := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.succ_pos n) hW)
  have hB2 : 2 * B = K * W := by
    show 2 * ((1 + β) * ((n * n) * ((n + 1) * W))) = 2 * ((1 + β) * ((n * n) * (n + 1))) * W
    simp only [Nat.mul_assoc]
  have hB1 : B + 1 ≤ K * W := by omega
  have ht2 : t + 1 ≤ K * W := by omega
  have e1 : n * n - 1 = (n * n - 2) + 1 := by omega
  have e2 : n * n = (n * n - 1) + 1 := by omega
  have final : W ^ (n * n) ≤ c * K ^ (n * n - 1) * W ^ (n * n - 1) := by
    calc W ^ (n * n) ≤ (t + 1) * I := Nat.le_trans many total
      _ ≤ (K * W) * (c * (K * W) ^ (n * n - 2)) :=
          Nat.mul_le_mul ht2 (Nat.le_trans few (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hB1 _)))
      _ = c * ((K * W) ^ (n * n - 2) * (K * W)) := by
          rw [Nat.mul_left_comm, Nat.mul_comm (K * W)]
      _ = c * (K * W) ^ ((n * n - 2) + 1) := by rw [← Nat.pow_succ]
      _ = c * (K * W) ^ (n * n - 1) := by rw [← e1]
      _ = c * K ^ (n * n - 1) * W ^ (n * n - 1) := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have last : W ^ (n * n) = W ^ (n * n - 1) * W := by
    calc W ^ (n * n) = W ^ ((n * n - 1) + 1) := by rw [← e2]
      _ = W ^ (n * n - 1) * W := Nat.pow_succ _ _
  have hpos : 0 < W ^ (n * n - 1) := Nat.pow_pos hW
  rw [last, Nat.mul_comm (W ^ (n * n - 1))] at final
  have := Nat.le_of_mul_le_mul_right final hpos
  have hWd : W = c * K ^ (n * n - 1) + 1 := rfl
  omega

end Sched
