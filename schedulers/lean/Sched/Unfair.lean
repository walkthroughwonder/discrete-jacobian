/-
  Sched/Unfair.lean -- the cut  `a→b ⟹ a→c, d→b`  has reversible schedulers (`cut_table`), but none of them is fair.

  A cut does not change the degrees of the old vertices, and its new edges end in leaves.  If every edge is cut sooner or later, only
  edges with a leaf remain, and the graph is then determined by its number of edges and the degrees of its other vertices.  So the
  runs that start from the path with three edges and from a cycle of length two together with a separate edge meet.
-/
import Sched.Halting
namespace Sched

/-- the number of edges between different vertices neither of which is a leaf -/
def inner (G : Graph) : Nat := G.countP (fun e => e.1 != e.2 && degAt G e.1 != 1 && degAt G e.2 != 1)

theorem inner_iso {G H : Graph} : Iso G H → inner G = inner H := by
  rintro ⟨φ, hφ, hp⟩
  unfold inner
  rw [← hp.countP_eq, List.countP_map]
  apply List.countP_congr
  intro d hd
  have h1 := (deg_iso hφ hp (V_fst hd)).2
  have h2 := (deg_iso hφ hp (V_snd hd)).2
  have h3 : φ d.1 = φ d.2 ↔ d.1 = d.2 := ⟨fun h => hφ _ _ (V_fst hd) (V_snd hd) h, fun h => by rw [h]⟩
  simp only [Function.comp, ren, h1, h2, Bool.and_eq_true, bne_iff_ne, ne_eq, h3]

theorem inner_append {G H : Graph} (d : Dj G H) : inner (G ++ H) = inner G + inner H := by
  unfold inner
  rw [List.countP_append]
  congr 1 <;> (apply List.countP_congr; intro e he)
  · rw [degAt_append, degAt_append, degAt_eq_zero (d _ (V_fst he)), degAt_eq_zero (d _ (V_snd he))]
    simp only [Nat.add_zero]
  · rw [degAt_append, degAt_append, degAt_eq_zero (d.symm _ (V_fst he)), degAt_eq_zero (d.symm _ (V_snd he))]
    simp only [Nat.zero_add]

theorem inner_un : ∀ {Ks : List Graph} {G : Graph}, Un Ks G → inner G = (Ks.map inner).sum
  | [], G, h => by rw [show G = [] from h]; rfl
  | K :: Ks, G, ⟨K', D, h1, h2, h3, h4⟩ => by
    rw [inner_iso (Iso.of_perm h4), inner_append h3, ← inner_iso h1, inner_un h2, List.map_cons, List.sum_cons]

/-! ### one cut -/

/-- A cut keeps the degrees of the old vertices. -/
theorem cut_deg {G H C : Graph} {m : Nat → Nat} (h : StepAt cut G H C m) {v : Nat} (hv : V G v) : degAt H v = degAt G v := by
  have n2 : ¬ V G (m 2) := h.new 2 ⟨⟨(0,2), by simp [cut], Or.inr rfl⟩, by rintro ⟨e, he, hv⟩; simp [cut] at he; subst he; simp at hv⟩
  have n3 : ¬ V G (m 3) := h.new 3 ⟨⟨(3,1), by simp [cut], Or.inl rfl⟩, by rintro ⟨e, he, hv⟩; simp [cut] at he; subst he; simp at hv⟩
  have h2 : ¬ m 2 = v := fun hh => n2 (hh ▸ hv)
  have h3 : ¬ m 3 = v := fun hh => n3 (hh ▸ hv)
  have a1 : degAt H v = degAt (C ++ [(m 0, m 2), (m 3, m 1)]) v := degAt_perm h.tgt v
  have a2 : degAt G v = degAt (C ++ [(m 0, m 1)]) v := degAt_perm h.src v
  rw [a1, a2, degAt_append, degAt_append]
  simp only [degAt, List.countP_cons, List.countP_nil, beq_iff_eq, h2, h3, ite_false]; omega

/-- Only the cut of an inner edge changes the number of inner edges. -/
theorem cut_inner {G H C : Graph} {m : Nat → Nat} (h : StepAt cut G H C m) :
    inner G = inner H + (if degAt G (m 0) ≠ 1 ∧ degAt G (m 1) ≠ 1 then 1 else 0) := by
  have v0 : cut.var 0 := Or.inl ⟨(0,1), by simp [cut], Or.inl rfl⟩
  have v1 : cut.var 1 := Or.inl ⟨(0,1), by simp [cut], Or.inr rfl⟩
  have h01 : m 0 ≠ m 1 := fun hh => absurd (h.inj _ _ v0 v1 hh) (by omega)
  have f2 : cut.fresh 2 := ⟨⟨(0,2), by simp [cut], Or.inr rfl⟩, by rintro ⟨e, he, hv⟩; simp [cut] at he; subst he; simp at hv⟩
  have f3 : cut.fresh 3 := ⟨⟨(3,1), by simp [cut], Or.inl rfl⟩, by rintro ⟨e, he, hv⟩; simp [cut] at he; subst he; simp at hv⟩
  have h23 : m 2 ≠ m 3 := fun hh => absurd (h.inj _ _ (Or.inr f2.1) (Or.inr f3.1) hh) (by omega)
  have src : G.Perm (C ++ [(m 0, m 1)]) := h.src
  have tgt : H.Perm (C ++ [(m 0, m 2), (m 3, m 1)]) := h.tgt
  have VC : ∀ v, V C v → V G v := fun v hv => (V_perm src).2 (V_append.2 (Or.inl hv))
  have V0 : V G (m 0) := (V_perm src).2 (V_append.2 (Or.inr ⟨(m 0, m 1), by simp, Or.inl rfl⟩))
  have V1 : V G (m 1) := (V_perm src).2 (V_append.2 (Or.inr ⟨(m 0, m 1), by simp, Or.inr rfl⟩))
  -- the created vertices are leaves
  have leaf : ∀ w, (w = m 2 ∨ w = m 3) → degAt H w = 1 := by
    intro w hw
    have hn : ¬ V G w := by rcases hw with rfl | rfl; exact h.new 2 f2; exact h.new 3 f3
    have e0 : ¬ m 0 = w := fun hh => hn (hh ▸ V0)
    have e1 : ¬ m 1 = w := fun hh => hn (hh ▸ V1)
    have a1 : degAt H w = degAt (C ++ [(m 0, m 2), (m 3, m 1)]) w := degAt_perm tgt w
    rw [a1, degAt_append, degAt_eq_zero (fun hh => hn (VC _ hh))]
    simp only [degAt, List.countP_cons, List.countP_nil, beq_iff_eq, e0, e1, ite_false]
    rcases hw with rfl | rfl
    · simp [h23.symm]
    · simp [h23]
  unfold inner
  rw [src.countP_eq, tgt.countP_eq, List.countP_append, List.countP_append]
  have e1 : [(m 0, m 2), (m 3, m 1)].countP (fun e => e.1 != e.2 && degAt H e.1 != 1 && degAt H e.2 != 1) = 0 := by
    simp [leaf (m 2) (Or.inl rfl), leaf (m 3) (Or.inr rfl)]
  have e2 : [(m 0, m 1)].countP (fun e => e.1 != e.2 && degAt G e.1 != 1 && degAt G e.2 != 1) =
      (if degAt G (m 0) ≠ 1 ∧ degAt G (m 1) ≠ 1 then 1 else 0) := by
    simp [List.countP_cons, h01]
  rw [e1, e2, Nat.add_zero]
  congr 1
  apply List.countP_congr
  intro d hd
  rw [cut_deg h (VC _ (V_fst hd)), cut_deg h (VC _ (V_snd hd))]

theorem cut_active {G H : Graph} (h : Step cut G H) : Active cut H := by
  obtain ⟨C, a, b, c, d, hab, hcd, hc, hd, hs, ht⟩ := cut_elim h
  have ha : V G a := (V_perm hs).2 (V_append.2 (Or.inr ⟨(a,b), by simp, Or.inl rfl⟩))
  have hm : (a, c) ∈ H := ht.mem_iff.2 (by simp)
  have hac : a ≠ c := fun hh => hc (hh ▸ ha)
  exact ⟨_, cut_intro (c := top H) (d := top H + 1) hac (by omega) (fun h => absurd (lt_top h) (by omega))
    (fun h => absurd (lt_top h) (by omega)) ((List.perm_cons_erase hm).trans (List.perm_append_comm (l₁ := [(a, c)]))) (List.Perm.refl _)⟩

theorem cut_run_active (s : Scheduler cut) {G : Graph} (hG : Active cut G) : ∀ n, Active cut (s.run n G)
  | 0 => hG
  | n + 1 => cut_active (s.step _ (cut_run_active s hG n))

theorem cut_run_deg (s : Scheduler cut) {G : Graph} (hG : Active cut G) {n v : Nat} (hv : V (s.run n G) v) :
    ∀ k, V (s.run (n + k) G) v ∧ degAt (s.run (n + k) G) v = degAt (s.run n G) v
  | 0 => ⟨hv, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := cut_run_deg s hG hv k
    obtain ⟨C, m, h⟩ := s.step _ (cut_run_active s hG (n + k))
    have h3 := cut_deg h h1
    refine ⟨?_, h3.trans h2⟩
    apply Classical.byContradiction; intro hn
    have h4 := degAt_pos h1
    have h5 : degAt (s.next (s.run (n + k) G)) v = 0 := degAt_eq_zero hn
    omega

theorem inner_mono (s : Scheduler cut) {G : Graph} (hG : Active cut G) (n : Nat) : ∀ k, inner (s.run (n + k) G) ≤ inner (s.run n G)
  | 0 => Nat.le_refl _
  | k + 1 => by
    obtain ⟨C, m, h⟩ := s.step _ (cut_run_active s hG (n + k))
    have h1 := cut_inner h
    have h2 := inner_mono s hG n k
    show inner (s.next (s.run (n + k) G)) ≤ _
    omega

/-- Under a fair scheduler no inner edge is left after some time. -/
theorem inner_vanishes {s : Scheduler cut} (hf : s.Fair (fun m => (m 0, m 1))) {G : Graph} (hG : Active cut G) :
    ∀ j n, inner (s.run n G) ≤ j → ∃ N, inner (s.run N G) = 0
  | 0, n, h => ⟨n, by omega⟩
  | j + 1, n, h => by
    by_cases h0 : inner (s.run n G) = 0
    · exact ⟨n, h0⟩
    · obtain ⟨e, he, hh⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h0)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
      have hfit : Fits cut (s.run n G) (fun x => if x = 0 then e.1 else e.2) := by
        refine fits_of_mem (e := (0,1)) ?_ he
        intro x y hx hy hxy
        have hv : ∀ z, V [((0:Nat),(1:Nat))] z → z = 0 ∨ z = 1 := by
          rintro z ⟨d, hd, hz⟩; simp at hd; subst hd; simp at hz; omega
        rcases hv x hx with rfl | rfl <;> rcases hv y hy with rfl | rfl <;> simp_all
      obtain ⟨k, hk, C, m, hs, hm⟩ := hf G hG n _ hfit
      obtain ⟨i, rfl⟩ := Nat.le.dest hk
      have m0 : m 0 = e.1 := by simpa using congrArg Prod.fst hm
      have m1 : m 1 = e.2 := by simpa using congrArg Prod.snd hm
      have d0 := (cut_run_deg s hG (V_fst he) i).2
      have d1 := (cut_run_deg s hG (V_snd he) i).2
      have h1 := cut_inner hs
      rw [m0, m1, d0, d1] at h1
      simp only [ne_eq, hh.1.2, hh.2, not_false_iff, and_self, ite_true] at h1
      have h2 := inner_mono s hG n i
      exact inner_vanishes hf hG j (n + i + 1) (by omega)

/-! ### the two runs -/

def K2 : Graph := [(0,1)]
def P3 : Graph := [(0,1), (1,2)]
def P4 : Graph := [(0,1), (1,2), (2,3)]
def C2 : Graph := [(0,1), (1,0)]

/-- a check that `G` is a disjoint union of copies: pairs of a graph and its copy in `G` -/
def unChk : List (Graph × Graph) → Bool
  | [] => true
  | p :: ps => isoB p.1 p.2 && (verts p.2).all (fun v => !(verts (ps.flatMap (·.2))).contains v) && unChk ps

theorem un_of_chk : ∀ {ps : List (Graph × Graph)}, unChk ps = true → Un (ps.map (·.1)) (ps.flatMap (·.2))
  | [], _ => rfl
  | p :: ps, h => by
    simp only [unChk, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨p.2, ps.flatMap (·.2), isoB_iff.1 h.1.1, un_of_chk h.2, fun v hv hv' => ?_, List.Perm.refl _⟩
    have := h.1.2 v (mem_verts.2 hv)
    rw [contains_verts.2 hv'] at this; simp at this

/-- the results of a cut in one of the four graphs -/
theorem cut_parts {K K' : Graph} (hK : K = K2 ∨ K = P3 ∨ K = P4 ∨ K = C2) (h : Step cut K K') :
    Un [K2, K] K' ∨ (K = P4 ∧ Un [P3, P3] K') ∨ (K = C2 ∧ Un [P4] K') := by
  obtain ⟨M, hM, hi⟩ := succs_complete h
  have use : ∀ ps : List (Graph × Graph), unChk ps = true → M.Perm (ps.flatMap (·.2)) → Un (ps.map (·.1)) K' :=
    fun ps h1 h2 => un_iso (un_perm (un_of_chk h1) h2.symm) hi.symm
  rcases hK with rfl | rfl | rfl | rfl
  · rw [show succs cut K2 = [[(0,4),(5,1)]] by decide] at hM
    rw [List.mem_singleton.1 hM] at use
    exact Or.inl (use [(K2, [(0,4)]), (K2, [(5,1)])] (by decide) (by decide))
  · rw [show succs cut P3 = [[(1,2),(0,5),(6,1)], [(0,1),(1,5),(6,2)]] by decide] at hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact Or.inl (use [(K2, [(0,5)]), (P3, [(6,1),(1,2)])] (by decide) (by decide))
    · exact Or.inl (use [(K2, [(6,2)]), (P3, [(0,1),(1,5)])] (by decide) (by decide))
  · rw [show succs cut P4 = [[(1,2),(2,3),(0,6),(7,1)], [(0,1),(2,3),(1,6),(7,2)], [(0,1),(1,2),(2,6),(7,3)]] by decide] at hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl
    · exact Or.inl (use [(K2, [(0,6)]), (P4, [(7,1),(1,2),(2,3)])] (by decide) (by decide))
    · exact Or.inr (Or.inl ⟨rfl, use [(P3, [(0,1),(1,6)]), (P3, [(7,2),(2,3)])] (by decide) (by decide)⟩)
    · exact Or.inl (use [(K2, [(7,3)]), (P4, [(0,1),(1,2),(2,6)])] (by decide) (by decide))
  · rw [show succs cut C2 = [[(1,0),(0,4),(5,1)], [(0,1),(1,4),(5,0)]] by decide] at hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · exact Or.inr (Or.inr ⟨rfl, use [(P4, [(5,1),(1,0),(0,4)])] (by decide) (by decide)⟩)
    · exact Or.inr (Or.inr ⟨rfl, use [(P4, [(5,0),(0,1),(1,4)])] (by decide) (by decide)⟩)

theorem conn_cut : Conn cut.lhs := by
  rintro P hP ⟨w, hw, hPw⟩ v hv
  have h := hP (0,1) (by simp [cut])
  have key : ∀ x, V cut.lhs x → x = 0 ∨ x = 1 := by
    rintro x ⟨e, he, hx⟩; simp [cut] at he; subst he; simp at hx; omega
  rcases key w hw with rfl | rfl <;> rcases key v hv with rfl | rfl <;> simp_all

theorem un_cut {Ks : List Graph} (hKs : ∀ K ∈ Ks, K = K2 ∨ K = P3 ∨ K = P4 ∨ K = C2) {X H : Graph} (hu : Un Ks X) (h : Step cut X H) :
    Un (K2 :: Ks) H ∨ (∃ R, Ks.Perm (P4 :: R) ∧ Un (P3 :: P3 :: R) H) ∨ (∃ R, Ks.Perm (C2 :: R) ∧ Un (P4 :: R) H) := by
  obtain ⟨Ks1, K, Ks2, K', rfl, hs, hu'⟩ := un_step (by simp [cut]) conn_cut hu h
  have hp : (Ks1 ++ K :: Ks2).Perm (K :: (Ks1 ++ Ks2)) := List.perm_middle
  -- replace the part `K'` by its parts
  have expand : ∀ {Ls : List Graph}, Un Ls K' → Un (Ls ++ (Ks1 ++ Ks2)) H := by
    intro Ls hL
    obtain ⟨M, D, a1, a2, a3, a4⟩ := un_list_perm List.perm_middle hu'
    exact un_perm (un_append_intro (un_iso hL a1) a2 a3) a4.symm
  rcases cut_parts (hKs K (by simp)) hs with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact Or.inl (un_list_perm (List.Perm.cons _ hp.symm) (expand h1))
  · exact Or.inr (Or.inl ⟨_, hp, expand h1⟩)
  · exact Or.inr (Or.inr ⟨_, hp, expand h1⟩)

/-- the three kinds of graphs that occur in the two runs -/
def Phase (X : Graph) : Prop := ∃ k, Un (C2 :: List.replicate k K2) X ∨ Un (P4 :: List.replicate k K2) X ∨ Un (P3 :: P3 :: List.replicate k K2) X

theorem phase_step {X H : Graph} (hX : Phase X) (h : Step cut X H) : Phase H := by
  obtain ⟨k, hX⟩ := hX
  have hrep : ∀ {K : Graph} {Ks : List Graph}, K ∈ Ks ++ List.replicate k K2 → K ∈ Ks ∨ K = K2 := by
    intro K Ks hK
    rcases List.mem_append.1 hK with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.eq_of_mem_replicate h1)
  have ne1 : P4 ≠ C2 := by decide
  have ne2 : P4 ≠ K2 := by decide
  have ne3 : P4 ≠ P3 := by decide
  have ne4 : C2 ≠ K2 := by decide
  have ne5 : C2 ≠ P3 := by decide
  rcases hX with hX | hX | hX
  · rcases un_cut (fun K hK => by rcases hrep (Ks := [C2]) hK with h1 | h1 <;> simp_all) hX h with h1 | ⟨R, h1, _⟩ | ⟨R, h1, h2⟩
    · exact ⟨k + 1, Or.inl (un_list_perm (List.Perm.swap _ _ _) h1)⟩
    · rcases hrep (Ks := [C2]) (h1.mem_iff.2 List.mem_cons_self) with h3 | h3
      · exact absurd (List.mem_singleton.1 h3) ne1
      · exact absurd h3 ne2
    · exact ⟨k, Or.inr (Or.inl (un_list_perm (List.Perm.cons _ ((List.perm_cons _).1 h1).symm) h2))⟩
  · rcases un_cut (fun K hK => by rcases hrep (Ks := [P4]) hK with h1 | h1 <;> simp_all) hX h with h1 | ⟨R, h1, h2⟩ | ⟨R, h1, _⟩
    · exact ⟨k + 1, Or.inr (Or.inl (un_list_perm (List.Perm.swap _ _ _) h1))⟩
    · exact ⟨k, Or.inr (Or.inr (un_list_perm (List.Perm.cons _ (List.Perm.cons _ ((List.perm_cons _).1 h1).symm)) h2))⟩
    · rcases hrep (Ks := [P4]) (h1.mem_iff.2 List.mem_cons_self) with h3 | h3
      · exact absurd (List.mem_singleton.1 h3).symm ne1
      · exact absurd h3 ne4
  · rcases un_cut (fun K hK => by rcases hrep (Ks := [P3, P3]) hK with h1 | h1 <;> simp_all) hX h with h1 | ⟨R, h1, _⟩ | ⟨R, h1, _⟩
    · exact ⟨k + 1, Or.inr (Or.inr (un_list_perm ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))) h1))⟩
    · rcases hrep (Ks := [P3, P3]) (h1.mem_iff.2 List.mem_cons_self) with h3 | h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h3; exact absurd h3 ne3
      · exact absurd h3 ne2
    · rcases hrep (Ks := [P3, P3]) (h1.mem_iff.2 List.mem_cons_self) with h3 | h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h3; exact absurd h3 ne5
      · exact absurd h3 ne4

theorem un_length : ∀ {Ks : List Graph} {G : Graph}, Un Ks G → G.length = (Ks.map List.length).sum
  | [], G, h => by rw [show G = [] from h]; rfl
  | K :: Ks, G, ⟨K', D, h1, h2, _, h4⟩ => by
    rw [h4.length_eq, List.length_append, ← h1.length, un_length h2, List.map_cons, List.sum_cons]

/-- When no inner edge is left, two paths with two edges and some separate edges remain. -/
theorem phase_end {X : Graph} (hX : Phase X) (h0 : inner X = 0) : ∃ k, X.length = k + 4 ∧ Un (P3 :: P3 :: List.replicate k K2) X := by
  obtain ⟨k, hX | hX | hX⟩ := hX
  · have := inner_un hX
    rw [List.map_cons, List.sum_cons, show inner C2 = 2 by decide] at this; omega
  · have := inner_un hX
    rw [List.map_cons, List.sum_cons, show inner P4 = 1 by decide] at this; omega
  · refine ⟨k, ?_, hX⟩
    have h1 := un_length hX
    simp only [List.map_cons, List.sum_cons, List.map_replicate, sum_replicate, show P3.length = 2 from rfl,
      show K2.length = 1 from rfl] at h1
    omega

theorem run_reversible {r : Rule} {s : Scheduler r} (hs : s.Reversible) {G G' : Graph} (h : ∀ n, Active r (s.run n G))
    (h' : ∀ n, Active r (s.run n G')) : ∀ n, Iso (s.run n G) (s.run n G') → Iso G G'
  | 0, hi => hi
  | n + 1, hi => run_reversible hs h h' n (hs _ _ (h n) (h' n) hi)

/-- **The cut has no fair reversible scheduler.**  The site of a match is the edge that is cut. -/
theorem cut_unfair : ¬ ∃ s : Scheduler cut, s.Reversible ∧ s.Fair (fun m => (m 0, m 1)) := by
  rintro ⟨s, hs, hf⟩
  let Q : Graph := [(0,1), (1,0), (2,3)]
  have uP : Un (P4 :: List.replicate 0 K2) P4 := by
    have := un_of_chk (ps := [(P4, P4)]) (by decide); exact this
  have uQ : Un (C2 :: List.replicate 1 K2) Q := by
    have := un_of_chk (ps := [(C2, [(0,1),(1,0)]), (K2, [(2,3)])]) (by decide); exact this
  have aP : Active cut P4 := ⟨_, succs_sound (r := cut) (K := [(1,2),(2,3),(0,6),(7,1)]) (by decide)⟩
  have aQ : Active cut Q := ⟨_, succs_sound (r := cut) (G := Q) (K := (succs cut Q).head (by decide)) (List.head_mem _)⟩
  have phase : ∀ {G}, Active cut G → Phase G → ∀ n, Phase (s.run n G) := by
    intro G hG h0 n
    induction n with
    | zero => exact h0
    | succ n ih => exact phase_step ih (s.step _ (cut_run_active s hG n))
  have len : ∀ {G : Graph}, Active cut G → ∀ n, (s.run n G).length = G.length + n := by
    intro G hG n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨C, a, b, c, d, _, _, _, _, h1, h2⟩ := cut_elim (s.step _ (cut_run_active s hG n))
      have l1 := h1.length_eq; have l2 := h2.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at l1 l2
      show (s.next (s.run n G)).length = _; omega
  obtain ⟨N, hN⟩ := inner_vanishes hf aP _ 0 (Nat.le_refl _)
  obtain ⟨M, hM⟩ := inner_vanishes hf aQ _ 0 (Nat.le_refl _)
  -- after `N + M` steps both runs have reached the same graph
  have e1 : inner (s.run (N + M) P4) = 0 := by have := inner_mono s aP N M; omega
  have e2 : inner (s.run (N + M) Q) = 0 := by have := inner_mono s aQ M N; rw [Nat.add_comm N M]; omega
  obtain ⟨k, hk, u1⟩ := phase_end (phase aP ⟨0, Or.inr (Or.inl uP)⟩ (N + M)) e1
  obtain ⟨l, hl, u2⟩ := phase_end (phase aQ ⟨1, Or.inl uQ⟩ (N + M)) e2
  rw [len aP, show P4.length = 3 from rfl] at hk
  rw [len aQ, show Q.length = 3 from rfl] at hl
  obtain rfl : k = l := by omega
  have := run_reversible hs (cut_run_active s aP) (cut_run_active s aQ) _ (un_unique u1 u2)
  exact absurd (isoB_iff.2 this) (by decide)

end Sched
