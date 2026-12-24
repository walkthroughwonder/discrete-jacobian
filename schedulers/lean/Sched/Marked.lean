/-
  Sched/Marked.lean -- forgetting a vertex and creating a symmetry both lose information.

  The left-hand side is assumed to contain no loops, or only loops.  Then it can be placed on marked
  vertices in such a way that the marks take no part in any match: loops mark the vertices if there are
  no loops in `L`, a directed path marks them if `L` consists of loops.
-/
import Sched.Losing
namespace Sched

/-! ### comparing numbers of graphs -/

theorem reversible_le {r : Rule} (s : Scheduler r) (hs : s.Reversible) {A N : List Graph}
    (hA : A.Pairwise (fun G H => ¬ Iso G H)) (act : ∀ G ∈ A, Active r G)
    (succ : ∀ G ∈ A, ∀ H, Step r G H → ∃ K ∈ N, Iso H K) : A.length ≤ N.length := by
  apply pigeonhole (fun G K => Iso (s.next G) K) Iso N A hA
  · intro G hG; exact succ G hG _ (s.step G (act G hG))
  · intro G hG G' hG' K h1 h2; exact hs G G' (act G hG) (act G' hG') (h1.trans h2.symm)

theorem fiber_bound {α β : Type} (Q : α → β → Prop) (k : Nat) : ∀ (A : List β) (X : List α),
    (∀ x ∈ X, ∃ a ∈ A, Q x a) → (∀ a ∈ A, ∀ Y : List α, Y.Sublist X → (∀ y ∈ Y, Q y a) → Y.length ≤ k) → X.length ≤ k * A.length
  | [], X, h, _ => by
    cases X with
    | nil => simp
    | cons x X => obtain ⟨a, ha, _⟩ := h x List.mem_cons_self; cases ha
  | a :: A, X, h, hk => by
    classical
    have h1 := hk a List.mem_cons_self (X.filter (fun x => decide (Q x a))) List.filter_sublist
      (fun y hy => of_decide_eq_true (List.mem_filter.1 hy).2)
    have h2 := fiber_bound Q k A (X.filter (fun x => decide (¬ Q x a)))
      (by
        intro x hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
        obtain ⟨b, hb, hq⟩ := h x hx1
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd hq (of_decide_eq_true hx2)
        · exact ⟨b, hb, hq⟩)
      (fun b hb Y hY hq => hk b (List.mem_cons_of_mem _ hb) Y (hY.trans List.filter_sublist) hq)
    have h3 : X.length = (X.filter (fun x => decide (Q x a))).length + (X.filter (fun x => decide (¬ Q x a))).length := by
      have := countP_split (fun _ => True) (fun x => Q x a) X
      simp only [true_and, decide_true, List.countP_true] at this
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]; exact this
    rw [List.length_cons, Nat.mul_succ]; omega

/-! ### injective assignments -/

/-- two assignments agree on the variables in the list -/
def Agree (vs : List Nat) (f g : Nat → Nat) : Prop := ∀ x ∈ vs, f x = g x

/-- all functions from the variables to the numbers below `p` -/
def maps : List Nat → Nat → List (Nat → Nat)
  | [], _ => [fun _ => 0]
  | x :: vs, p => (List.range p).flatMap (fun k => (maps vs p).map (fun f z => if z = x then k else f z))

theorem maps_length : ∀ (vs : List Nat) (p : Nat), (maps vs p).length = p ^ vs.length
  | [], p => by simp [maps]
  | x :: vs, p => by
    rw [maps, flatMap_length_eq (B := p ^ vs.length), List.length_range, List.length_cons, Nat.pow_succ, Nat.mul_comm]
    intro k _; rw [List.length_map]; exact maps_length vs p

theorem maps_cover : ∀ {vs : List Nat} {p : Nat} (g : Nat → Nat), (∀ x ∈ vs, g x < p) → ∃ f ∈ maps vs p, Agree vs f g
  | [], _, _, _ => ⟨fun _ => 0, by simp [maps], by intro x hx; cases hx⟩
  | y :: vs, p, g, h => by
    obtain ⟨f, hf, h1⟩ := maps_cover (vs := vs) g (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨fun z => if z = y then g y else f z, ?_, ?_⟩
    · simp only [maps, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨g y, h y List.mem_cons_self, f, hf, rfl⟩
    · intro x hx
      show (if x = y then g y else f x) = g x
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, hxy]
      · rw [ite_eq_right hxy]
        rcases List.mem_cons.1 hx with h2 | h2
        · exact absurd h2 hxy
        · exact h1 x h2

open Classical in
/-- the injective ones -/
noncomputable def injs : List Nat → Nat → List (Nat → Nat)
  | [], _ => [fun _ => 0]
  | x :: vs, p => (injs vs p).flatMap (fun f =>
      ((List.range p).filter (fun k => decide (¬ ∃ y ∈ vs, f y = k))).map (fun k z => if z = x then k else f z))

theorem injs_spec : ∀ {vs : List Nat} {p : Nat}, vs.Nodup → ∀ {f}, f ∈ injs vs p →
    (∀ x ∈ vs, f x < p) ∧ (∀ x ∈ vs, ∀ y ∈ vs, f x = f y → x = y)
  | [], _, _, _, _ => ⟨fun x hx => absurd hx (by simp), fun x hx => absurd hx (by simp)⟩
  | y :: vs, p, hn, f, hf => by
    classical
    obtain ⟨hy, hn'⟩ := List.nodup_cons.1 hn
    simp only [injs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hf
    obtain ⟨g, hg, k, ⟨hk, hnk⟩, rfl⟩ := hf
    obtain ⟨h1, h2⟩ := injs_spec hn' hg
    have ne : ∀ x ∈ vs, ¬ x = y := fun x hx h => hy (h ▸ hx)
    refine ⟨fun x hx => ?_, fun x hx z hz hxz => ?_⟩
    · show (if x = y then k else g x) < p
      rcases List.mem_cons.1 hx with h | h
      · rw [ite_eq_left h]; exact hk
      · rw [ite_eq_right (ne x h)]; exact h1 x h
    · have hxz : (if x = y then k else g x) = (if z = y then k else g z) := hxz
      rcases List.mem_cons.1 hx with h | h <;> rcases List.mem_cons.1 hz with h' | h'
      · rw [h, h']
      · rw [ite_eq_left h, ite_eq_right (ne z h')] at hxz; exact absurd ⟨z, h', hxz.symm⟩ hnk
      · rw [ite_eq_right (ne x h), ite_eq_left h'] at hxz; exact absurd ⟨x, h, hxz⟩ hnk
      · rw [ite_eq_right (ne x h), ite_eq_right (ne z h')] at hxz; exact h2 x h z h' hxz

theorem injs_cover : ∀ {vs : List Nat} {p : Nat} (g : Nat → Nat), vs.Nodup → (∀ x ∈ vs, g x < p) →
    (∀ x ∈ vs, ∀ y ∈ vs, g x = g y → x = y) → ∃ f ∈ injs vs p, Agree vs f g
  | [], _, _, _, _, _ => ⟨fun _ => 0, by simp [injs], by intro x hx; cases hx⟩
  | y :: vs, p, g, hn, h, hi => by
    classical
    obtain ⟨hy, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨f, hf, h1⟩ := injs_cover (vs := vs) g hn' (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx z hz => hi x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz))
    refine ⟨fun z => if z = y then g y else f z, ?_, ?_⟩
    · simp only [injs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨f, hf, g y, ⟨h y List.mem_cons_self, ?_⟩, rfl⟩
      rintro ⟨x, hx, hxy⟩
      rw [h1 x hx] at hxy
      exact hy (hi x (List.mem_cons_of_mem _ hx) y List.mem_cons_self hxy ▸ hx)
    · intro x hx
      show (if x = y then g y else f x) = g x
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, hxy]
      · rw [ite_eq_right hxy]
        rcases List.mem_cons.1 hx with h2 | h2
        · exact absurd h2 hxy
        · exact h1 x h2

theorem injs_distinct : ∀ {vs : List Nat} (p : Nat), vs.Nodup → (injs vs p).Pairwise (fun f g => ¬ Agree vs f g)
  | [], _, _ => by simp [injs]
  | y :: vs, p, hn => by
    classical
    obtain ⟨hy, hn'⟩ := List.nodup_cons.1 hn
    have ne : ∀ x ∈ vs, ¬ x = y := fun x hx h => hy (h ▸ hx)
    have key : ∀ l : List (Nat → Nat), l.Pairwise (fun f g => ¬ Agree vs f g) →
        (l.flatMap (fun f => ((List.range p).filter (fun k => decide (¬ ∃ y ∈ vs, f y = k))).map
          (fun k z => if z = y then k else f z))).Pairwise (fun f g => ¬ Agree (y :: vs) f g) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons f l ih =>
        intro hl
        obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
        rw [List.flatMap_cons]
        refine List.pairwise_append.2 ⟨?_, ih h2, ?_⟩
        · refine ((List.nodup_range (n := p)).filter _).map _ ?_
          intro k k' hkk ha
          have := ha y List.mem_cons_self
          simp only [ite_true] at this
          exact hkk this
        · intro a ha b hb hab
          simp only [List.mem_map, List.mem_flatMap] at ha hb
          obtain ⟨k, _, rfl⟩ := ha
          obtain ⟨g, hg, k', _, rfl⟩ := hb
          apply h1 g hg
          intro x hx
          have := hab x (List.mem_cons_of_mem _ hx)
          simp only [ne x hx, ite_false] at this
          exact this
    rw [injs]; exact key _ (injs_distinct p hn')

theorem injs_length : ∀ (vs : List Nat) (p : Nat), vs.length ≤ p → (p - vs.length) ^ vs.length ≤ (injs vs p).length
  | [], p, _ => by simp [injs]
  | y :: vs, p, h => by
    classical
    rw [List.length_cons] at h
    have ih := injs_length vs p (by omega)
    have h1 : ∀ f : Nat → Nat, p - vs.length ≤ ((List.range p).filter (fun k => decide (¬ ∃ y ∈ vs, f y = k))).length := by
      intro f
      have a1 : ((List.range p).filter (fun k => decide (∃ y ∈ vs, f y = k))).length ≤ vs.length := by
        apply pigeonhole (fun k y => f y = k) (fun (k l : Nat) => k = l)
        · exact (List.nodup_range (n := p)).filter _
        · intro k hk
          exact of_decide_eq_true (List.mem_filter.1 hk).2
        · intro _ _ _ _ y ha hb; exact ha.symm.trans hb
      have a2 := countP_split (fun _ => True) (fun k => ∃ y ∈ vs, f y = k) (List.range p)
      simp only [true_and, decide_true, List.countP_true, List.length_range] at a2
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at a2
      omega
    have h2 : ∀ l : List (Nat → Nat), l.length * (p - vs.length) ≤ (l.flatMap (fun f =>
        ((List.range p).filter (fun k => decide (¬ ∃ y ∈ vs, f y = k))).map (fun k z => if z = y then k else f z))).length := by
      intro l
      induction l with
      | nil => simp
      | cons f l ihl =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
        have := h1 f; omega
    rw [injs, List.length_cons, Nat.pow_succ]
    refine Nat.le_trans ?_ (h2 _)
    refine Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) ih) (by omega)

/-! ### marks -/

/-- `M` marks the numbers below `p`: they are its vertices, and only the identity preserves it. -/
def Marks (M : Graph) (p : Nat) : Prop := (∀ v, V M v → v < p) ∧
  ∀ φ : Nat → Nat, InjOn φ (V M) → (M.map (ren φ)).Perm M → ∀ v, v < p → φ v = v

/-- The edges of `M` are of the other kind than those of `L`. -/
def Apart (M L : Graph) : Prop := ∃ b : Bool, (∀ e ∈ M, (e.1 == e.2) = !b) ∧ (∀ e ∈ L, (e.1 == e.2) = b)

def loopMarks (p : Nat) : Graph := gr ((List.range p).map (fun i => (i, i))) (fun e => e.1 + 1)

theorem loopMarks_count {p v : Nat} (h : v < p) : (loopMarks p).count (v, v) = v + 1 :=
  count_gr (P := (List.range p).map (fun i => (i, i))) (List.nodup_range.map _ (fun _ _ hab h => hab (congrArg Prod.fst h)))
    (List.mem_map.2 ⟨v, List.mem_range.2 h, rfl⟩)

theorem loopMarks_marks (p : Nat) : Marks (loopMarks p) p := by
  have hlt : ∀ v, V (loopMarks p) v → v < p := by
    rintro v ⟨e, he, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (mem_gr he)
    have := List.mem_range.1 hi
    rcases hv with rfl | rfl <;> exact this
  have hV : ∀ v, v < p → V (loopMarks p) v := by
    intro v hv
    have := loopMarks_count hv
    exact V_fst (List.count_pos_iff.1 (by omega : 0 < (loopMarks p).count (v,v)))
  refine ⟨hlt, fun φ hφ hp v hv => ?_⟩
  have h1 : (loopMarks p).count (φ v, φ v) = (loopMarks p).count (v, v) := by
    rw [← hp.count_eq]
    exact count_map_ren hφ (v, v) ⟨hV v hv, hV v hv⟩ _ (fun _ h => h)
  have h2 : φ v < p := hlt _ ((V_perm hp).1 (V_map.2 ⟨v, hV v hv, rfl⟩))
  rw [loopMarks_count h2, loopMarks_count hv] at h1; omega

def path (p : Nat) : Graph := (List.range (p - 1)).map (fun i => (i, i + 1))

theorem path_marks {p : Nat} (hp2 : 2 ≤ p) : Marks (path p) p := by
  have mem : ∀ e, e ∈ path p ↔ e.2 = e.1 + 1 ∧ e.1 + 1 < p := by
    intro e
    simp only [path, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, by show i + 1 < p; omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨e.1, by omega, Prod.ext rfl h1.symm⟩
  refine ⟨?_, fun φ hφ hp => ?_⟩
  · rintro v ⟨e, he, hv⟩
    obtain ⟨h1, h2⟩ := (mem e).1 he
    rcases hv with rfl | rfl <;> omega
  · have step : ∀ i, i + 1 < p → φ (i + 1) = φ i + 1 ∧ φ i + 1 < p := by
      intro i hi
      have h1 : (φ i, φ (i+1)) ∈ path p := hp.mem_iff.1 (List.mem_map.2 ⟨(i, i+1), (mem _).2 ⟨rfl, hi⟩, rfl⟩)
      exact (mem _).1 h1
    have all : ∀ i, i < p → φ i = φ 0 + i := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; rw [(step i hi).1, ih (by omega)]; omega
    have h0 : φ 0 = 0 := by
      have h1 := all (p - 2) (by omega)
      have h2 := (step (p - 2) (by omega)).2
      omega
    intro v hv; rw [all v hv, h0]; omega

/-- The two kinds of left-hand sides can be marked. -/
theorem exists_marks {L : Graph} (h : (∀ e ∈ L, e.1 ≠ e.2) ∨ (∀ e ∈ L, e.1 = e.2)) {p : Nat} (hp : 2 ≤ p) :
    ∃ M, Marks M p ∧ Apart M L := by
  rcases h with h | h
  · refine ⟨loopMarks p, loopMarks_marks p, false, ?_, fun e he => by simpa using h e he⟩
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 (mem_gr he)
    simp
  · refine ⟨path p, path_marks hp, true, ?_, fun e he => by simpa using h e he⟩
    intro e he
    simp only [path, List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    simp

theorem kind_map {b : Bool} {f : Nat → Nat} {G : Graph} (hf : InjOn f (V G)) (h : ∀ e ∈ G, (e.1 == e.2) = b) :
    ∀ e ∈ G.map (ren f), (e.1 == e.2) = b := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have h1 := h d hd
  by_cases h2 : d.1 = d.2
  · rw [← h1]; simp [ren, h2]
  · have h3 : ¬ f d.1 = f d.2 := fun h4 => h2 (hf _ _ (V_fst hd) (V_snd hd) h4)
    rw [← h1]
    show (f d.1 == f d.2) = (d.1 == d.2)
    rw [beq_eq_false_iff_ne.2 h3, beq_eq_false_iff_ne.2 h2]

/-- Edges of different kinds can be compared separately. -/
theorem perm_apart {b : Bool} {M M' K K' : Graph} (h1 : ∀ e ∈ M, (e.1 == e.2) = !b) (h1' : ∀ e ∈ M', (e.1 == e.2) = !b)
    (h2 : ∀ e ∈ K, (e.1 == e.2) = b) (h2' : ∀ e ∈ K', (e.1 == e.2) = b) (hp : (M ++ K).Perm (M' ++ K')) : M.Perm M' ∧ K.Perm K' := by
  have f1 : ∀ {c : Bool} {X : Graph}, (∀ e ∈ X, (e.1 == e.2) = c) → X.filter (fun e => (e.1 == e.2) == c) = X := by
    intro c X hX; apply List.filter_eq_self.2; intro e he; rw [hX e he]; simp
  have f2 : ∀ {c : Bool} {X : Graph}, (∀ e ∈ X, (e.1 == e.2) = !c) → X.filter (fun e => (e.1 == e.2) == c) = [] := by
    intro c X hX; apply List.filter_eq_nil_iff.2; intro e he; rw [hX e he]; cases c <;> simp
  constructor
  · have := hp.filter (fun e => (e.1 == e.2) == !b)
    rw [List.filter_append, List.filter_append, f1 h1, f1 h1', f2 (by intro e he; rw [h2 e he]; simp), f2 (by intro e he; rw [h2' e he]; simp),
      List.append_nil, List.append_nil] at this
    exact this
  · have := hp.filter (fun e => (e.1 == e.2) == b)
    rw [List.filter_append, List.filter_append, f1 h2, f1 h2', f2 h1, f2 h1', List.nil_append, List.nil_append] at this
    exact this

/-! ### copies of the left-hand side on marked vertices -/

/-- In a marked copy every match is a match onto the copy of `L`; the marks stay as they are. -/
theorem place_match {r : Rule} {M H C : Graph} {σ m : Nat → Nat} (ha : Apart M r.lhs) (hσ : InjOn σ (V r.lhs))
    (h : StepAt r (M ++ r.lhs.map (ren σ)) H C m) : (r.lhs.map (ren m)).Perm (r.lhs.map (ren σ)) ∧ C.Perm M := by
  obtain ⟨b, h1, h2⟩ := ha
  have k1 := kind_map hσ h2
  have k2 := kind_map (fun x y hx hy => h.inj x y (Or.inl hx) (Or.inl hy)) h2
  have hC : ∀ e ∈ C, (e.1 == e.2) = !b := by
    have h3 := h.src.filter (fun e => (e.1 == e.2) == b)
    have e1 : M.filter (fun e => (e.1 == e.2) == b) = [] := by
      apply List.filter_eq_nil_iff.2; intro e he; rw [h1 e he]; cases b <;> simp
    have e2 : (r.lhs.map (ren σ)).filter (fun e => (e.1 == e.2) == b) = r.lhs.map (ren σ) := by
      apply List.filter_eq_self.2; intro e he; rw [k1 e he]; simp
    have e3 : (r.lhs.map (ren m)).filter (fun e => (e.1 == e.2) == b) = r.lhs.map (ren m) := by
      apply List.filter_eq_self.2; intro e he; rw [k2 e he]; simp
    rw [List.filter_append, List.filter_append, e1, e2, e3, List.nil_append] at h3
    have h4 := h3.length_eq
    simp only [List.length_append, List.length_map] at h4
    have h5 : C.filter (fun e => (e.1 == e.2) == b) = [] := List.eq_nil_of_length_eq_zero (by omega)
    intro e he
    have h6 := List.filter_eq_nil_iff.1 h5 e he
    revert h6
    generalize (e.1 == e.2) = k
    intro h6
    cases b <;> cases k <;> simp at h6 ⊢
  obtain ⟨h7, h8⟩ := perm_apart hC h1 k2 k1 h.src.symm
  exact ⟨h8, h7⟩

/-- Marked copies are isomorphic only if the copies of `L` coincide. -/
theorem place_iso {M L : Graph} {p : Nat} (hM : Marks M p) (ha : Apart M L) {σ τ : Nat → Nat} (hσ : InjOn σ (V L)) (hτ : InjOn τ (V L))
    (hσp : ∀ x, V L x → σ x < p) (hi : Iso (M ++ L.map (ren σ)) (M ++ L.map (ren τ))) : (L.map (ren σ)).Perm (L.map (ren τ)) := by
  obtain ⟨b, h1, h2⟩ := ha
  obtain ⟨φ, hφ, hp⟩ := hi
  have iM : InjOn φ (V M) := fun x y hx hy => hφ x y (V_append.2 (Or.inl hx)) (V_append.2 (Or.inl hy))
  have iL : InjOn φ (V (L.map (ren σ))) := fun x y hx hy => hφ x y (V_append.2 (Or.inr hx)) (V_append.2 (Or.inr hy))
  rw [List.map_append] at hp
  obtain ⟨h3, h4⟩ := perm_apart (kind_map iM h1) h1 (kind_map iL (kind_map hσ h2)) (kind_map hτ h2) hp
  have hid := hM.2 φ iM h3
  rw [map_ren_id (fun v hv => by obtain ⟨x, hx, rfl⟩ := V_map.1 hv; exact hid _ (hσp x hx))] at h4
  exact h4

theorem marked_active {r : Rule} {M : Graph} {σ : Nat → Nat} (hσ : InjOn σ (V r.lhs)) : Active r (M ++ r.lhs.map (ren σ)) := by
  obtain ⟨m, _, hs⟩ := step_of_match hσ (List.Perm.refl _)
  exact ⟨_, _, _, hs⟩

theorem maps_below {vs : List Nat} {p : Nat} {f : Nat → Nat} (hn : vs.Nodup) (h : f ∈ injs vs p) :
    (∀ x ∈ vs, f x < p) ∧ ∀ x ∈ vs, ∀ y ∈ vs, f x = f y → x = y := injs_spec hn h

/-! ### forgetting a vertex -/

theorem forget_arith (v : Nat) (hv : 1 ≤ v) (q : Nat) (hq : v ^ v * 2 ^ v + v < q) : v ^ v * (v + q) ^ (v - 1) < q ^ v := by
  have h1 : v + q ≤ 2 * q := by omega
  have h2 : (v + q) ^ (v - 1) ≤ 2 ^ (v - 1) * q ^ (v - 1) := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 _
  have h3 : 2 ^ (v - 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < q ^ (v - 1) := Nat.pow_pos (by omega)
  have h4 : q ^ v = q * q ^ (v - 1) := by
    have : q ^ v = q ^ ((v - 1) + 1) := by rw [Nat.sub_add_cancel hv]
    rw [this, Nat.pow_succ, Nat.mul_comm]
  calc v ^ v * (v + q) ^ (v - 1) ≤ v ^ v * (2 ^ v * q ^ (v - 1)) := Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.mul_le_mul_right _ h3))
    _ = (v ^ v * 2 ^ v) * q ^ (v - 1) := by rw [Nat.mul_assoc]
    _ < q * q ^ (v - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ = q ^ v := h4.symm

/-- **Forgetting.** If the left-hand side has no loops, or only loops, and the rule forgets a vertex, then it
    has no reversible scheduler. -/
theorem forgetting_rule {r : Rule} (pure : (∀ e ∈ r.lhs, e.1 ≠ e.2) ∨ (∀ e ∈ r.lhs, e.1 = e.2)) {x₀ : Nat}
    (hx : V r.lhs x₀) (hf : ¬ V r.rhs x₀) : ¬ ∃ s : Scheduler r, s.Reversible := by
  classical
  rintro ⟨s, hs⟩
  let vs := verts r.lhs
  let v := vs.length
  have hvs : vs.Nodup := verts_nodup _
  have hmem : ∀ x, x ∈ vs ↔ V r.lhs x := fun x => mem_verts
  have hv : 1 ≤ v := List.length_pos_of_mem ((hmem x₀).2 hx)
  let q := v ^ v * 2 ^ v + v + 1
  let p := v + q
  obtain ⟨M, hM, ha⟩ := exists_marks pure (p := p) (by show 2 ≤ v + (v ^ v * 2 ^ v + v + 1); omega)
  let X := injs vs p
  let G : (Nat → Nat) → Graph := fun σ => M ++ r.lhs.map (ren σ)
  have xI : ∀ σ ∈ X, InjOn σ (V r.lhs) := fun σ hσ a b h1 h2 => (injs_spec hvs hσ).2 a ((hmem a).2 h1) b ((hmem b).2 h2)
  have xP : ∀ σ ∈ X, ∀ x, V r.lhs x → σ x < p := fun σ hσ x h => (injs_spec hvs hσ).1 x ((hmem x).2 h)
  obtain ⟨A, aP, aM, aC⟩ := exists_reps (X.map G)
  -- the results are determined by the values of the match on the remaining variables
  let K := vs.filter (fun x => decide (V r.rhs x))
  have hK : K.length ≤ v - 1 := by
    have h1 := countP_split (fun _ => True) (fun x => V r.rhs x) vs
    simp only [true_and, decide_true, List.countP_true] at h1
    have h2 : 0 < vs.countP (fun x => decide (¬ V r.rhs x)) :=
      List.countP_pos_iff.2 ⟨x₀, (hmem x₀).2 hx, by simp [hf]⟩
    show (vs.filter _).length ≤ vs.length - 1
    rw [← List.countP_eq_length_filter]; omega
  let Res : (Nat → Nat) → Graph → Prop := fun g H => ∃ σ ∈ X, ∃ C m, StepAt r (G σ) H C m ∧ Agree K m g
  let N : List Graph := (maps K p).map (fun g => if h : ∃ H, Res g H then Classical.choose h else [])
  have few : A.length ≤ p ^ (v - 1) := by
    have h1 : A.length ≤ N.length := by
      apply reversible_le s hs aP
      · intro K' hK'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 (aM K' hK')
        exact marked_active (xI σ hσ)
      · rintro K' hK' H ⟨C, m, hst⟩
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 (aM K' hK')
        obtain ⟨h2, h3⟩ := place_match ha (xI σ hσ) hst
        have hmp : ∀ x ∈ K, m x < p := by
          intro x hxK
          have hxL := (hmem x).1 (List.mem_filter.1 hxK).1
          obtain ⟨y, hy, hxy⟩ := V_map.1 ((V_perm h2).1 (V_map.2 ⟨x, hxL, rfl⟩))
          rw [← hxy]; exact xP σ hσ y hy
        obtain ⟨g, hg, hag⟩ := maps_cover (vs := K) m hmp
        have hres : ∃ H, Res g H := ⟨H, σ, hσ, C, m, hst, fun x hx => (hag x hx).symm⟩
        refine ⟨Classical.choose hres, List.mem_map.2 ⟨g, hg, dite_eq_left hres⟩, ?_⟩
        obtain ⟨σ', hσ', C', m', hst', hag'⟩ := Classical.choose_spec hres
        obtain ⟨_, h3'⟩ := place_match ha (xI σ' hσ') hst'
        refine (Iso.of_perm (hst.tgt.trans (h3.append_right _))).trans (Iso.trans ?_ (Iso.of_perm (hst'.tgt.trans (h3'.append_right _)).symm))
        refine same_match hst.inj hst'.inj ?_ (fun x hx hV => hst.new x hx (V_append.2 (Or.inl hV))) (fun x hx hV => hst'.new x hx (V_append.2 (Or.inl hV)))
        intro x hxR hxL
        have hxK : x ∈ K := List.mem_filter.2 ⟨(hmem x).2 hxL, decide_eq_true hxR⟩
        rw [hag' x hxK, hag x hxK]
    have h2 : N.length = p ^ K.length := by rw [List.length_map, maps_length]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by show 0 < v + q; omega) hK)
  -- a marked copy arises from few assignments
  have fib : X.length ≤ v ^ v * A.length := by
    apply fiber_bound (fun σ K' => Iso (G σ) K') (v ^ v) A X
    · intro σ hσ; exact aC (G σ) (List.mem_map.2 ⟨σ, hσ, rfl⟩)
    · intro a _ Y hY hYa
      cases Y with
      | nil => simp
      | cons y₀ Y' =>
        have hy₀ : y₀ ∈ X := hY.subset List.mem_cons_self
        rw [← maps_length vs v]
        apply pigeonhole (fun y g => ∀ x ∈ vs, y x = y₀ (vs.getD (g x) 0)) (fun f g => Agree vs f g)
        · exact (injs_distinct p hvs).sublist hY
        · intro y hy
          have hyX := hY.subset hy
          have h1 := place_iso hM ha (xI y hyX) (xI y₀ hy₀) (xP y hyX) ((hYa y hy).trans (hYa y₀ List.mem_cons_self).symm)
          have h2 : ∀ x ∈ vs, ∃ i, i < v ∧ y x = y₀ (vs.getD i 0) := by
            intro x hx
            obtain ⟨z, hz, hzx⟩ := V_map.1 ((V_perm h1).1 (V_map.2 ⟨x, (hmem x).1 hx, rfl⟩))
            have hz' := (hmem z).2 hz
            have hlt := List.idxOf_lt_length_of_mem hz'
            refine ⟨vs.idxOf z, hlt, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]; exact hzx.symm
          let g : Nat → Nat := fun x => if h : x ∈ vs then Classical.choose (h2 x h) else 0
          have hg : ∀ x (h : x ∈ vs), g x < v ∧ y x = y₀ (vs.getD (g x) 0) := by
            intro x h
            have := Classical.choose_spec (h2 x h)
            simp only [g, h, dite_eq_left]; exact this
          obtain ⟨g', hg', hag⟩ := maps_cover (vs := vs) g (fun x hx => (hg x hx).1)
          exact ⟨g', hg', fun x hx => by rw [hag x hx]; exact (hg x hx).2⟩
        · intro y _ y' _ g h1 h2 x hx; rw [h1 x hx, h2 x hx]
  have many : q ^ v ≤ X.length := by
    have := injs_length vs p (by show v ≤ v + q; omega)
    have hpv : p - vs.length = q := by show v + q - v = q; omega
    rw [hpv] at this; exact this
  have h1 := forget_arith v hv q (by show _ < v ^ v * 2 ^ v + v + 1; omega)
  have h2 : v ^ v * A.length ≤ v ^ v * p ^ (v - 1) := Nat.mul_le_mul_left _ few
  have h3 : v ^ v * p ^ (v - 1) = v ^ v * (v + q) ^ (v - 1) := rfl
  omega

/-! ### creating a symmetry -/

/-- `π` permutes the vertices of `L` and preserves `L`. -/
def IsAut (L : Graph) (π : Nat → Nat) : Prop := InjOn π (V L) ∧ (L.map (ren π)).Perm L

/-- `γ` is induced on the old variables by an automorphism of the right-hand side that keeps the set of old
    variables (and hence that of created ones). -/
def Induced (r : Rule) (γ : Nat → Nat) : Prop := ∃ α, IsAut r.rhs α ∧ (∀ x, V r.rhs x → (V r.lhs (α x) ↔ V r.lhs x)) ∧
  ∀ x, V r.lhs x → α x = γ x

theorem perm_of_map {f : Nat → Nat} {A B : Graph} (hf : InjOn f (V (A ++ B))) (h : (A.map (ren f)).Perm (B.map (ren f))) : A.Perm B := by
  obtain ⟨g, hg⟩ := exists_leftInv hf
  have h1 := h.map (ren g)
  rw [map_ren_ren, map_ren_ren, map_ren_id (f := fun x => g (f x)) (fun v hv => hg v (V_append.2 (Or.inl hv))),
    map_ren_id (f := fun x => g (f x)) (fun v hv => hg v (V_append.2 (Or.inr hv)))] at h1
  exact h1

theorem eq_of_iso_mem : ∀ {l : List Graph}, l.Pairwise (fun G H => ¬ Iso G H) → ∀ {K K' : Graph}, K ∈ l → K' ∈ l → Iso K K' → K = K'
  | [], _, K, _, h, _, _ => by cases h
  | L :: l, hl, K, K', h, h', hi => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 h with a | a <;> rcases List.mem_cons.1 h' with b | b
    · rw [a, b]
    · exact absurd (a ▸ hi) (h1 K' b)
    · exact absurd (b ▸ hi.symm) (h1 K a)
    · exact eq_of_iso_mem h2 a b hi

/-- **Symmetry.** Suppose that the left-hand side has no loops, or only loops, and that no vertex is forgotten.
    If the automorphisms of `R` induce more permutations of the old variables than `L` has automorphisms, then
    the rule has no reversible scheduler.  (`𝒜` contains all automorphisms of `L`, and `𝒢` consists of
    pairwise different induced permutations.) -/
theorem symmetry_rule {r : Rule} (pure : (∀ e ∈ r.lhs, e.1 ≠ e.2) ∨ (∀ e ∈ r.lhs, e.1 = e.2))
    (keep : ∀ x, V r.lhs x → V r.rhs x) (𝒜 𝒢 : List (Nat → Nat))
    (h𝒜 : ∀ π, IsAut r.lhs π → ∃ π' ∈ 𝒜, Agree (verts r.lhs) π π')
    (h𝒢 : 𝒢.Pairwise (fun γ γ' => ¬ Agree (verts r.lhs) γ γ')) (h𝒢' : ∀ γ ∈ 𝒢, Induced r γ)
    (hlt : 𝒜.length < 𝒢.length) : ¬ ∃ s : Scheduler r, s.Reversible := by
  classical
  rintro ⟨s, hs⟩
  let vs := verts r.lhs
  have hvs : vs.Nodup := verts_nodup _
  have hmem : ∀ x, x ∈ vs ↔ V r.lhs x := fun x => mem_verts
  let p := vs.length + 2
  obtain ⟨M, hM, ha⟩ := exists_marks pure (p := p) (by show 2 ≤ vs.length + 2; omega)
  let X := injs vs p
  let G : (Nat → Nat) → Graph := fun σ => M ++ r.lhs.map (ren σ)
  let ext : (Nat → Nat) → Nat → Nat := fun σ x => if V r.lhs x then σ x else p + x
  let T : (Nat → Nat) → Graph := fun σ => M ++ r.rhs.map (ren (ext σ))
  have ext1 : ∀ σ x, V r.lhs x → ext σ x = σ x := fun σ x h => ite_eq_left h
  have ext2 : ∀ σ x, ¬ V r.lhs x → ext σ x = p + x := fun σ x h => ite_eq_right h
  have xI : ∀ σ ∈ X, InjOn σ (V r.lhs) := fun σ hσ a b h1 h2 => (injs_spec hvs hσ).2 a ((hmem a).2 h1) b ((hmem b).2 h2)
  have xP : ∀ σ ∈ X, ∀ x, V r.lhs x → σ x < p := fun σ hσ x h => (injs_spec hvs hσ).1 x ((hmem x).2 h)
  have extI : ∀ σ ∈ X, InjOn (ext σ) r.var := by
    intro σ hσ x y _ _ h
    by_cases h1 : V r.lhs x <;> by_cases h2 : V r.lhs y
    · rw [ext1 _ _ h1, ext1 _ _ h2] at h; exact xI σ hσ x y h1 h2 h
    · rw [ext1 _ _ h1, ext2 _ _ h2] at h; have := xP σ hσ x h1; omega
    · rw [ext2 _ _ h1, ext1 _ _ h2] at h; have := xP σ hσ y h2; omega
    · rw [ext2 _ _ h1, ext2 _ _ h2] at h; omega
  have extN : ∀ σ x, r.fresh x → ¬ V M (ext σ x) := by
    intro σ x hx hV
    have := hM.1 _ hV
    rw [ext2 _ _ hx.2] at this; omega
  obtain ⟨A, aP, aM, aC⟩ := exists_reps (X.map G)
  obtain ⟨N, nP, nM, nC⟩ := exists_reps (X.map T)
  -- the successors of the marked copies are the graphs `T σ`
  have hAN : A.length ≤ N.length := by
    apply reversible_le s hs aP
    · intro K hK
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 (aM K hK)
      exact marked_active (xI σ hσ)
    · rintro K hK H ⟨C, m, hst⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 (aM K hK)
      obtain ⟨h2, h3⟩ := place_match ha (xI σ hσ) hst
      have hmp : ∀ x ∈ vs, m x < p := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := V_map.1 ((V_perm h2).1 (V_map.2 ⟨x, (hmem x).1 hx, rfl⟩))
        rw [← hxy]; exact xP σ hσ y hy
      obtain ⟨τ, hτ, hag⟩ := injs_cover (vs := vs) m hvs hmp
        (fun x hx y hy h => hst.inj x y (Or.inl ((hmem x).1 hx)) (Or.inl ((hmem y).1 hy)) h)
      obtain ⟨K', hK', hi⟩ := nC (T τ) (List.mem_map.2 ⟨τ, hτ, rfl⟩)
      refine ⟨K', hK', (Iso.of_perm (hst.tgt.trans (h3.append_right _))).trans (Iso.trans ?_ hi)⟩
      refine same_match hst.inj (extI τ hτ) ?_ (fun x hx hV => hst.new x hx (V_append.2 (Or.inl hV))) (extN τ)
      intro x _ hxL
      rw [ext1 _ _ hxL, hag x ((hmem x).2 hxL)]
  -- a marked copy arises from at most `|𝒜|` assignments
  have fib : X.length ≤ 𝒜.length * A.length := by
    apply fiber_bound (fun σ K => Iso (G σ) K) 𝒜.length A X
    · intro σ hσ; exact aC (G σ) (List.mem_map.2 ⟨σ, hσ, rfl⟩)
    · intro a _ Y hY hYa
      cases Y with
      | nil => simp
      | cons y₀ Y' =>
        have hy₀ : y₀ ∈ X := hY.subset List.mem_cons_self
        apply pigeonhole (fun y π => ∀ x ∈ vs, y x = y₀ (π x)) (fun f g => Agree vs f g)
        · exact (injs_distinct p hvs).sublist hY
        · intro y hy
          have hyX := hY.subset hy
          have h1 := place_iso hM ha (xI y hyX) (xI y₀ hy₀) (xP y hyX) ((hYa y hy).trans (hYa y₀ List.mem_cons_self).symm)
          have h2 : ∀ x, V r.lhs x → ∃ z, V r.lhs z ∧ y₀ z = y x := by
            intro x hx
            obtain ⟨z, hz, hzx⟩ := V_map.1 ((V_perm h1).1 (V_map.2 ⟨x, hx, rfl⟩))
            exact ⟨z, hz, hzx⟩
          let π : Nat → Nat := fun x => if h : V r.lhs x then Classical.choose (h2 x h) else 0
          have hπ : ∀ x, V r.lhs x → V r.lhs (π x) ∧ y₀ (π x) = y x := by
            intro x h
            have := Classical.choose_spec (h2 x h)
            simp only [π, h, dite_eq_left]; exact this
          have hπI : InjOn π (V r.lhs) := by
            intro a b h3 h4 h
            apply xI y hyX a b h3 h4
            rw [← (hπ a h3).2, ← (hπ b h4).2, h]
          have haut : IsAut r.lhs π := by
            refine ⟨hπI, perm_of_map (f := y₀) ?_ ?_⟩
            · intro a b h3 h4 h
              have key : ∀ c, V (r.lhs.map (ren π) ++ r.lhs) c → V r.lhs c := by
                intro c hc
                rcases V_append.1 hc with hc | hc
                · obtain ⟨d, hd, rfl⟩ := V_map.1 hc; exact (hπ d hd).1
                · exact hc
              exact xI y₀ hy₀ a b (key a h3) (key b h4) h
            · rw [map_ren_ren, map_ren_congr (g := y) (fun x hx => (hπ x hx).2)]; exact h1
          obtain ⟨π', hπ', hag⟩ := h𝒜 π haut
          exact ⟨π', hπ', fun x hx => by rw [← hag x hx]; exact (hπ x ((hmem x).1 hx)).2.symm⟩
        · intro y _ y' _ g h1 h2 x hx; rw [h1 x hx, h2 x hx]
  -- a result arises from at least `|𝒢|` assignments
  have hτ : ∀ K ∈ N, ∃ τ, τ ∈ X ∧ T τ = K := fun K hK => List.mem_map.1 (nM K hK)
  let τ : Graph → Nat → Nat := fun K => if h : ∃ τ, τ ∈ X ∧ T τ = K then Classical.choose h else fun _ => 0
  have τs : ∀ K ∈ N, τ K ∈ X ∧ T (τ K) = K := by
    intro K hK
    have h := hτ K hK
    have := Classical.choose_spec h
    simp only [τ, h, dite_eq_left]; exact this
  have same : ∀ τ ∈ X, ∀ x ∈ X, ∀ γ, Induced r γ → (∀ a ∈ vs, x a = τ (γ a)) → Iso (T x) (T τ) := by
    rintro τ hτX x hxX γ ⟨α, ⟨hα, hαp⟩, hαo, hαγ⟩ hxτ
    have h1 : (r.rhs.map (ren (fun a => ext τ (α a)))).Perm (r.rhs.map (ren (ext τ))) := by
      rw [← map_ren_ren]; exact hαp.map _
    refine Iso.trans ?_ (Iso.of_perm (h1.append_left M))
    -- compare the maps `ext x` and `ext τ ∘ α` on the variables of the right-hand side
    let m' : Nat → Nat := fun a => if V r.rhs a then ext τ (α a) else ext x a
    have e1 : r.rhs.map (ren (fun a => ext τ (α a))) = r.rhs.map (ren m') :=
      map_ren_congr (fun a ha => (ite_eq_left ha).symm)
    rw [e1]
    have hvar : ∀ a, r.var a → V r.rhs a := by rintro a (h | h); exact keep a h; exact h
    refine same_match (extI x hxX) ?_ ?_ (extN x) ?_
    · intro a b ha hb h
      have ha' := hvar a ha
      have hb' := hvar b hb
      simp only [m', ha', hb', ite_true] at h
      have hαV : ∀ c, V r.rhs c → r.var (α c) := fun c hc =>
        Or.inr ((V_perm hαp).1 (V_map.2 ⟨c, hc, rfl⟩))
      exact hα a b ha' hb' (extI τ hτX _ _ (hαV a ha') (hαV b hb') h)
    · intro a haR haL
      simp only [m', haR, ite_true]
      rw [ext1 _ _ ((hαo a haR).2 haL), ext1 _ _ haL, hαγ a haL, hxτ a ((hmem a).2 haL)]
    · intro a ha
      simp only [m', ha.1, ite_true]
      exact extN τ (α a) ⟨(V_perm hαp).1 (V_map.2 ⟨a, ha.1, rfl⟩), fun h => ha.2 ((hαo a ha.1).1 h)⟩
  have big : N.length * 𝒢.length ≤ X.length := by
    let Z : List (Graph × (Nat → Nat)) := N.flatMap (fun K => 𝒢.map (fun γ => (K, γ)))
    have hZ : Z.length = N.length * 𝒢.length := flatMap_length_eq (fun K _ => List.length_map _)
    rw [← hZ]
    apply pigeonhole (fun z x => x ∈ X ∧ ∀ a ∈ vs, x a = τ z.1 (z.2 a)) (fun z z' => Iso z.1 z'.1 ∧ Agree vs z.2 z'.2)
    · have key : ∀ l : List Graph, l.Pairwise (fun K K' => ¬ Iso K K') →
          (l.flatMap (fun K => 𝒢.map (fun γ => (K, γ)))).Pairwise (fun z z' : Graph × (Nat → Nat) => ¬ (Iso z.1 z'.1 ∧ Agree vs z.2 z'.2)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons K l ih =>
          intro hl
          obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
          rw [List.flatMap_cons]
          refine List.pairwise_append.2 ⟨h𝒢.map _ (fun γ γ' h h' => h h'.2), ih h2, ?_⟩
          intro z hz z' hz' h
          obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hz
          obtain ⟨K', hK', hz''⟩ := List.mem_flatMap.1 hz'
          obtain ⟨γ', _, rfl⟩ := List.mem_map.1 hz''
          exact h1 K' hK' h.1
      exact key N nP
    · intro z hz
      obtain ⟨K, hK, hz'⟩ := List.mem_flatMap.1 hz
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hz'
      obtain ⟨α, ⟨hα, _⟩, hαo, hαγ⟩ := h𝒢' γ hγ
      have hin : ∀ a ∈ vs, V r.lhs (γ a) := by
        intro a ha
        have h1 := (hmem a).1 ha
        rw [← hαγ a h1]; exact (hαo a (keep a h1)).2 h1
      obtain ⟨f, hf, hag⟩ := injs_cover (vs := vs) (fun a => τ K (γ a)) hvs (fun a ha => xP _ (τs K hK).1 _ (hin a ha))
        (by
          intro a ha b hb h
          have h1 := (hmem a).1 ha
          have h2 := (hmem b).1 hb
          have h3 := xI _ (τs K hK).1 _ _ (hin a ha) (hin b hb) h
          rw [← hαγ a h1, ← hαγ b h2] at h3
          exact hα a b (keep a h1) (keep b h2) h3)
      exact ⟨f, hf, hf, hag⟩
    · rintro z hz z' hz' x ⟨hx, h1⟩ ⟨_, h2⟩
      obtain ⟨K, hK, hz1⟩ := List.mem_flatMap.1 hz
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hz1
      obtain ⟨K', hK', hz2⟩ := List.mem_flatMap.1 hz'
      obtain ⟨γ', hγ', rfl⟩ := List.mem_map.1 hz2
      have hin : ∀ γ, Induced r γ → ∀ a ∈ vs, V r.lhs (γ a) := by
        rintro γ ⟨α, _, hαo, hαγ⟩ a ha
        have h1 := (hmem a).1 ha
        rw [← hαγ a h1]; exact (hαo a (keep a h1)).2 h1
      have i1 := same _ (τs K hK).1 x hx γ (h𝒢' γ hγ) h1
      have i2 := same _ (τs K' hK').1 x hx γ' (h𝒢' γ' hγ') h2
      rw [(τs K hK).2] at i1
      rw [(τs K' hK').2] at i2
      have hi : Iso K K' := i1.symm.trans i2
      have he : K = K' := eq_of_iso_mem nP hK hK' hi
      subst he
      refine ⟨Iso.refl _, fun a ha => ?_⟩
      have h3 : τ K (γ a) = τ K (γ' a) := (h1 a ha).symm.trans (h2 a ha)
      exact xI _ (τs K hK).1 _ _ (hin γ (h𝒢' γ hγ) a ha) (hin γ' (h𝒢' γ' hγ') a ha) h3
  have hX : 1 ≤ X.length := by
    have h1 := injs_length vs p (by show vs.length ≤ vs.length + 2; omega)
    exact Nat.le_trans (Nat.pow_pos (by show 0 < vs.length + 2 - vs.length; omega)) h1
  have hN : 0 < N.length := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hA0 : A.length = 0 := by omega
    rw [hA0, Nat.mul_zero] at fib; omega
  have h1 : N.length * 𝒢.length ≤ 𝒜.length * N.length := Nat.le_trans big (Nat.le_trans fib (Nat.mul_le_mul_left _ hAN))
  have h2 : N.length * 𝒜.length < N.length * 𝒢.length := Nat.mul_lt_mul_of_pos_left hlt hN
  rw [Nat.mul_comm 𝒜.length] at h1
  omega

end Sched
