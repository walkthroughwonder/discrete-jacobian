/-
  Sched/Entry.lean -- rules up to renaming, their normal forms, and the checker for the table.
-/
import Sched.Growth
import Sched.Table
namespace Sched

/-! ### rules up to renaming -/

/-- the same rule up to the names of the variables and the order of the edges -/
def RuleEquiv (r r' : Rule) : Prop :=
  ∃ π, InjOn π r.var ∧ (r.lhs.map (ren π)).Perm r'.lhs ∧ (r.rhs.map (ren π)).Perm r'.rhs

theorem RuleEquiv.symm {r r' : Rule} : RuleEquiv r r' → RuleEquiv r' r := by
  rintro ⟨π, hπ, hl, hr⟩
  have hV : ∀ x, V (r.lhs ++ r.rhs) x ↔ r.var x := fun x => V_append
  obtain ⟨ρ, hρ⟩ := exists_leftInv (G := r.lhs ++ r.rhs) (f := π) (fun x y hx hy => hπ x y ((hV x).1 hx) ((hV y).1 hy))
  have back : ∀ y, r'.var y → ∃ x, r.var x ∧ π x = y := by
    rintro y (hy | hy)
    · obtain ⟨x, hx, h⟩ := V_map.1 ((V_perm hl).2 hy); exact ⟨x, Or.inl hx, h⟩
    · obtain ⟨x, hx, h⟩ := V_map.1 ((V_perm hr).2 hy); exact ⟨x, Or.inr hx, h⟩
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro y y' hy hy' h
    obtain ⟨x, hx, rfl⟩ := back y hy
    obtain ⟨x', hx', rfl⟩ := back y' hy'
    rw [hρ x ((hV x).2 hx), hρ x' ((hV x').2 hx')] at h; rw [h]
  · have h1 := hl.symm.map (ren ρ)
    rw [map_ren_ren, map_ren_id (f := fun x => ρ (π x)) (fun v hv => hρ v ((hV v).2 (Or.inl hv)))] at h1
    exact h1
  · have h1 := hr.symm.map (ren ρ)
    rw [map_ren_ren, map_ren_id (f := fun x => ρ (π x)) (fun v hv => hρ v ((hV v).2 (Or.inr hv)))] at h1
    exact h1

theorem RuleEquiv.step {r r' : Rule} (h : RuleEquiv r r') {G H : Graph} : Step r' G H → Step r G H := by
  obtain ⟨π, hπ, hl, hr⟩ := h
  rintro ⟨C, m, h⟩
  have v1 : ∀ x, V r.lhs x → V r'.lhs (π x) := fun x hx => (V_perm hl).1 (V_map.2 ⟨x, hx, rfl⟩)
  have v2 : ∀ x, V r.rhs x → V r'.rhs (π x) := fun x hx => (V_perm hr).1 (V_map.2 ⟨x, hx, rfl⟩)
  refine ⟨C, fun x => m (π x), ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    exact hπ _ _ hx hy (h.inj _ _ (hx.imp (v1 x) (v2 x)) (hy.imp (v1 y) (v2 y)) hxy)
  · intro x hx
    refine h.new (π x) ⟨v2 x hx.1, fun hh => ?_⟩
    obtain ⟨y, hy, hxy⟩ := V_map.1 ((V_perm hl).2 hh)
    exact hx.2 (hπ _ _ (Or.inl hy) (Or.inr hx.1) hxy ▸ hy)
  · have := hl.map (ren m)
    rw [map_ren_ren] at this
    exact h.src.trans (this.symm.append_left C)
  · have := hr.map (ren m)
    rw [map_ren_ren] at this
    exact h.tgt.trans (this.symm.append_left C)

theorem RuleEquiv.some {r r' : Rule} (h : RuleEquiv r r') (hs : ∃ s : Scheduler r, s.Reversible) :
    ∃ s : Scheduler r', s.Reversible :=
  reversible_congr (fun _ _ => h.symm.step) (fun _ _ => h.step) hs

theorem RuleEquiv.all {r r' : Rule} (h : RuleEquiv r r') (hs : ∀ s : Scheduler r, s.Reversible) :
    ∀ s : Scheduler r', s.Reversible := by
  rw [all_reversible_iff] at hs ⊢
  exact fun G G' H H' h1 h2 => hs G G' H H' (h.step h1) (h.step h2)

/-! ### normal forms: number the variables in the order of their first occurrence -/

/-- all words of length `n` in which a new letter is always the smallest unused number, `m` being used already -/
def rgs : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | m, n+1 => (List.range (m+1)).flatMap fun a => (rgs (max m (a+1)) n).map (a :: ·)

theorem rgs_complete : ∀ (w seen : List Nat), seen.Nodup → ∃ names v, names.Nodup ∧ (∃ t, names = seen ++ t) ∧
    v ∈ rgs seen.length w.length ∧ w = v.map (fun i => names.getD i 0) ∧ ∀ i ∈ v, i < names.length
  | [], seen, h => ⟨seen, [], h, ⟨[], by simp⟩, by simp [rgs], rfl, by simp⟩
  | x :: w, seen, h => by
    by_cases hx : x ∈ seen
    · obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨names, v, h1, ⟨t, ht⟩, h3, h4, h5⟩ := rgs_complete w seen h
      have hin : i < names.length := by rw [ht, List.length_append]; omega
      refine ⟨names, i :: v, h1, ⟨t, ht⟩, ?_, ?_, ?_⟩
      · simp only [rgs, List.length_cons, List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨i, by omega, v, ?_, rfl⟩
        have : max seen.length (i+1) = seen.length := by omega
        rw [this]; exact h3
      · rw [List.map_cons, ← h4]
        congr 1
        have : names.getD i 0 = names[i] := by simp [List.getD, hin]
        rw [this, ← hxi]
        simp only [ht, List.getElem_append_left hi]
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hin
        · exact h5 j hj
    · have hnd : (seen ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨h, by simp, fun a ha b hb hab => by simp at hb; subst hb; exact hx (hab ▸ ha)⟩
      obtain ⟨names, v, h1, ⟨t, ht⟩, h3, h4, h5⟩ := rgs_complete w (seen ++ [x]) hnd
      have hin : seen.length < names.length := by rw [ht]; simp only [List.length_append, List.length_cons]; omega
      refine ⟨names, seen.length :: v, h1, ⟨x :: t, by rw [ht]; simp⟩, ?_, ?_, ?_⟩
      · simp only [rgs, List.length_cons, List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨seen.length, by omega, v, ?_, rfl⟩
        have : max seen.length (seen.length+1) = (seen ++ [x]).length := by simp
        rw [this]; exact h3
      · rw [List.map_cons, ← h4]
        congr 1
        have : names.getD seen.length 0 = names[seen.length] := by simp [List.getD, hin]
        rw [this]
        simp [ht]
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hin
        · exact h5 j hj

/-- read a word as a rule with `l` edges on the left -/
def pairs : List Nat → Graph
  | a :: b :: w => (a,b) :: pairs w
  | _ => []
def ruleOf (l : Nat) (w : List Nat) : Rule := ⟨pairs (w.take (2*l)), pairs (w.drop (2*l))⟩

/-- rule number `j` of the list -/
def ruleAt (j : Nat) : Option Rule := (blocks[j / 39]?).bind (fun b => b[j % 39]?)

def entryOk (r : Rule) (e : Nat × List Nat) : Bool :=
  match ruleAt e.1 with
  | none => false
  | some r' => decide e.2.Nodup && (r.lhs ++ r.rhs).all (fun d => decide (d.1 < e.2.length) && decide (d.2 < e.2.length)) &&
      (r.lhs.map (ren (fun x => e.2.getD x 0))).isPerm r'.lhs && (r.rhs.map (ren (fun x => e.2.getD x 0))).isPerm r'.rhs

def tableOk (l : Nat) : List (List Nat) → List (Nat × List Nat) → Bool
  | [], [] => true
  | w :: ws, e :: es => entryOk (ruleOf l w) e && tableOk l ws es
  | _, _ => false

theorem nodup_getD {p : List Nat} (h : p.Nodup) {i j : Nat} (hi : i < p.length) (hj : j < p.length)
    (hij : p.getD i 0 = p.getD j 0) : i = j := by
  have h1 : p.getD i 0 = p[i] := by simp [List.getD, hi]
  have h2 : p.getD j 0 = p[j] := by simp [List.getD, hj]
  rw [h1, h2] at hij
  exact h.getElem_inj.1 hij

theorem entryOk_sound {r : Rule} {e : Nat × List Nat} (h : entryOk r e = true) : ∃ r' ∈ blocks.flatten, RuleEquiv r r' := by
  unfold entryOk at h
  split at h
  · simp at h
  · next r' hr' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmem : r' ∈ blocks.flatten := by
      unfold ruleAt at hr'
      obtain ⟨b, hb1, hb2⟩ := Option.bind_eq_some_iff.1 hr'
      exact List.mem_flatten.2 ⟨b, List.mem_of_getElem? hb1, List.mem_of_getElem? hb2⟩
    refine ⟨r', hmem, _, ?_, List.isPerm_iff.1 h3, List.isPerm_iff.1 h4⟩
    have hb : ∀ x, r.var x → x < e.2.length := by
      intro x hx
      obtain ⟨d, hd, hdx⟩ : V (r.lhs ++ r.rhs) x := V_append.2 hx
      rcases hdx with rfl | rfl
      · exact (h2 d hd).1
      · exact (h2 d hd).2
    intro x y hx hy hxy
    exact nodup_getD h1 (hb x hx) (hb y hy) hxy

theorem tableOk_sound {l : Nat} : ∀ {ws : List (List Nat)} {es : List (Nat × List Nat)}, tableOk l ws es = true →
    ∀ w ∈ ws, ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf l w) r'
  | [], _, _, w, hw => by simp at hw
  | v :: ws, [], h, _, _ => by simp [tableOk] at h
  | v :: ws, e :: es, h, w, hw => by
    simp only [tableOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact entryOk_sound h.1
    · exact tableOk_sound h.2 w hw

/-- every member of a list lies in one of its slices -/
theorem mem_slice {α : Type} {L : List α} {w : α} (h : w ∈ L) : ∃ k, 230 * k < L.length ∧ w ∈ (L.drop (230 * k)).take 230 := by
  obtain ⟨i, hi, hw⟩ := List.mem_iff_getElem.1 h
  refine ⟨i / 230, by omega, ?_⟩
  rw [List.mem_iff_getElem]
  refine ⟨i % 230, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop]
    rw [← hw]; congr 1; omega

end Sched
