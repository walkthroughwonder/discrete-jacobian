/-
  Sched/Signs.lean -- the sign of a permutation of the numbers below `M`, as a Boolean (`true` for odd).

  `par_comp`: the sign of a composition.  `par_swap`: the exchange of 0 and 1 is odd.
-/
import Sched.Rigid
namespace Sched.Mirror

/-- a function that is injective on a list without repetitions and maps it into itself permutes it -/
theorem nodup_map_perm {α : Type} [BEq α] [LawfulBEq α] {l : List α} {f : α → α} (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hm : ∀ a ∈ l, f a ∈ l) : (l.map f).Perm l := by
  have hn : (l.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb h he => h (hf a ha b hb he)) hl
  apply perm_of_count_le
  · intro e
    by_cases he : e ∈ l.map f
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      rw [hn.count_of_mem he, hl.count_of_mem (hm a ha)]; exact Nat.le_refl _
    · rw [List.count_eq_zero.2 he]; exact Nat.zero_le _
  · simp

/-- `π` permutes the numbers below `M` -/
def PermOn (M : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < M → π i < M) ∧ ∀ i j, i < M → j < M → π i = π j → i = j

theorem PermOn.comp {M : Nat} {π ρ : Nat → Nat} (h : PermOn M π) (k : PermOn M ρ) : PermOn M (fun i => π (ρ i)) :=
  ⟨fun i hi => h.1 _ (k.1 i hi), fun i j hi hj he => k.2 i j hi hj (h.2 _ _ (k.1 i hi) (k.1 j hj) he)⟩

/-- the pairs `i < j < M` -/
def prs (M : Nat) : List (Nat × Nat) := (List.range M).flatMap fun j => (List.range j).map fun i => (i, j)

theorem mem_prs {M : Nat} {p : Nat × Nat} : p ∈ prs M ↔ p.1 < p.2 ∧ p.2 < M := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨List.mem_range.1 hi, List.mem_range.1 hj⟩
  · rintro ⟨h1, h2⟩
    exact List.mem_flatMap.2 ⟨p.2, List.mem_range.2 h2, List.mem_map.2 ⟨p.1, List.mem_range.2 h1, rfl⟩⟩

theorem prs_nodup (M : Nat) : (prs M).Nodup := by
  rw [prs, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} h he => h (congrArg Prod.fst he)) (List.nodup_range (n := j))
  · refine List.Pairwise.imp (fun {a b} h x hx y hy he => ?_) (List.nodup_range (n := M))
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i', _, rfl⟩ := List.mem_map.1 hy
    exact h (congrArg Prod.snd he)

/-- the sign: is the number of pairs in the wrong order odd? -/
def par (M : Nat) (π : Nat → Nat) : Bool := (prs M).countP (fun p => decide (π p.2 < π p.1)) % 2 == 1

theorem par_congr {M : Nat} {π ρ : Nat → Nat} (h : ∀ i, i < M → π i = ρ i) : par M π = par M ρ := by
  have : (prs M).countP (fun p => decide (π p.2 < π p.1)) = (prs M).countP (fun p => decide (ρ p.2 < ρ p.1)) := by
    apply List.countP_congr
    intro p hp
    obtain ⟨h1, h2⟩ := mem_prs.1 hp
    rw [h p.2 h2, h p.1 (by omega)]
  rw [par, par, this]

theorem countP_xor {α : Type} (f g : α → Bool) : ∀ l : List α,
    l.countP (fun a => f a ^^ g a) % 2 = (l.countP f + l.countP g) % 2
  | [] => rfl
  | a :: l => by
    have ih := countP_xor f g l
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

/-- the pair `{ρ i, ρ j}` in the right order -/
def srt (ρ : Nat → Nat) (p : Nat × Nat) : Nat × Nat := if ρ p.1 < ρ p.2 then (ρ p.1, ρ p.2) else (ρ p.2, ρ p.1)

theorem srt_perm {M : Nat} {ρ : Nat → Nat} (h : PermOn M ρ) : ((prs M).map (srt ρ)).Perm (prs M) := by
  apply nodup_map_perm (prs_nodup M)
  · rintro ⟨i, j⟩ ha ⟨i', j'⟩ hb he
    obtain ⟨h1, h2⟩ := mem_prs.1 ha
    obtain ⟨h3, h4⟩ := mem_prs.1 hb
    simp only at h1 h2 h3 h4
    have n1 : ρ i ≠ ρ j := fun h' => by have := h.2 i j (by omega) h2 h'; omega
    have n2 : ρ i' ≠ ρ j' := fun h' => by have := h.2 i' j' (by omega) h4 h'; omega
    simp only [srt] at he
    split at he <;> split at he <;> simp only [Prod.mk.injEq] at he
    · rw [Prod.mk.injEq]; exact ⟨h.2 _ _ (by omega) (by omega) he.1, h.2 _ _ h2 h4 he.2⟩
    · have a1 := h.2 _ _ (by omega) h4 he.1
      have a2 := h.2 _ _ h2 (by omega) he.2
      omega
    · have a1 := h.2 _ _ h2 (by omega) he.1
      have a2 := h.2 _ _ (by omega) h4 he.2
      omega
    · rw [Prod.mk.injEq]; exact ⟨h.2 _ _ (by omega) (by omega) he.2, h.2 _ _ h2 h4 he.1⟩
  · rintro ⟨i, j⟩ ha
    obtain ⟨h1, h2⟩ := mem_prs.1 ha
    simp only at h1 h2
    have n1 : ρ i ≠ ρ j := fun h' => by have := h.2 i j (by omega) h2 h'; omega
    have b1 := h.1 i (by omega)
    have b2 := h.1 j h2
    have e : srt ρ (i, j) = if ρ i < ρ j then (ρ i, ρ j) else (ρ j, ρ i) := rfl
    rw [mem_prs, e]
    split <;> simp only <;> omega

theorem par_comp {M : Nat} {π ρ : Nat → Nat} (hπ : PermOn M π) (hρ : PermOn M ρ) :
    par M (fun i => π (ρ i)) = (par M π ^^ par M ρ) := by
  have h1 : (prs M).countP (fun p => decide (π (ρ p.2) < π (ρ p.1))) =
      (prs M).countP (fun p => decide (π (srt ρ p).2 < π (srt ρ p).1) ^^ decide (ρ p.2 < ρ p.1)) := by
    apply List.countP_congr
    rintro ⟨i, j⟩ hp
    obtain ⟨h1, h2⟩ := mem_prs.1 hp
    simp only at h1 h2
    have n1 : ρ i ≠ ρ j := fun h' => by have := hρ.2 i j (by omega) h2 h'; omega
    have n2 : π (ρ i) ≠ π (ρ j) := fun h' => n1 (hπ.2 _ _ (hρ.1 i (by omega)) (hρ.1 j h2) h')
    simp only [srt]
    by_cases c : ρ i < ρ j
    · have : ¬ ρ j < ρ i := by omega
      simp [c, this]
    · have c' : ρ j < ρ i := by omega
      by_cases d : π (ρ j) < π (ρ i)
      · have : ¬ π (ρ i) < π (ρ j) := by omega
        simp [c, c', d, this]
      · have : π (ρ i) < π (ρ j) := by omega
        simp [c, c', d, this]
  have h2 : (prs M).countP (fun p => decide (π (srt ρ p).2 < π (srt ρ p).1)) =
      (prs M).countP (fun p => decide (π p.2 < π p.1)) := by
    have := (srt_perm hρ).countP_eq (fun p => decide (π p.2 < π p.1))
    rw [List.countP_map] at this
    exact this
  have h3 := countP_xor (fun p => decide (π (srt ρ p).2 < π (srt ρ p).1)) (fun p => decide (ρ p.2 < ρ p.1)) (prs M)
  rw [h2] at h3
  simp only [par, h1]
  generalize (prs M).countP (fun p => decide (π (srt ρ p).2 < π (srt ρ p).1) ^^ decide (ρ p.2 < ρ p.1)) = a at h3 ⊢
  generalize (prs M).countP (fun p => decide (π p.2 < π p.1)) = b at h3 ⊢
  generalize (prs M).countP (fun p => decide (ρ p.2 < ρ p.1)) = c at h3 ⊢
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp [ha, hb, hc] <;> omega

/-- the exchange of 0 and 1 -/
def ex01 (i : Nat) : Nat := if i = 0 then 1 else if i = 1 then 0 else i

theorem ex_ex (i : Nat) : ex01 (ex01 i) = i := by
  unfold ex01; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem ex_perm {M : Nat} (h : 2 ≤ M) : PermOn M ex01 :=
  ⟨fun i hi => by unfold ex01; split <;> (try split) <;> omega, fun i j _ _ he => by rw [← ex_ex i, he, ex_ex]⟩

theorem par_id (M : Nat) : par M (fun i => i) = false := by
  have : (prs M).countP (fun p => decide (p.2 < p.1)) = 0 := by
    rw [List.countP_eq_zero]
    intro p hp
    have := (mem_prs.1 hp).1
    simp only [decide_eq_true_eq]; omega
  simp [par, this]

theorem par_swap {M : Nat} (h : 2 ≤ M) : par M ex01 = true := by
  -- only the pair (0, 1) changes its order
  have h1 : (prs M).countP (fun p => decide (ex01 p.2 < ex01 p.1)) = (prs M).count (0, 1) := by
    rw [List.count]
    apply List.countP_congr
    rintro ⟨i, j⟩ hp
    have h1 := (mem_prs.1 hp).1
    simp only at h1
    simp only [decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq, ex01]
    split <;> split <;> (try split) <;> (try split) <;> omega
  have h2 : (prs M).count (0, 1) = 1 := (prs_nodup M).count_of_mem (mem_prs.2 ⟨by simp, by simp only; omega⟩)
  simp [par, h1, h2]

end Sched.Mirror
