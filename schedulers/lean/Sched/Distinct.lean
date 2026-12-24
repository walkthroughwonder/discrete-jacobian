/-
  Sched/Distinct.lean -- the list of the 1501 rules contains no rule twice, not even up to renaming.
-/
import Sched.Key
import Sched.Places
import Sched.Classification
namespace Sched

/-- the key of every rule leads to the place of the rule in the list -/
def placesOk : List Rule → Nat → Bool
  | [], _ => true
  | r :: rs, i => Nat.beq (places.get (key r)) i && Nat.ble r.lhs.length 2 && Nat.ble r.rhs.length 2 && placesOk rs (i+1)

theorem placesOk_sound : ∀ (l : List Rule) (s : Nat), placesOk l s = true → ∀ (i : Nat) (h : i < l.length),
    places.get (key l[i]) = s + i ∧ l[i].lhs.length ≤ 2 ∧ l[i].rhs.length ≤ 2
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, s, hl, i, h => by
    simp only [placesOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hl
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
    match i, h with
    | 0, _ => exact ⟨h1, h2, h3⟩
    | i+1, h =>
      have := placesOk_sound rs (s+1) h4 i (by simpa using h)
      refine ⟨?_, this.2⟩
      rw [show s + (i+1) = s + 1 + i by omega]; exact this.1

set_option maxRecDepth 1000000 in
theorem places_ok : placesOk blocks.flatten 0 = true := by decide +kernel

/-- **No rule occurs twice in the list**, not even up to renaming. -/
theorem list_distinct : blocks.flatten.Pairwise (fun r r' => ¬ RuleEquiv r r') := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij he
  obtain ⟨a, a1, a2⟩ := placesOk_sound _ _ places_ok i hi
  obtain ⟨b, b1, b2⟩ := placesOk_sound _ _ places_ok j hj
  rw [key_eq he a1 a2 b1 b2] at a
  omega

theorem list_length : blocks.flatten.length = 1501 := by decide +kernel

/-- the list: 1466 rules without a reversible scheduler, the 18 and the 17 -/
def rules : List Rule := failures.map (fun p => p.1) ++ (sometimes ++ always)

/-- **There are exactly 1501 rules with one or two edges on each side**, up to renaming: the list has 1501 members, no two of
    them are equivalent, and every rule with one or two edges on each side is equivalent to one of them. -/
theorem rules_exactly : rules.length = 1501 ∧ rules.Pairwise (fun r r' => ¬ RuleEquiv r r') ∧
    (∀ r ∈ rules, (r.lhs.length = 1 ∨ r.lhs.length = 2) ∧ (r.rhs.length = 1 ∨ r.rhs.length = 2)) ∧
    ∀ r : Rule, (r.lhs.length = 1 ∨ r.lhs.length = 2) → (r.rhs.length = 1 ∨ r.rhs.length = 2) → ∃ r' ∈ rules, RuleEquiv r r' := by
  have hb : rules = blocks.flatten := blocks_ok.symm
  rw [hb]
  refine ⟨list_length, list_distinct, ?_, list_complete⟩
  have h : blocks.flatten.all (fun r => (r.lhs.length == 1 || r.lhs.length == 2) && (r.rhs.length == 1 || r.rhs.length == 2)) = true := by
    decide +kernel
  intro r hr
  have := List.all_eq_true.1 h r hr
  simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using this

end Sched
