/-
  Sched/Key.lean -- a number attached to every rule with at most two edges on each side that does not depend on the
  names of the variables or on the order of the edges.  It serves to show that the lists contain no rule twice.
-/
import Sched.Entry
namespace Sched

/-- the letters of a rule whose sides are written down in a given order -/
def word (L R : Graph) : List Nat := (L ++ R).flatMap fun e => [e.1, e.2]

/-- replace every letter by the place of its first occurrence -/
def firsts (w : List Nat) : List Nat := w.map fun x => w.idxOf x

def digits (w : List Nat) : Nat := w.foldl (fun n d => 8 * n + d) 1

def code (L R : Graph) : Nat := digits (L.length :: firsts (word L R))

/-- the orders in which one or two edges can be written down -/
def orders : Graph → List Graph
  | [a, b] => [[a, b], [b, a]]
  | L => [L]

def codes (r : Rule) : List Nat := (orders r.lhs).flatMap fun L => (orders r.rhs).map fun R => code L R

def least : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (least (b :: l))

/-- the smallest code of the rule -/
def key (r : Rule) : Nat := least (codes r)

theorem least_spec : ∀ l : List Nat, l ≠ [] → least l ∈ l ∧ ∀ c ∈ l, least l ≤ c
  | [], h => absurd rfl h
  | [a], _ => by simp [least]
  | a :: b :: l, _ => by
    obtain ⟨h1, h2⟩ := least_spec (b :: l) (by simp)
    constructor
    · by_cases h : a ≤ least (b :: l)
      · have : least (a :: b :: l) = a := by show min a _ = a; omega
        rw [this]; exact List.mem_cons_self
      · have : least (a :: b :: l) = least (b :: l) := by show min a _ = _; omega
        rw [this]; exact List.mem_cons_of_mem _ h1
    · intro c hc
      have h3 : least (a :: b :: l) = min a (least (b :: l)) := rfl
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · have := h2 c hc; omega

theorem idxOf_map {π : Nat → Nat} : ∀ (w : List Nat) (x : Nat), (∀ y ∈ w, π y = π x → y = x) → (w.map π).idxOf (π x) = w.idxOf x
  | [], _, _ => rfl
  | y :: w, x, h => by
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hy : y = x
    · subst hy; simp
    · have h1 : π y ≠ π x := fun h2 => hy (h y List.mem_cons_self h2)
      have h2 : (π y == π x) = false := by simpa using h1
      have h3 : (y == x) = false := by simpa using hy
      rw [h2, h3, idxOf_map w x (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem firsts_map {π : Nat → Nat} {w : List Nat} (h : ∀ x ∈ w, ∀ y ∈ w, π x = π y → x = y) : firsts (w.map π) = firsts w := by
  simp only [firsts, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact idxOf_map w x (fun y hy hyx => h y hy x hx hyx)

theorem word_map (π : Nat → Nat) (L R : Graph) : word (L.map (ren π)) (R.map (ren π)) = (word L R).map π := by
  simp only [word, ← List.map_append]
  induction L ++ R with
  | nil => rfl
  | cons e G ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]; rfl

theorem mem_word {L R : Graph} {x : Nat} (h : x ∈ word L R) : V (L ++ R) x := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  exact ⟨e, he, hx.imp Eq.symm Eq.symm⟩

theorem mem_orders {L K : Graph} (h : L.Perm K) (hK : K.length ≤ 2) : L ∈ orders K := by
  match K, hK with
  | [], _ => rw [List.perm_nil.1 h]; simp [orders]
  | [a], _ => rw [List.perm_singleton.1 h]; simp [orders]
  | [a, b], _ =>
    have hl := h.length_eq
    match L, hl with
    | [x, y], _ =>
      have hx : x = a ∨ x = b := by simpa using h.mem_iff.1 (List.mem_cons_self (a := x) (l := [y]))
      rcases hx with rfl | rfl
      · have h1 := (List.perm_cons x).1 h
        rw [List.perm_singleton] at h1
        simp only [orders, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (by rw [h1])
      · have h1 := (List.perm_cons x).1 (h.trans (List.Perm.swap _ _ _))
        rw [List.perm_singleton] at h1
        simp only [orders, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr (by rw [h1])

theorem orders_perm {L K : Graph} (h : L ∈ orders K) : L.Perm K := by
  match K with
  | [] => simp [orders] at h; subst h; exact List.Perm.refl _
  | [a] => simp [orders] at h; subst h; exact List.Perm.refl _
  | [a, b] =>
    simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _
  | a :: b :: c :: K => simp [orders] at h; subst h; exact List.Perm.refl _

theorem codes_ne (r : Rule) : codes r ≠ [] := by
  have ho : ∀ K : Graph, ∃ L, L ∈ orders K := by
    intro K
    match K with
    | [] => exact ⟨[], by simp [orders]⟩
    | [a] => exact ⟨[a], by simp [orders]⟩
    | [a, b] => exact ⟨[a, b], by simp [orders]⟩
    | a :: b :: c :: K => exact ⟨a :: b :: c :: K, by simp [orders]⟩
  obtain ⟨L, hL⟩ := ho r.lhs
  obtain ⟨R, hR⟩ := ho r.rhs
  intro h
  have : code L R ∈ codes r := List.mem_flatMap.2 ⟨L, hL, List.mem_map.2 ⟨R, hR, rfl⟩⟩
  rw [h] at this; exact absurd this List.not_mem_nil

theorem codes_sub {r r' : Rule} (h : RuleEquiv r r') (h1 : r'.lhs.length ≤ 2) (h2 : r'.rhs.length ≤ 2) :
    ∀ c ∈ codes r, c ∈ codes r' := by
  intro c hc
  obtain ⟨L, hL, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hc
  obtain ⟨π, hπ, hl, hr⟩ := h
  have pL := orders_perm hL
  have pR := orders_perm hR
  refine List.mem_flatMap.2 ⟨L.map (ren π), mem_orders ((pL.map _).trans hl) h1, List.mem_map.2
    ⟨R.map (ren π), mem_orders ((pR.map _).trans hr) h2, ?_⟩⟩
  have hv : ∀ x ∈ word L R, r.var x := by
    intro x hx
    rcases V_append.1 (mem_word hx) with h | h
    · exact Or.inl ((V_perm pL).1 h)
    · exact Or.inr ((V_perm pR).1 h)
  simp only [code, List.length_map]
  rw [word_map, firsts_map (fun x hx y hy hxy => hπ x y (hv x hx) (hv y hy) hxy)]

/-- Equivalent rules have the same key. -/
theorem key_eq {r r' : Rule} (h : RuleEquiv r r') (h1 : r.lhs.length ≤ 2) (h2 : r.rhs.length ≤ 2)
    (h1' : r'.lhs.length ≤ 2) (h2' : r'.rhs.length ≤ 2) : key r = key r' := by
  obtain ⟨a1, a2⟩ := least_spec (codes r) (codes_ne r)
  obtain ⟨b1, b2⟩ := least_spec (codes r') (codes_ne r')
  have c1 := a2 _ (codes_sub h.symm h1 h2 _ b1)
  have c2 := b2 _ (codes_sub h h1' h2' _ a1)
  exact Nat.le_antisymm c1 c2

end Sched
