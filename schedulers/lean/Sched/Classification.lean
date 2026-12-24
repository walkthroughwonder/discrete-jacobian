/-
  Sched/Classification.lean -- all rules with one or two edges on each side.

  `classification`: such a rule has a reversible scheduler if and only if it is, up to renaming of its
  variables, one of the 35 rules in `always ++ sometimes`; every scheduler is reversible if and only if
  it is one of the 17 rules in `always`.
-/
import Sched.Lists
import Sched.TableCheck
namespace Sched

/-! ### the 17 and the 18 -/

def onlyAddsB (r : Rule) : Bool :=
  let N := r.rhs.filter (fun e => !(verts r.lhs).contains e.1 && !(verts r.lhs).contains e.2)
  r.rhs.isPerm (r.lhs ++ N)

theorem onlyAdds_of_check {r : Rule} (h : onlyAddsB r = true) : OnlyAdds r := by
  refine ⟨_, List.isPerm_iff.1 h, ?_⟩
  rintro x ⟨e, he, hx⟩ hold
  have h1 := (List.mem_filter.1 he).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, contains_verts] at h1
  rcases hx with rfl | rfl
  · exact h1.1 hold
  · exact h1.2 hold

theorem always_ok : ∀ r ∈ always, ∀ s : Scheduler r, s.Reversible := by
  intro r hr
  have : always.all onlyAddsB = true := by decide +kernel
  exact (every_scheduler_iff r).2 (onlyAdds_of_check (List.all_eq_true.1 this r hr))

/-- some edge at an old vertex occurs with different multiplicities on the two sides -/
def changesB (r : Rule) : Bool :=
  (r.lhs ++ r.rhs).any fun e => ((verts r.lhs).contains e.1 || (verts r.lhs).contains e.2) && r.rhs.count e != r.lhs.count e

theorem not_onlyAdds_of_check {r : Rule} (h : changesB r = true) : ¬ OnlyAdds r := by
  rintro ⟨N, hN, hd⟩
  obtain ⟨e, _, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Bool.or_eq_true, contains_verts, bne_iff_ne, ne_eq] at he
  apply he.2
  rw [hN.count_eq, List.count_append]
  have : N.count e = 0 := by
    rw [List.count_eq_zero]; intro hm
    rcases he.1 with h1 | h1
    · exact hd _ (V_fst hm) h1
    · exact hd _ (V_snd hm) h1
  omega

theorem sometimes_not_all : ∀ r ∈ sometimes, ¬ ∀ s : Scheduler r, s.Reversible := by
  intro r hr h
  have : sometimes.all changesB = true := by decide +kernel
  exact not_onlyAdds_of_check (List.all_eq_true.1 this r hr) ((every_scheduler_iff r).1 h)

theorem flipTail_mirror : ∃ s : Scheduler ⟨[(0,1)], [(1,0),(2,1)]⟩, s.Reversible :=
  reversible_mirror (by decide) (by decide) (by decide) (by decide) flipTail_reversible
theorem flipHead_mirror : ∃ s : Scheduler ⟨[(0,1)], [(1,0),(2,0)]⟩, s.Reversible :=
  reversible_mirror (by decide) (by decide) (by decide) (by decide) flipHead_reversible

theorem sometimes_ok : ∀ r ∈ sometimes, ∃ s : Scheduler r, s.Reversible := by
  intro r hr
  simp only [sometimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f_loop_loop.reversible
  · exact f_leaf_loop.reversible
  · exact f_leaf_loop'.reversible
  · exact reversible_op budRule_reversible
  · exact budRule_reversible
  · exact f_loop_tail.reversible
  · exact f_double.reversible
  · exact f_leaf_tail.reversible
  · exact f_loop_head.reversible
  · exact f_leaf_head.reversible
  · exact f_leaf_head'.reversible
  · exact f_leaf_tail'.reversible
  · exact flipTail_reversible
  · exact subdivide_reversible
  · exact cut_reversible
  · exact flipHead_reversible
  · exact flipHead_mirror
  · exact flipTail_mirror

theorem always_length : always.length = 17 := by decide
theorem sometimes_length : sometimes.length = 18 := by decide

/-! ### the list is complete -/

/-- The rules of the table are the failing rules, the 18 and the 17. -/
theorem blocks_ok : blocks.flatten = failures.map (fun p => p.1) ++ (sometimes ++ always) := by decide +kernel

theorem cover11 : ∀ w ∈ rgs 0 4, ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf 1 w) r' := by
  intro w hw
  obtain ⟨k, hk, h⟩ := mem_slice hw
  have hl : (rgs 0 4).length = 15 := by decide +kernel
  rw [hl] at hk
  match k, hk, h with
  | 0, _, h => exact tableOk_sound slice11_0 w h
  | k+1, hk, _ => omega

theorem cover12 : ∀ w ∈ rgs 0 6, ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf 1 w) r' := by
  intro w hw
  obtain ⟨k, hk, h⟩ := mem_slice hw
  have hl : (rgs 0 6).length = 203 := by decide +kernel
  rw [hl] at hk
  match k, hk, h with
  | 0, _, h => exact tableOk_sound slice12_0 w h
  | k+1, hk, _ => omega

theorem cover21 : ∀ w ∈ rgs 0 6, ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf 2 w) r' := by
  intro w hw
  obtain ⟨k, hk, h⟩ := mem_slice hw
  have hl : (rgs 0 6).length = 203 := by decide +kernel
  rw [hl] at hk
  match k, hk, h with
  | 0, _, h => exact tableOk_sound slice21_0 w h
  | k+1, hk, _ => omega

theorem cover22 : ∀ w ∈ rgs 0 8, ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf 2 w) r' := by
  intro w hw
  obtain ⟨k, hk, h⟩ := mem_slice hw
  have hl : (rgs 0 8).length = 4140 := by decide +kernel
  rw [hl] at hk
  match k, hk, h with
  | 0, _, h => exact tableOk_sound slice22_0 w h
  | 1, _, h => exact tableOk_sound slice22_1 w h
  | 2, _, h => exact tableOk_sound slice22_2 w h
  | 3, _, h => exact tableOk_sound slice22_3 w h
  | 4, _, h => exact tableOk_sound slice22_4 w h
  | 5, _, h => exact tableOk_sound slice22_5 w h
  | 6, _, h => exact tableOk_sound slice22_6 w h
  | 7, _, h => exact tableOk_sound slice22_7 w h
  | 8, _, h => exact tableOk_sound slice22_8 w h
  | 9, _, h => exact tableOk_sound slice22_9 w h
  | 10, _, h => exact tableOk_sound slice22_10 w h
  | 11, _, h => exact tableOk_sound slice22_11 w h
  | 12, _, h => exact tableOk_sound slice22_12 w h
  | 13, _, h => exact tableOk_sound slice22_13 w h
  | 14, _, h => exact tableOk_sound slice22_14 w h
  | 15, _, h => exact tableOk_sound slice22_15 w h
  | 16, _, h => exact tableOk_sound slice22_16 w h
  | 17, _, h => exact tableOk_sound slice22_17 w h
  | k+18, hk, _ => omega

/-- Every rule with one or two edges on each side is equivalent to a rule of the list. -/
theorem list_complete (r : Rule) (h1 : r.lhs.length = 1 ∨ r.lhs.length = 2) (h2 : r.rhs.length = 1 ∨ r.rhs.length = 2) :
    ∃ r' ∈ blocks.flatten, RuleEquiv r r' := by
  obtain ⟨L, R⟩ := r
  -- the general step: a word, its normal form, and the entry of the table
  have go : ∀ (l : Nat) (w : List Nat), (∀ v ∈ rgs 0 w.length, ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf l v) r') →
      ∃ r' ∈ blocks.flatten, RuleEquiv (ruleOf l w) r' := by
    intro l w hw
    obtain ⟨names, v, hn, _, hv, hwv, hlt⟩ := rgs_complete w [] List.nodup_nil
    obtain ⟨r', hr', he⟩ := hw v (by simpa using hv)
    refine ⟨r', hr', ?_⟩
    have hp : ∀ u : List Nat, (pairs u).map (ren (fun i => names.getD i 0)) = pairs (u.map (fun i => names.getD i 0)) := by
      intro u
      induction u using pairs.induct with
      | case1 a b w ih => simp only [pairs, List.map_cons, ih]; rfl
      | case2 u h =>
        cases u with
        | nil => rfl
        | cons a u => cases u with
          | nil => rfl
          | cons b u => exact absurd rfl (h a b u)
    have hm : ∀ (u : List Nat) (x : Nat), V (pairs u) x → x ∈ u := by
      intro u x
      induction u using pairs.induct with
      | case1 a b w ih =>
        intro h
        rcases V_cons.1 h with (h | h) | h
        · exact h ▸ List.mem_cons_self
        · exact h ▸ List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))
      | case2 u h =>
        intro h'
        cases u with
        | nil => exact absurd h' (V_nil x)
        | cons a u => cases u with
          | nil => exact absurd h' (V_nil x)
          | cons b u => exact absurd rfl (h a b u)
    have e1 : RuleEquiv (ruleOf l v) (ruleOf l w) := by
      refine ⟨fun i => names.getD i 0, ?_, ?_, ?_⟩
      · intro x y hx hy hxy
        have hb : ∀ x, (ruleOf l v).var x → x < names.length := by
          rintro x (hx | hx)
          · exact hlt x (List.mem_of_mem_take (hm _ _ hx))
          · exact hlt x (List.mem_of_mem_drop (hm _ _ hx))
        exact nodup_getD hn (hb x hx) (hb y hy) hxy
      · simp only [ruleOf]; rw [hp, List.map_take, ← hwv]
      · simp only [ruleOf]; rw [hp, List.map_drop, ← hwv]
    -- `w ~ v ~ r'`
    obtain ⟨π, hπ, hl, hr⟩ := he
    obtain ⟨ρ, hρ, hl', hr'⟩ := e1.symm
    refine ⟨fun x => π (ρ x), ?_, ?_, ?_⟩
    · intro x y hx hy hxy
      have hV : ∀ x, (ruleOf l w).var x → (ruleOf l v).var (ρ x) := by
        rintro x (hx | hx)
        · exact Or.inl ((V_perm hl').1 (V_map.2 ⟨x, hx, rfl⟩))
        · exact Or.inr ((V_perm hr').1 (V_map.2 ⟨x, hx, rfl⟩))
      exact hρ _ _ hx hy (hπ _ _ (hV x hx) (hV y hy) hxy)
    · rw [← map_ren_ren]; exact (hl'.map _).trans hl
    · rw [← map_ren_ren]; exact (hr'.map _).trans hr
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · match L, R, h1, h2 with
    | [(a,b)], [(c,d)], _, _ => exact go 1 [a,b,c,d] cover11
  · match L, R, h1, h2 with
    | [(a,b)], [(c,d),(e,f)], _, _ => exact go 1 [a,b,c,d,e,f] cover12
  · match L, R, h1, h2 with
    | [(a,b),(c,d)], [(e,f)], _, _ => exact go 2 [a,b,c,d,e,f] cover21
  · match L, R, h1, h2 with
    | [(a,b),(c,d)], [(e,f),(g,h)], _, _ => exact go 2 [a,b,c,d,e,f,g,h] cover22

/-- **Classification of the rules with one or two edges on each side.** -/
theorem classification (r : Rule) (h1 : r.lhs.length = 1 ∨ r.lhs.length = 2) (h2 : r.rhs.length = 1 ∨ r.rhs.length = 2) :
    ((∀ s : Scheduler r, s.Reversible) ↔ ∃ r' ∈ always, RuleEquiv r r') ∧
    ((∃ s : Scheduler r, s.Reversible) ↔ ∃ r' ∈ always ++ sometimes, RuleEquiv r r') := by
  obtain ⟨r', hr', he⟩ := list_complete r h1 h2
  rw [blocks_ok] at hr'
  have back : ∀ r'' ∈ always ++ sometimes, RuleEquiv r r'' → ∃ s : Scheduler r, s.Reversible := by
    intro r'' hr'' he''
    rcases List.mem_append.1 hr'' with h | h
    · obtain ⟨s⟩ := scheduler_exists r''
      exact he''.symm.some ⟨s, always_ok r'' h s⟩
    · exact he''.symm.some (sometimes_ok r'' h)
  constructor
  · constructor
    · intro hall
      have hall' := he.all hall
      rcases List.mem_append.1 hr' with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        obtain ⟨s⟩ := scheduler_exists p.1
        exact absurd ⟨s, hall' s⟩ (failures_not_reversible p hp)
      · rcases List.mem_append.1 h with h | h
        · exact absurd hall' (sometimes_not_all r' h)
        · exact ⟨r', h, he⟩
    · rintro ⟨r'', h, he''⟩
      exact he''.symm.all (always_ok r'' h)
  · constructor
    · intro hs
      have hs' := he.some hs
      rcases List.mem_append.1 hr' with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact absurd hs' (failures_not_reversible p hp)
      · refine ⟨r', List.mem_append.2 ?_, he⟩
        rcases List.mem_append.1 h with h | h
        · exact Or.inr h
        · exact Or.inl h
    · rintro ⟨r'', h, he''⟩
      exact back r'' h he''

end Sched
