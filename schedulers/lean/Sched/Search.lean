/-
  Sched/Search.lean -- a verified search for matches, and with it
    * a decision procedure for isomorphism (`isoB_iff`),
    * a complete list of successors up to isomorphism (`succs_complete`, `succs_sound`),
    * the soundness of failure certificates (`no_reversible_scheduler`).
-/
import Sched.Basic
namespace Sched

/-! ### taking one element out of a list -/

def takes {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (takes l).map (fun p => (p.1, a :: p.2))

theorem takes_perm {α : Type} {a : α} {r : List α} : ∀ {l : List α}, (a, r) ∈ takes l → l.Perm (a :: r)
  | [], h => by simp [takes] at h
  | b :: l, h => by
    simp only [takes, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨c, s, hs, rfl, rfl⟩
    · exact List.Perm.refl _
    · exact ((takes_perm hs).cons b).trans (List.Perm.swap _ _ _)

theorem takes_of_mem {α : Type} {a : α} : ∀ {l : List α}, a ∈ l → ∃ r, (a, r) ∈ takes l
  | [], h => by simp at h
  | b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨l, by simp [takes]⟩
    · obtain ⟨r, hr⟩ := takes_of_mem h
      exact ⟨b :: r, by simp only [takes, List.mem_cons, List.mem_map]; exact Or.inr ⟨(a, r), hr, rfl⟩⟩

theorem takes_complete {α : Type} {a : α} {l r : List α} (h : l.Perm (a :: r)) :
    ∃ r', (a, r') ∈ takes l ∧ r'.Perm r := by
  obtain ⟨r', hr'⟩ := takes_of_mem (h.mem_iff.2 List.mem_cons_self)
  exact ⟨r', hr', List.Perm.cons_inv ((takes_perm hr').symm.trans h)⟩

/-! ### partial injective assignments -/

abbrev Asg := List (Nat × Nat)

def look : Asg → Nat → Option Nat
  | [], _ => none
  | (y, w) :: b, x => if y = x then some w else look b x

def bind1 (b : Asg) (x v : Nat) : Option Asg :=
  match look b x with
  | some w => if w = v then some b else none
  | none => if b.any (fun p => p.2 == v) then none else some ((x, v) :: b)

/-- `b` is injective as a partial map. -/
def Asg.Inj (b : Asg) : Prop := ∀ x y v, look b x = some v → look b y = some v → x = y

/-- Every value of `b` agrees with `m`. -/
def Asg.Below (b : Asg) (m : Nat → Nat) : Prop := ∀ p ∈ b, m p.1 = p.2

/-- `b` assigns values to elements of `P` only. -/
def Asg.On (b : Asg) (P : Nat → Prop) : Prop := ∀ p ∈ b, P p.1

def Asg.le (b c : Asg) : Prop := ∀ x v, look b x = some v → look c x = some v

theorem look_mem {b : Asg} {x v : Nat} (h : look b x = some v) : (x, v) ∈ b := by
  induction b with
  | nil => simp [look] at h
  | cons p b ih =>
    obtain ⟨y, w⟩ := p
    simp only [look] at h
    by_cases hy : y = x
    · rw [ite_eq_left hy] at h; cases h; subst hy; exact List.mem_cons_self
    · rw [ite_eq_right hy] at h; exact List.mem_cons_of_mem _ (ih h)

theorem bind1_sound {b c : Asg} {x v : Nat} (hb : b.Inj) (h : bind1 b x v = some c) :
    c.Inj ∧ b.le c ∧ look c x = some v ∧ (∀ y w, look c y = some w → look b y = some w ∨ (y = x ∧ w = v)) := by
  unfold bind1 at h
  split at h
  · next w hw =>
    split at h
    · next hv => cases h; subst hv; exact ⟨hb, fun _ _ h => h, hw, fun _ _ h => Or.inl h⟩
    · cases h
  · next hw =>
    split at h
    · cases h
    · next hnew =>
      cases h
      have hv : ∀ y, look b y ≠ some v := by
        intro y hy
        apply hnew
        exact List.any_eq_true.2 ⟨(y, v), look_mem hy, by simp⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y z u hy hz
        simp only [look] at hy hz
        by_cases h1 : x = y <;> by_cases h2 : x = z
        · exact h1.symm.trans h2
        · rw [ite_eq_left h1] at hy; rw [ite_eq_right h2] at hz; cases hy; exact absurd hz (hv z)
        · rw [ite_eq_right h1] at hy; rw [ite_eq_left h2] at hz; cases hz; exact absurd hy (hv y)
        · rw [ite_eq_right h1] at hy; rw [ite_eq_right h2] at hz; exact hb y z u hy hz
      · intro y w hy
        have : x ≠ y := by intro hxy; subst hxy; rw [hw] at hy; cases hy
        simp only [look, ite_eq_right this]; exact hy
      · simp [look]
      · intro y w hy
        simp only [look] at hy
        by_cases h1 : x = y
        · rw [ite_eq_left h1] at hy; cases hy; exact Or.inr ⟨h1.symm, rfl⟩
        · rw [ite_eq_right h1] at hy; exact Or.inl hy

theorem look_isSome {b : Asg} {x v : Nat} (h : (x, v) ∈ b) : ∃ w, look b x = some w := by
  induction b with
  | nil => simp at h
  | cons p b ih =>
    obtain ⟨y, w⟩ := p
    by_cases hy : y = x
    · exact ⟨w, by simp [look, hy]⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd rfl hy
      · obtain ⟨u, hu⟩ := ih h
        exact ⟨u, by simp [look, hy, hu]⟩

theorem bind1_complete {b : Asg} {m : Nat → Nat} {P : Nat → Prop} {x : Nat} (hm : InjOn m P) (hx : P x)
    (hP : b.On P) (hb : b.Below m) :
    ∃ c : Asg, bind1 b x (m x) = some c ∧ Asg.Below c m ∧ Asg.On c P := by
  unfold bind1
  split
  · next w hw =>
    have := hb _ (look_mem hw)
    exact ⟨b, by rw [ite_eq_left this.symm], hb, hP⟩
  · next hw =>
    have hno : b.any (fun p => p.2 == m x) = false := by
      rw [List.any_eq_false]
      intro p hp hpx
      have h1 : p.2 = m x := by simpa using hpx
      have h2 : p.1 = x := hm _ _ (hP p hp) hx ((hb p hp).trans h1)
      obtain ⟨u, hu⟩ := look_isSome (b := b) (x := p.1) (v := p.2) hp
      rw [h2, hw] at hu; cases hu
    refine ⟨(x, m x) :: b, by rw [hno]; rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hb p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hx
      · exact hP p hp

/-! ### all matches of a pattern -/

/-- All injective matches of the pattern edges into `G` extending `b`, with what is left of `G`. -/
def matchAll : Graph → Asg → Graph → List (Asg × Graph)
  | [], b, G => [(b, G)]
  | p :: ps, b, G => (takes G).flatMap fun er =>
      match bind1 b p.1 er.1.1 with
      | none => []
      | some b1 => match bind1 b1 p.2 er.1.2 with
        | none => []
        | some b2 => matchAll ps b2 er.2

/-- The renaming given by an assignment; unassigned names go above `t`. -/
def Asg.fn (b : Asg) (t : Nat) (x : Nat) : Nat :=
  match look b x with
  | some v => v
  | none => t + x

theorem Asg.fn_some {b : Asg} {t x v : Nat} (h : look b x = some v) : b.fn t x = v := by
  simp [Asg.fn, h]

theorem Asg.fn_none {b : Asg} {t x : Nat} (h : look b x = none) : b.fn t x = t + x := by
  simp [Asg.fn, h]

theorem matchAll_sound (t : Nat) : ∀ (ps : Graph) (b : Asg) (G : Graph) (c : Asg) (R : Graph), b.Inj →
    (c, R) ∈ matchAll ps b G →
    c.Inj ∧ b.le c ∧ G.Perm (R ++ ps.map (ren (c.fn t))) ∧ (∀ x, V ps x → ∃ v, look c x = some v) ∧
    (∀ x v, look c x = some v → look b x = some v ∨ V ps x)
  | [], b, G, c, R, hb, h => by
    simp only [matchAll, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hb, fun _ _ h => h, by simp, fun x hx => absurd hx (V_nil x), fun _ _ h => Or.inl h⟩
  | p :: ps, b, G, c, R, hb, h => by
    simp only [matchAll, List.mem_flatMap] at h
    obtain ⟨⟨e, rest⟩, he, h⟩ := h
    simp only at h
    split at h
    · simp at h
    · next b1 h1 =>
      split at h
      · simp at h
      · next b2 h2 =>
        obtain ⟨i1, l1, k1, o1⟩ := bind1_sound hb h1
        obtain ⟨i2, l2, k2, o2⟩ := bind1_sound i1 h2
        obtain ⟨i3, l3, p3, d3, o3⟩ := matchAll_sound t ps b2 rest c R i2 h
        have v1 : look c p.1 = some e.1 := l3 _ _ (l2 _ _ k1)
        have v2 : look c p.2 = some e.2 := l3 _ _ k2
        refine ⟨i3, fun x v hx => l3 _ _ (l2 _ _ (l1 _ _ hx)), ?_, ?_, ?_⟩
        · have he' : ren (c.fn t) p = e := by
            simp only [ren, Asg.fn_some v1, Asg.fn_some v2]
          rw [List.map_cons, he']
          exact (takes_perm he).trans ((p3.cons e).trans List.perm_middle.symm)
        · intro x hx
          rcases V_cons.1 hx with (h | h) | h
          · exact ⟨e.1, h ▸ v1⟩
          · exact ⟨e.2, h ▸ v2⟩
          · exact d3 x h
        · intro x v hx
          rcases o3 x v hx with h | h
          · rcases o2 x v h with h | ⟨h, _⟩
            · rcases o1 x v h with h | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (V_cons.2 (Or.inl (Or.inl h.symm)))
            · exact Or.inr (V_cons.2 (Or.inl (Or.inr h.symm)))
          · exact Or.inr (V_cons.2 (Or.inr h))

theorem matchAll_complete {m : Nat → Nat} {P : Nat → Prop} (hm : InjOn m P) :
    ∀ (ps : Graph) (b : Asg) (G R : Graph), (∀ x, V ps x → P x) → b.On P → b.Below m →
    G.Perm (R ++ ps.map (ren m)) →
    ∃ (c : Asg) (R' : Graph), (c, R') ∈ matchAll ps b G ∧ R'.Perm R ∧ Asg.Below c m
  | [], b, G, R, _, _, hb, h => ⟨b, G, by simp [matchAll], by simpa using h, hb⟩
  | p :: ps, b, G, R, hP, hbP, hb, h => by
    have h' : G.Perm (ren m p :: (R ++ ps.map (ren m))) := by
      rw [List.map_cons] at h; exact h.trans List.perm_middle
    obtain ⟨rest, hr, hrp⟩ := takes_complete h'
    obtain ⟨b1, e1, m1, o1⟩ := bind1_complete hm (hP p.1 (V_cons.2 (Or.inl (Or.inl rfl)))) hbP hb
    obtain ⟨b2, e2, m2, o2⟩ := bind1_complete hm (hP p.2 (V_cons.2 (Or.inl (Or.inr rfl)))) o1 m1
    obtain ⟨c, R', hc, hR, hcm⟩ := matchAll_complete hm ps b2 rest R
      (fun x hx => hP x (V_cons.2 (Or.inr hx))) o2 m2 hrp
    refine ⟨c, R', ?_, hR, hcm⟩
    simp only [matchAll, List.mem_flatMap]
    refine ⟨(ren m p, rest), hr, ?_⟩
    simp only [ren, e1, e2]
    exact hc

/-! ### isomorphism is decidable -/

def isoB (G H : Graph) : Bool := (matchAll G [] H).any (fun p => p.2.isEmpty)

theorem nil_inj : Asg.Inj [] := fun x y v h => by simp [look] at h

theorem isoB_iff {G H : Graph} : isoB G H = true ↔ Iso G H := by
  constructor
  · intro h
    obtain ⟨⟨c, R⟩, hc, hR⟩ := List.any_eq_true.1 h
    have hR' : R = [] := by simpa using hR
    subst hR'
    obtain ⟨i, _, p, d, _⟩ := matchAll_sound 0 G [] H c [] nil_inj hc
    refine ⟨c.fn 0, ?_, by simpa using p.symm⟩
    intro x y hx hy hxy
    obtain ⟨v, hv⟩ := d x hx
    obtain ⟨w, hw⟩ := d y hy
    rw [Asg.fn_some hv, Asg.fn_some hw] at hxy
    subst hxy
    exact i x y v hv hw
  · rintro ⟨f, hf, hp⟩
    obtain ⟨c, R, hc, hR, _⟩ := matchAll_complete hf G [] H [] (fun _ h => h)
      (fun p hp => by simp at hp) (fun p hp => by simp at hp) (by simpa using hp.symm)
    have : R = [] := by simpa using hR
    subst this
    exact List.any_eq_true.2 ⟨(c, []), hc, rfl⟩

instance (G H : Graph) : Decidable (Iso G H) := decidable_of_iff _ isoB_iff

/-! ### all successors -/

def succs (r : Rule) (G : Graph) : List Graph :=
  (matchAll r.lhs [] G).map fun p => p.2 ++ r.rhs.map (ren (p.1.fn (top G)))

theorem succs_sound {r : Rule} {G K : Graph} (h : K ∈ succs r G) : Step r G K := by
  obtain ⟨⟨c, R⟩, hc, rfl⟩ := List.mem_map.1 h
  obtain ⟨i, _, p, d, o⟩ := matchAll_sound (top G) r.lhs [] G c R nil_inj hc
  have hdom : ∀ x v, look c x = some v → V r.lhs x := by
    intro x v hx
    rcases o x v hx with h | h
    · simp [look] at h
    · exact h
  have hval : ∀ x v, look c x = some v → V G v := by
    intro x v hx
    refine (V_perm p).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hdom x v hx, Asg.fn_some hx⟩)))
  refine ⟨R, c.fn (top G), ?_, ?_, p, List.Perm.refl _⟩
  · intro x y _ _ hxy
    cases hx : look c x with
    | some v =>
      cases hy : look c y with
      | some w =>
        rw [Asg.fn_some hx, Asg.fn_some hy] at hxy; subst hxy; exact i x y v hx hy
      | none =>
        rw [Asg.fn_some hx, Asg.fn_none hy] at hxy
        have := lt_top (hval x v hx); omega
    | none =>
      cases hy : look c y with
      | some w =>
        rw [Asg.fn_none hx, Asg.fn_some hy] at hxy
        have := lt_top (hval y w hy); omega
      | none => rw [Asg.fn_none hx, Asg.fn_none hy] at hxy; omega
  · intro x hx hv
    have hn : look c x = none := by
      cases h : look c x with
      | none => rfl
      | some v => exact absurd (hdom x v h) hx.2
    simp only [Asg.fn_none hn] at hv
    have := lt_top hv; omega

theorem succs_complete {r : Rule} {G H : Graph} (h : Step r G H) : ∃ K ∈ succs r G, Iso H K := by
  classical
  obtain ⟨C, m, hs⟩ := h
  obtain ⟨c, R, hc, hR, hcm⟩ := matchAll_complete (P := r.var) hs.inj r.lhs [] G C (fun x hx => Or.inl hx)
    (fun p hp => by simp at hp) (fun p hp => by simp at hp) hs.src
  obtain ⟨_, _, _, d, o⟩ := matchAll_sound (top G) r.lhs [] G c R nil_inj hc
  have hold : ∀ x, V r.lhs x → c.fn (top G) x = m x ∧ V G (m x) := by
    intro x hx
    obtain ⟨v, hv⟩ := d x hx
    have h1 : m x = v := hcm _ (look_mem hv)
    exact ⟨(Asg.fn_some hv).trans h1.symm, (V_perm hs.src).2 (V_append.2 (Or.inr (V_map.2 ⟨x, hx, rfl⟩)))⟩
  have hnew : ∀ x, ¬ V r.lhs x → c.fn (top G) x = top G + x := by
    intro x hx
    apply Asg.fn_none
    cases h : look c x with
    | none => rfl
    | some v =>
      rcases o x v h with h | h
      · simp [look] at h
      · exact absurd h hx
  refine ⟨R ++ r.rhs.map (ren (c.fn (top G))), List.mem_map.2 ⟨(c, R), hc, rfl⟩, ?_⟩
  -- old vertices keep their names, created ones are renamed
  let g : Nat → Nat := fun v => if h : ∃ x, r.fresh x ∧ m x = v then top G + Classical.choose h else v
  have g_old : ∀ v, V G v → g v = v := by
    intro v hv
    have : ¬ ∃ x, r.fresh x ∧ m x = v := by
      rintro ⟨x, hx, rfl⟩; exact hs.new x hx hv
    simp only [g, this, dite_eq_right, not_false_iff]
  have g_new : ∀ x, r.fresh x → g (m x) = top G + x := by
    intro x hx
    have h : ∃ y, r.fresh y ∧ m y = m x := ⟨x, hx, rfl⟩
    simp only [g, h, dite_eq_left]
    have h1 := Classical.choose_spec h
    have : Classical.choose h = x := hs.inj _ _ (Or.inr h1.1.1) (Or.inr hx.1) h1.2
    rw [this]
  have hVH : ∀ v, V H v → V G v ∨ ∃ x, r.fresh x ∧ m x = v := by
    intro v hv
    rcases V_append.1 ((V_perm hs.tgt).1 hv) with h | h
    · exact Or.inl ((V_perm hs.src).2 (V_append.2 (Or.inl h)))
    · obtain ⟨x, hx, rfl⟩ := V_map.1 h
      by_cases hl : V r.lhs x
      · exact Or.inl (hold x hl).2
      · exact Or.inr ⟨x, ⟨hx, hl⟩, rfl⟩
  refine ⟨g, ?_, ?_⟩
  · intro u v hu hv huv
    rcases hVH u hu with hu | ⟨x, hx, rfl⟩ <;> rcases hVH v hv with hv | ⟨y, hy, rfl⟩
    · rw [g_old u hu, g_old v hv] at huv; exact huv
    · rw [g_old u hu, g_new y hy] at huv; have := lt_top hu; omega
    · rw [g_new x hx, g_old v hv] at huv; have := lt_top hv; omega
    · rw [g_new x hx, g_new y hy] at huv
      have : x = y := by omega
      rw [this]
  · have h1 : (H.map (ren g)).Perm ((C ++ r.rhs.map (ren m)).map (ren g)) := hs.tgt.map _
    refine h1.trans ?_
    rw [List.map_append, map_ren_ren]
    have hC : C.map (ren g) = C := map_ren_id (fun v hv => g_old v ((V_perm hs.src).2 (V_append.2 (Or.inl hv))))
    have hRm : r.rhs.map (ren (fun x => g (m x))) = r.rhs.map (ren (c.fn (top G))) := by
      apply map_ren_congr
      intro x hx
      by_cases hl : V r.lhs x
      · rw [(hold x hl).1, g_old _ (hold x hl).2]
      · rw [hnew x hl, g_new x ⟨hx, hl⟩]
    rw [hC, hRm]
    exact hR.symm.append_right _

/-! ### certificates of failure -/

/-- Pigeonhole: pairwise non-isomorphic graphs cannot be mapped injectively into a shorter list. -/
theorem pigeonhole {α β : Type} (Q : α → β → Prop) (S : α → α → Prop) :
    ∀ (N : List β) (A : List α), A.Pairwise (fun a b => ¬ S a b) →
      (∀ a ∈ A, ∃ n ∈ N, Q a n) → (∀ a ∈ A, ∀ b ∈ A, ∀ n, Q a n → Q b n → S a b) → A.length ≤ N.length := by
  classical
  intro N
  induction N with
  | nil =>
    intro A _ h _
    cases A with
    | nil => exact Nat.le_refl _
    | cons a A => obtain ⟨n, hn, _⟩ := h a List.mem_cons_self; simp at hn
  | cons n N ih =>
    intro A hA h hS
    -- remove the (at most one) element related to `n`
    have h1 : ∀ B : List α, B.Pairwise (fun a b => ¬ S a b) → (∀ a ∈ B, ∀ b ∈ B, ∀ n, Q a n → Q b n → S a b) →
        B.length ≤ (B.filter (fun a => decide (¬ Q a n))).length + 1 := by
      intro B hB hSB
      induction B with
      | nil => simp
      | cons b B ihB =>
        rw [List.pairwise_cons] at hB
        by_cases hb : Q b n
        · have hrest : B.filter (fun a => decide (¬ Q a n)) = B := by
            rw [List.filter_eq_self]
            intro a ha
            have : ¬ Q a n := fun hq => hB.1 a ha (hSB b List.mem_cons_self a (List.mem_cons_of_mem _ ha) n hb hq)
            simpa using this
          rw [List.filter_cons_of_neg (by simpa using hb), hrest]
          simp
        · rw [List.filter_cons_of_pos (by simpa using hb)]
          have := ihB hB.2 (fun a ha c hc => hSB a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc))
          simp only [List.length_cons]; omega
    have h2 := ih (A.filter (fun a => decide (¬ Q a n))) (hA.filter _) (by
      intro a ha
      have ha' := List.mem_filter.1 ha
      obtain ⟨k, hk, hQ⟩ := h a ha'.1
      rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd hQ (by simpa using ha'.2)
      · exact ⟨k, hk, hQ⟩)
      (fun a ha b hb => hS a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1)
    have h3 := h1 A hA hS
    simp only [List.length_cons]; omega

/-- `failCert r A N`: the graphs in `A` are pairwise non-isomorphic, the rule applies to each, every
    successor of each is isomorphic to a member of `N`, and `N` is shorter than `A`. -/
def failCert (r : Rule) (A N : List Graph) : Bool :=
  decide (N.length < A.length) &&
  decide (A.Pairwise (fun G H => ¬ isoB G H = true)) &&
  A.all (fun G => !(succs r G).isEmpty && (succs r G).all (fun K => N.any (fun K' => isoB K K')))

theorem no_reversible_scheduler {r : Rule} {A N : List Graph} (h : failCert r A N = true) :
    ¬ ∃ s : Scheduler r, s.Reversible := by
  rintro ⟨s, hs⟩
  simp only [failCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hlen, hpair⟩, hsucc⟩ := h
  have hact : ∀ G ∈ A, Active r G := by
    intro G hG
    have h1 := (hsucc G hG).1
    cases hK : succs r G with
    | nil => rw [hK] at h1; simp at h1
    | cons K Ks => exact ⟨K, succs_sound (by rw [hK]; exact List.mem_cons_self)⟩
  have := pigeonhole (fun G K => Iso (s.next G) K) Iso N A
    (hpair.imp (fun h hi => h (isoB_iff.2 hi)))
    (by
      intro G hG
      obtain ⟨K, hK, hi⟩ := succs_complete (s.step G (hact G hG))
      obtain ⟨K', hK', hi'⟩ := (hsucc G hG).2 K hK
      exact ⟨K', hK', hi.trans (isoB_iff.1 hi')⟩)
    (by
      intro G hG G' hG' K h1 h2
      exact hs G G' (hact G hG) (hact G' hG') (h1.trans h2.symm))
  omega

/-! ### the splice collision, as a first test -/

/-- the splice rule  `a→a, b→c  ⟹  a→b, c→a` -/
def splice : Rule := ⟨[(0,0),(1,2)], [(0,1),(2,0)]⟩

theorem splice_collision :
    failCert splice [[(0,0),(1,2),(1,3)], [(0,0),(1,2),(3,2)]] [[(0,1),(1,2),(2,3)]] = true := by decide

theorem splice_not_reversible : ¬ ∃ s : Scheduler splice, s.Reversible :=
  no_reversible_scheduler splice_collision

end Sched
