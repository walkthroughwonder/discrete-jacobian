/-
  Sched/Frame.lean -- graphs with named vertices.

  The graphs of the mirror have three kinds of vertices: the points of the cells, and in the frame one hub for every tuple of
  points and the inner vertices of the links.  A link is a path from the hub of a tuple to one of its points (Sched/Links.lean).

  `cg` turns a graph with named vertices into a graph on the natural numbers.  `iso_of_move` and `move_of_iso` translate between
  isomorphisms and maps of the names.
-/
import Sched.Signs
namespace Sched.Mirror

/-! ### names of vertices -/

inductive Vx where
  | pt (i x : Nat)
  | hub (t : List (Nat × Nat))
  | lk (t : List (Nat × Nat)) (j s : Nat)
deriving DecidableEq

def encT : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => pr (pr p.1 p.2) (encT l) + 1

theorem encT_inj : ∀ {l l' : List (Nat × Nat)}, encT l = encT l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encT] at h
  | _ :: _, [], h => by simp [encT] at h
  | p :: l, q :: l', h => by
    have h1 := pr_inj (Nat.succ.inj h)
    have h2 := pr_inj h1.1
    rw [encT_inj h1.2, show p = q from Prod.ext h2.1 h2.2]

def code : Vx → Nat
  | .pt i x => 3 * pr i x
  | .hub t => 3 * encT t + 1
  | .lk t j s => 3 * pr (encT t) (pr j s) + 2

theorem code_inj : ∀ {a b : Vx}, code a = code b → a = b := by
  intro a b h
  cases a with
  | pt i x =>
    cases b with
    | pt i' x' => simp only [code] at h; obtain ⟨h1, h2⟩ := pr_inj (show pr i x = pr i' x' by omega); rw [h1, h2]
    | hub t' => simp only [code] at h; omega
    | lk t' j' s' => simp only [code] at h; omega
  | hub t =>
    cases b with
    | pt i' x' => simp only [code] at h; omega
    | hub t' => simp only [code] at h; rw [encT_inj (show encT t = encT t' by omega)]
    | lk t' j' s' => simp only [code] at h; omega
  | lk t j s =>
    cases b with
    | pt i' x' => simp only [code] at h; omega
    | hub t' => simp only [code] at h; omega
    | lk t' j' s' =>
      simp only [code] at h
      obtain ⟨h1, h2⟩ := pr_inj (show pr (encT t) (pr j s) = pr (encT t') (pr j' s') by omega)
      obtain ⟨h3, h4⟩ := pr_inj h2
      rw [encT_inj h1, h3, h4]

noncomputable def dec (n : Nat) : Vx := by
  classical exact if h : ∃ v, code v = n then Classical.choose h else .pt 0 0

theorem dec_code (v : Vx) : dec (code v) = v := by
  have h : ∃ u, code u = code v := ⟨v, rfl⟩
  simp only [dec, h, dite_true]
  exact code_inj (Classical.choose_spec h)

/-! ### graphs with named vertices -/

abbrev GV := List (Vx × Vx)
def mv (f : Vx → Vx) (e : Vx × Vx) : Vx × Vx := (f e.1, f e.2)
def cg (G : GV) : Graph := G.map fun e => (code e.1, code e.2)
def VV (G : GV) (v : Vx) : Prop := ∃ e ∈ G, e.1 = v ∨ e.2 = v

theorem count_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} {P : α → Prop}
    (hf : ∀ a b, P a → P b → f a = f b → a = b) {a : α} (ha : P a) : ∀ {l : List α}, (∀ b ∈ l, P b) → (l.map f).count (f a) = l.count a
  | [], _ => rfl
  | b :: l, h => by
    rw [List.map_cons, List.count_cons, List.count_cons, count_map_inj hf ha (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    congr 1
    by_cases hb : b = a
    · subst hb; simp
    · have : f b ≠ f a := fun h' => hb (hf _ _ (h b List.mem_cons_self) ha h')
      simp [hb, this]

theorem c2_inj {a b : Vx × Vx} (h : ((code a.1, code a.2) : Edge) = (code b.1, code b.2)) : a = b :=
  Prod.ext (code_inj (congrArg Prod.fst h)) (code_inj (congrArg Prod.snd h))

theorem count_cg (G : GV) (a b : Vx) : (cg G).count (code a, code b) = G.count (a, b) :=
  count_map_inj (f := fun e : Vx × Vx => ((code e.1, code e.2) : Edge)) (P := fun _ => True) (a := (a, b))
    (fun _ _ _ _ h => c2_inj h) trivial (fun _ _ => trivial)

theorem cg_append (G H : GV) : cg (G ++ H) = cg G ++ cg H := List.map_append

theorem cg_perm {G H : GV} (h : G.Perm H) : (cg G).Perm (cg H) := h.map _

theorem perm_of_cg {G H : GV} (h : (cg G).Perm (cg H)) : G.Perm H := by
  rw [List.perm_iff_count]
  rintro ⟨a, b⟩
  rw [← count_cg, ← count_cg]; exact h.count_eq _

theorem V_cg {G : GV} {n : Nat} : V (cg G) n ↔ ∃ v, VV G v ∧ code v = n := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    rcases h with h | h
    · exact ⟨d.1, ⟨d, hd, Or.inl rfl⟩, h⟩
    · exact ⟨d.2, ⟨d, hd, Or.inr rfl⟩, h⟩
  · rintro ⟨v, ⟨d, hd, h⟩, rfl⟩
    refine ⟨(code d.1, code d.2), List.mem_map.2 ⟨d, hd, rfl⟩, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- a renaming of named vertices is an isomorphism -/
theorem iso_of_move {G H : GV} {f : Vx → Vx} (hf : ∀ a b, VV G a → VV G b → f a = f b → a = b)
    (h : (G.map (mv f)).Perm H) : Iso (cg G) (cg H) := by
  refine ⟨fun n => code (f (dec n)), ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨a, ha, rfl⟩ := V_cg.1 hx
    obtain ⟨b, hb, rfl⟩ := V_cg.1 hy
    simp only [dec_code] at hxy
    rw [hf a b ha hb (code_inj hxy)]
  · have : (cg G).map (ren fun n => code (f (dec n))) = cg (G.map (mv f)) := by
      simp only [cg, List.map_map]
      apply List.map_congr_left
      intro e _
      simp [ren, mv, dec_code]
    rw [this]; exact cg_perm h

/-- and every isomorphism is of this form -/
theorem move_of_iso {G H : GV} (h : Iso (cg G) (cg H)) :
    ∃ f : Vx → Vx, (∀ a b, VV G a → VV G b → f a = f b → a = b) ∧ (G.map (mv f)).Perm H := by
  obtain ⟨φ, hφ, hp⟩ := h
  have hv : ∀ a, VV G a → code (dec (φ (code a))) = φ (code a) := by
    intro a ha
    have h1 : V (cg H) (φ (code a)) := (V_perm hp).1 (V_map.2 ⟨code a, V_cg.2 ⟨a, ha, rfl⟩, rfl⟩)
    obtain ⟨c, _, hc⟩ := V_cg.1 h1
    rw [← hc, dec_code]
  refine ⟨fun a => dec (φ (code a)), ?_, ?_⟩
  · intro a b ha hb hab
    have h1 := congrArg code hab
    rw [hv a ha, hv b hb] at h1
    exact code_inj (hφ _ _ (V_cg.2 ⟨a, ha, rfl⟩) (V_cg.2 ⟨b, hb, rfl⟩) h1)
  · apply perm_of_cg
    have : cg (G.map (mv fun a => dec (φ (code a)))) = (cg G).map (ren φ) := by
      simp only [cg, List.map_map]
      apply List.map_congr_left
      intro e he
      simp only [Function.comp, ren, mv]
      rw [hv _ ⟨e, he, Or.inl rfl⟩, hv _ ⟨e, he, Or.inr rfl⟩]
    rw [this]; exact hp

/-- numbers of parallel edges are preserved -/
theorem count_move {G H : GV} {f : Vx → Vx} (hf : ∀ a b, VV G a → VV G b → f a = f b → a = b) (h : (G.map (mv f)).Perm H)
    {a b : Vx} (ha : VV G a) (hb : VV G b) : H.count (f a, f b) = G.count (a, b) := by
  rw [← h.count_eq]
  refine count_map_inj (f := mv f) (P := fun e : Vx × Vx => VV G e.1 ∧ VV G e.2) (a := (a, b)) ?_ ⟨ha, hb⟩ ?_
  · intro x y hx hy hxy
    exact Prod.ext (hf _ _ hx.1 hy.1 (congrArg Prod.fst hxy)) (hf _ _ hx.2 hy.2 (congrArg Prod.snd hxy))
  · intro e he; exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩

/-- an edge that can occur in one block only -/
theorem count_flatMap_unique {α β : Type} [BEq β] [LawfulBEq β] {f : α → List β} {b : β} {a₀ : α} :
    ∀ {l : List α}, l.Nodup → a₀ ∈ l → (∀ a ∈ l, a ≠ a₀ → b ∉ f a) → (l.flatMap f).count b = (f a₀).count b
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: l, hn, h, hb => by
    rw [List.flatMap_cons, List.count_append]
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    by_cases ha : a = a₀
    · subst ha
      have : (l.flatMap f).count b = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.1 hm
        exact hb c (List.mem_cons_of_mem _ hc) (fun h' => h1 (h' ▸ hc)) hbc
      omega
    · have h3 : (f a).count b = 0 := List.count_eq_zero.2 (hb a List.mem_cons_self ha)
      have h4 := count_flatMap_unique h2 ((List.mem_cons.1 h).resolve_left (fun h' => ha h'.symm))
        (fun c hc => hb c (List.mem_cons_of_mem _ hc))
      omega

end Sched.Mirror
