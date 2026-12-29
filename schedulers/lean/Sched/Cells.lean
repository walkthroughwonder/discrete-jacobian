/-
  Sched/Cells.lean -- cells that carry all graphs with `n` edges on a set of vertices, the action of the permutations of
  the vertices on them, and the tuples of the frame that keep the sign.
-/
import Sched.Links
namespace Sched.Mirror

/-! ### finite lists -/

theorem exists_nodup {α : Type} (p : α → Prop) : ∀ U : List α, ∃ W : List α, W.Nodup ∧ ∀ t, t ∈ W ↔ t ∈ U ∧ p t
  | [] => ⟨[], List.nodup_nil, fun t => by simp⟩
  | u :: U => by
    classical
    obtain ⟨W, hn, hW⟩ := exists_nodup p U
    by_cases h : p u ∧ u ∉ W
    · refine ⟨u :: W, List.nodup_cons.2 ⟨h.2, hn⟩, fun t => ?_⟩
      rw [List.mem_cons, List.mem_cons, hW]
      constructor
      · rintro (rfl | h1)
        · exact ⟨Or.inl rfl, h.1⟩
        · exact ⟨Or.inr h1.1, h1.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · refine ⟨W, hn, fun t => ?_⟩
      rw [List.mem_cons, hW]
      constructor
      · rintro h1; exact ⟨Or.inr h1.1, h1.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · have : t ∈ W := Classical.byContradiction fun h3 => h ⟨h2, h3⟩
          exact (hW t).1 this
        · exact ⟨h1, h2⟩

/-- a list of graphs can be extended to a list without repetitions (up to order) that covers a finite list -/
theorem extend_list (base : List Graph) (hb : base.Pairwise fun G H => ¬ G.Perm H) : ∀ U : List Graph,
    ∃ X : List Graph, (base ++ X).Pairwise (fun G H => ¬ G.Perm H) ∧ (∀ G ∈ X, G ∈ U) ∧ ∀ G ∈ U, ∃ P ∈ base ++ X, G.Perm P
  | [] => ⟨[], by simpa using hb, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | u :: U => by
    classical
    obtain ⟨X, h1, h2, h3⟩ := extend_list base hb U
    by_cases h : ∃ P ∈ base ++ X, u.Perm P
    · refine ⟨X, h1, fun G hG => List.mem_cons_of_mem _ (h2 G hG), fun G hG => ?_⟩
      rcases List.mem_cons.1 hG with rfl | hG
      · exact h
      · exact h3 G hG
    · refine ⟨X ++ [u], ?_, ?_, ?_⟩
      · rw [← List.append_assoc, List.pairwise_append]
        refine ⟨h1, List.pairwise_singleton _ _, fun G hG H hH hp => ?_⟩
        rw [List.mem_singleton] at hH; subst hH
        exact h ⟨G, hG, hp.symm⟩
      · intro G hG
        rcases List.mem_append.1 hG with hG | hG
        · exact List.mem_cons_of_mem _ (h2 G hG)
        · rw [List.mem_singleton] at hG; subst hG; exact List.mem_cons_self
      · intro G hG
        rcases List.mem_cons.1 hG with rfl | hG
        · exact ⟨G, by simp, List.Perm.refl _⟩
        · obtain ⟨P, hP, hp⟩ := h3 G hG
          exact ⟨P, by rw [← List.append_assoc]; exact List.mem_append.2 (Or.inl hP), hp⟩

/-! ### the cells -/

/-- `G` has `n` edges and its vertices are in `vs` -/
def On (vs : List Nat) (n : Nat) (G : Graph) : Prop := G.length = n ∧ ∀ e ∈ G, e.1 ∈ vs ∧ e.2 ∈ vs

/-- a numbering of all graphs with `n` edges on `vs` -/
structure Cells where
  vs : List Nat
  n : Nat
  M : Nat
  P : Nat → Graph
  nd : vs.Nodup
  two : 2 ≤ M
  on : ∀ i, i < M → On vs n (P i)
  cov : ∀ G, On vs n G → ∃ i, i < M ∧ G.Perm (P i)
  dis : ∀ i j, i < M → j < M → (P i).Perm (P j) → i = j

/-- the numbering can begin with two given graphs -/
theorem exists_cells {vs : List Nat} {n : Nat} {L R : Graph} (nd : vs.Nodup) (hL : On vs n L) (hR : On vs n R) (hne : ¬ L.Perm R) :
    ∃ c : Cells, c.vs = vs ∧ c.n = n ∧ c.P 0 = L ∧ c.P 1 = R := by
  let E : List Edge := vs.flatMap fun a => vs.map fun b => (a, b)
  obtain ⟨X, h1, h2, h3⟩ := extend_list [L, R] (by simp [hne]) (((edgeLists E n).filter fun G => decide (G.length = n ∧ ∀ e ∈ G, e.1 ∈ vs ∧ e.2 ∈ vs)))
  have hon : ∀ G ∈ [L, R] ++ X, On vs n G := by
    intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl
      · exact hL
      · exact hR
    · have h4 := (List.mem_filter.1 (h2 G hG)).2
      rw [decide_eq_true_eq] at h4; exact h4
  have hget : ∀ i (hi : i < ([L, R] ++ X).length), ([L, R] ++ X).getD i [] = ([L, R] ++ X)[i] := by
    intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  refine ⟨⟨vs, n, ([L, R] ++ X).length, fun i => ([L, R] ++ X).getD i [], nd, by simp, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro i hi
    simp only [hget i hi]; exact hon _ (List.getElem_mem hi)
  · intro G hG
    have hE : G ∈ (edgeLists E n).filter fun G => decide (G.length = n ∧ ∀ e ∈ G, e.1 ∈ vs ∧ e.2 ∈ vs) := by
      refine List.mem_filter.2 ⟨?_, decide_eq_true hG⟩
      have := mem_edgeLists (E := E) (G := G) (fun e he => List.mem_flatMap.2 ⟨e.1, (hG.2 e he).1, List.mem_map.2 ⟨e.2, (hG.2 e he).2, rfl⟩⟩)
      rw [hG.1] at this; exact this
    obtain ⟨Q, hQ, hp⟩ := h3 G hE
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hQ
    exact ⟨i, hi, by simp only [hget i hi]; exact hp⟩
  · intro i j hi hj hp
    simp only [hget i hi, hget j hj] at hp
    rw [List.pairwise_iff_getElem] at h1
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hp (h1 i j hi hj h)
    · exact h
    · exact absurd hp.symm (h1 j i hj hi h)

namespace Cells
variable (c : Cells)

/-- `g` permutes the vertices -/
def PV (g : Nat → Nat) : Prop := (∀ x ∈ c.vs, g x ∈ c.vs) ∧ ∀ x ∈ c.vs, ∀ y ∈ c.vs, g x = g y → x = y

theorem PV.comp {c : Cells} {g k : Nat → Nat} (hg : c.PV g) (hk : c.PV k) : c.PV fun x => g (k x) :=
  ⟨fun x hx => hg.1 _ (hk.1 x hx), fun x hx y hy h => hk.2 x hx y hy (hg.2 _ (hk.1 x hx) _ (hk.1 y hy) h)⟩

theorem PV.id (c : Cells) : c.PV fun x => x := ⟨fun _ h => h, fun _ _ _ _ h => h⟩

theorem mem_vs {G : Graph} (hG : On c.vs c.n G) : ∀ x, V G x → x ∈ c.vs := by
  rintro x ⟨e, he, rfl | rfl⟩
  · exact (hG.2 e he).1
  · exact (hG.2 e he).2

theorem on_map {g : Nat → Nat} (hg : c.PV g) {G : Graph} (hG : On c.vs c.n G) : On c.vs c.n (G.map (ren g)) := by
  refine ⟨by rw [List.length_map, hG.1], fun e he => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  exact ⟨hg.1 _ (hG.2 d hd).1, hg.1 _ (hG.2 d hd).2⟩

/-- the number of the graph that `g` makes of graph number `i` -/
noncomputable def act (g : Nat → Nat) (i : Nat) : Nat := by
  classical exact if h : ∃ k, k < c.M ∧ ((c.P i).map (ren g)).Perm (c.P k) then Classical.choose h else 0

theorem act_spec {g : Nat → Nat} (hg : c.PV g) {i : Nat} (hi : i < c.M) :
    c.act g i < c.M ∧ ((c.P i).map (ren g)).Perm (c.P (c.act g i)) := by
  have h := c.cov _ (c.on_map hg (c.on i hi))
  simp only [act, h, dite_true]
  exact Classical.choose_spec h

theorem act_eq {g : Nat → Nat} (hg : c.PV g) {i k : Nat} (hi : i < c.M) (hk : k < c.M) (h : ((c.P i).map (ren g)).Perm (c.P k)) :
    c.act g i = k := by
  have h1 := c.act_spec hg hi
  exact c.dis _ _ h1.1 hk (h1.2.symm.trans h)

theorem act_perm {g : Nat → Nat} (hg : c.PV g) : PermOn c.M (c.act g) := by
  refine ⟨fun i hi => (c.act_spec hg hi).1, fun i j hi hj h => ?_⟩
  have h1 := (c.act_spec hg hi).2
  have h2 := (c.act_spec hg hj).2
  rw [h] at h1
  refine c.dis i j hi hj (perm_of_map (f := g) ?_ (h1.trans h2.symm))
  intro x y hx hy hxy
  have hv : ∀ z, V (c.P i ++ c.P j) z → z ∈ c.vs := by
    intro z hz
    rcases V_append.1 hz with hz | hz
    · exact c.mem_vs (c.on i hi) z hz
    · exact c.mem_vs (c.on j hj) z hz
  exact hg.2 x (hv x hx) y (hv y hy) hxy

theorem act_comp {g k : Nat → Nat} (hg : c.PV g) (hk : c.PV k) {i : Nat} (hi : i < c.M) :
    c.act (fun x => g (k x)) i = c.act g (c.act k i) := by
  have h1 := c.act_spec hk hi
  have h2 := c.act_spec hg h1.1
  refine c.act_eq (hg.comp hk) hi h2.1 ?_
  rw [← map_ren_ren]
  exact (h1.2.map _).trans h2.2

theorem act_id {i : Nat} (hi : i < c.M) : c.act (fun x => x) i = i :=
  c.act_eq (PV.id c) hi hi (by rw [map_ren_id (fun _ _ => rfl)])

/-! ### the tuples -/

/-- all points -/
def om : Tuple := (List.range c.M).flatMap fun i => c.vs.map fun x => (i, x)

theorem mem_om {p : Nat × Nat} : p ∈ c.om ↔ p.1 < c.M ∧ p.2 ∈ c.vs := by
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact ⟨List.mem_range.1 hi, hx⟩
  · rintro ⟨h1, h2⟩
    exact List.mem_flatMap.2 ⟨p.1, List.mem_range.2 h1, List.mem_map.2 ⟨p.2, h2, rfl⟩⟩

/-- the pairs of a permutation of the cells and a permutation of the vertices with the same sign -/
def K (π g : Nat → Nat) : Prop := PermOn c.M π ∧ c.PV g ∧ par c.M π = par c.M (c.act g)

def hp (π g : Nat → Nat) (p : Nat × Nat) : Nat × Nat := (π p.1, g p.2)

theorem K.comp {c : Cells} {π g ρ k : Nat → Nat} (h : c.K π g) (h' : c.K ρ k) : c.K (fun i => π (ρ i)) (fun x => g (k x)) := by
  refine ⟨h.1.comp h'.1, h.2.1.comp h'.2.1, ?_⟩
  rw [par_comp h.1 h'.1, par_congr (fun i hi => c.act_comp h.2.1 h'.2.1 hi), par_comp (c.act_perm h.2.1) (c.act_perm h'.2.1),
    h.2.2, h'.2.2]

theorem K.id (c : Cells) : c.K (fun i => i) (fun x => x) :=
  ⟨⟨fun _ h => h, fun _ _ _ _ h => h⟩, PV.id c, (par_congr fun _ hi => (c.act_id hi).symm)⟩

/-- the list of all tuples `(k p)`, where `p` runs through the points, for `k` in `K` -/
theorem exists_tuples : ∃ W : List Tuple, W.Nodup ∧ ∀ t, t ∈ W ↔ ∃ π g, c.K π g ∧ t = c.om.map (hp π g) := by
  obtain ⟨W, hn, hW⟩ := exists_nodup (fun t : Tuple => ∃ π g, c.K π g ∧ t = c.om.map (hp π g)) (edgeLists c.om c.om.length)
  refine ⟨W, hn, fun t => ?_⟩
  rw [hW]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨π, g, hk, rfl⟩ := h
  have := mem_edgeLists (E := c.om) (G := c.om.map (hp π g)) (fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact c.mem_om.2 ⟨hk.1.1 _ (c.mem_om.1 hp).1, hk.2.1.1 _ (c.mem_om.1 hp).2⟩)
  rw [List.length_map] at this; exact this

theorem hp_inj {π g : Nat → Nat} (h : c.K π g) {p q : Nat × Nat} (h1 : p ∈ c.om) (h2 : q ∈ c.om) (he : hp π g p = hp π g q) : p = q := by
  have a := c.mem_om.1 h1
  have b := c.mem_om.1 h2
  exact Prod.ext (h.1.2 _ _ a.1 b.1 (congrArg Prod.fst he)) (h.2.1.2 _ a.2 _ b.2 (congrArg Prod.snd he))

theorem map_inj_on {α β : Type} {f : α → β} : ∀ {l l' : List α}, (∀ a ∈ l, ∀ b ∈ l', f a = f b → a = b) → l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', hf, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a List.mem_cons_self b List.mem_cons_self h.1,
      map_inj_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h.2]

/-- the tuples are permuted by every element of `K` -/
theorem tuples_perm {W : List Tuple} (hn : W.Nodup) (hW : ∀ t, t ∈ W ↔ ∃ π g, c.K π g ∧ t = c.om.map (hp π g)) {π g : Nat → Nat}
    (h : c.K π g) : (W.map (List.map (hp π g))).Perm W := by
  have hin : ∀ t ∈ W, ∀ p ∈ t, p ∈ c.om := by
    intro t ht p hp'
    obtain ⟨ρ, k, hk, rfl⟩ := (hW t).1 ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    exact c.mem_om.2 ⟨hk.1.1 _ (c.mem_om.1 hq).1, hk.2.1.1 _ (c.mem_om.1 hq).2⟩
  apply nodup_map_perm hn
  · intro s hs t ht he
    exact map_inj_on (fun a ha b hb => c.hp_inj h (hin s hs a ha) (hin t ht b hb)) he
  · intro t ht
    obtain ⟨ρ, k, hk, rfl⟩ := (hW t).1 ht
    refine (hW _).2 ⟨_, _, h.comp hk, ?_⟩
    rw [List.map_map]; rfl

end Cells
end Sched.Mirror
