/-
  Sched/Cancel.lean -- cancellation: if adding isomorphic separate pieces to two finite graphs gives
  isomorphic graphs, the two graphs were isomorphic.  (Follow a vertex through the isomorphism; each
  time it lands in the added piece, jump back to the piece on the other side and continue.)
-/
import Sched.Search
import Sched.Every
namespace Sched

/-- A sub-multiset with at least as many elements is everything. -/
theorem perm_of_count_le {α : Type} [BEq α] [LawfulBEq α] : ∀ (A B : List α), (∀ e, A.count e ≤ B.count e) →
    B.length ≤ A.length → A.Perm B
  | [], B, _, h => by
    have : B = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    rw [this]
  | a :: A, B, hc, h => by
    have ha : a ∈ B := by
      have := hc a
      rw [List.count_cons_self] at this
      exact List.count_pos_iff.1 (by omega)
    have hB := List.perm_cons_erase ha
    refine List.Perm.trans (List.Perm.cons a (perm_of_count_le A (B.erase a) ?_ ?_)) hB.symm
    · intro e
      have h1 := hc e
      rw [hB.count_eq, List.count_cons, List.count_cons] at h1
      omega
    · have := hB.length_eq
      simp only [List.length_cons] at this h; omega

section
variable {S1 S2 N1 N2 : Graph} {f g : Nat → Nat}

/-- `i`-fold iteration of "jump back, then map". -/
def itn (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | i + 1, a => f (g (itn f g i a))

theorem itn_shift (f g : Nat → Nat) (a : Nat) : ∀ i, itn f g i (f (g a)) = itn f g (i + 1) a
  | 0 => rfl
  | i + 1 => by
    show f (g (itn f g i (f (g a)))) = f (g (itn f g (i + 1) a))
    rw [itn_shift f g a i]

/-- Continue until the vertex is outside `N2`, at most `k` times. -/
def out (N2 : Graph) (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => if (verts N2).contains a then out N2 f g k (f (g a)) else a

theorem contains_verts {G : Graph} {v : Nat} : (verts G).contains v = true ↔ V G v := by
  rw [List.contains_iff_mem, mem_verts]

theorem out_stop {N2 : Graph} (f g : Nat → Nat) (k : Nat) {a : Nat} (h : ¬ V N2 a) : out N2 f g k a = a := by
  cases k with
  | zero => rfl
  | succ k =>
    show (if (verts N2).contains a = true then _ else _) = _
    rw [ite_eq_right (fun hc => h (contains_verts.1 hc))]

theorem out_eq_itn (N2 : Graph) (f g : Nat → Nat) : ∀ (k a : Nat), ∃ i, i ≤ k ∧
    out N2 f g k a = itn f g i a ∧ (∀ j, j < i → V N2 (itn f g j a)) ∧ (V N2 (out N2 f g k a) → i = k)
  | 0, a => ⟨0, Nat.le_refl _, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, a => by
    by_cases h : V N2 a
    · obtain ⟨i, hi, he, hj, hk⟩ := out_eq_itn N2 f g k (f (g a))
      have hout : out N2 f g (k + 1) a = out N2 f g k (f (g a)) := by
        simp only [out, contains_verts.2 h, ite_true]
      refine ⟨i + 1, by omega, ?_, ?_, ?_⟩
      · rw [hout, he, itn_shift]
      · intro j hj'
        cases j with
        | zero => exact h
        | succ j => rw [← itn_shift]; exact hj j (by omega)
      · intro hv; rw [hout] at hv; rw [hk hv]
    · refine ⟨0, by omega, out_stop f g _ h, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      intro hv
      rw [out_stop f g _ h] at hv
      exact absurd hv h

variable (hf : InjOn f (V (S1 ++ N1))) (hp : ((S1 ++ N1).map (ren f)).Perm (S2 ++ N2))
  (hg : InjOn g (V N2)) (hq : (N2.map (ren g)).Perm N1)
  (d1 : ∀ v, V N1 v → ¬ V S1 v) (d2 : ∀ v, V N2 v → ¬ V S2 v)

include hq in
theorem g_N1 {a : Nat} (h : V N2 a) : V N1 (g a) := (V_perm hq).1 (V_map.2 ⟨a, h, rfl⟩)

include hf hg hq in
theorem itn_cancel {a b : Nat} : ∀ (i l : Nat), i ≤ l → itn f g i a = itn f g l b →
    (∀ j, j < i → V N2 (itn f g j a)) → (∀ j, j < l → V N2 (itn f g j b)) → a = itn f g (l - i) b
  | 0, l, _, h, _, _ => by simpa [itn] using h
  | i + 1, 0, hl, _, _, _ => by omega
  | i + 1, l + 1, hl, h, ha, hb => by
    have h1 := ha i (Nat.lt_succ_self i)
    have h2 := hb l (Nat.lt_succ_self l)
    have h3 : g (itn f g i a) = g (itn f g l b) :=
      hf _ _ (V_append.2 (Or.inr (g_N1 hq h1))) (V_append.2 (Or.inr (g_N1 hq h2))) h
    have h4 := hg _ _ h1 h2 h3
    have := itn_cancel i l (by omega) h4 (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    rw [this]; congr 1; omega

include hf hg hq d1 in
/-- A vertex of `S1` leaves the piece after finitely many jumps. -/
theorem out_not_N2 {v : Nat} (hv : V S1 v) : ¬ V N2 (out N2 f g ((verts N2).length + 1) (f v)) := by
  intro h
  obtain ⟨i, _, he, hj, hk⟩ := out_eq_itn N2 f g ((verts N2).length + 1) (f v)
  have hi := hk h
  have hall : ∀ j, j ≤ i → V N2 (itn f g j (f v)) := by
    intro j hj'
    rcases Nat.lt_or_eq_of_le hj' with hj' | rfl
    · exact hj j hj'
    · rw [← he]; exact h
  -- the iterates are pairwise different
  have hne : ∀ a b, a < b → b ≤ i → itn f g a (f v) ≠ itn f g b (f v) := by
    intro a b hab hbi heq
    have := itn_cancel hf hg hq a b (by omega) heq (fun j hj => hall j (by omega)) (fun j hj => hall j (by omega))
    obtain ⟨c, hc⟩ : ∃ c, b - a = c + 1 := ⟨b - a - 1, by omega⟩
    rw [hc] at this
    have hN := g_N1 hq (hall c (by omega))
    have hvv : v = g (itn f g c (f v)) := hf _ _ (V_append.2 (Or.inl hv)) (V_append.2 (Or.inr hN)) this
    exact d1 _ hN (hvv ▸ hv)
  have hlen := pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) (verts N2)
    ((List.range (i + 1)).map (fun j => itn f g j (f v)))
    (by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp_of_mem (fun {a b} _ hb hab => hne a b hab (by have := List.mem_range.1 hb; omega)))
    (by
      intro a ha
      obtain ⟨j, hj', rfl⟩ := List.mem_map.1 ha
      exact ⟨_, mem_verts.2 (hall j (by have := List.mem_range.1 hj'; omega)), rfl⟩)
    (fun a _ b _ n h1 h2 => h1.trans h2.symm)
  rw [List.length_map, List.length_range] at hlen
  omega

include hf hp hg hq d1 d2 in
/-- The two ends of an edge jump in step, and multiplicities are kept. -/
theorem out_edge {c : Nat} (hc : 0 < c) : ∀ (k : Nat) (a b : Nat), (S2 ++ N2).count (a, b) = c →
    ¬ V N2 (out N2 f g k a) → S2.count (out N2 f g k a, out N2 f g k b) = c
  | k, a, b, hcount, hk => by
    have hmem : (a, b) ∈ S2 ++ N2 := List.count_pos_iff.1 (by omega)
    by_cases ha : V N2 a
    · cases k with
      | zero => exact absurd ha hk
      | succ k =>
        have hN : (a, b) ∈ N2 := by
          rcases List.mem_append.1 hmem with h | h
          · exact absurd (V_fst h) (d2 a ha)
          · exact h
        have hb : V N2 b := V_snd hN
        have hS0 : S2.count (a, b) = 0 := count_eq_zero_of_not_V (Or.inl (d2 a ha))
        have hcN : N2.count (a, b) = c := by rw [List.count_append, hS0] at hcount; omega
        have h1 : N1.count (ren g (a, b)) = c := by
          rw [← hq.count_eq, count_map_ren hg (a, b) ⟨ha, hb⟩ N2 (fun _ h => h), hcN]
        have h2 : (S1 ++ N1).count (ren g (a, b)) = c := by
          rw [List.count_append, h1, count_eq_zero_of_not_V (G := S1) (Or.inl (d1 _ (g_N1 hq ha)))]; omega
        have h3 : (S2 ++ N2).count (f (g a), f (g b)) = c := by
          have := count_map_ren hf (ren g (a, b)) ⟨V_append.2 (Or.inr (g_N1 hq ha)), V_append.2 (Or.inr (g_N1 hq hb))⟩
            (S1 ++ N1) (fun _ h => h)
          rw [hp.count_eq] at this
          exact this.trans h2
        have e1 : out N2 f g (k + 1) a = out N2 f g k (f (g a)) := by simp only [out, contains_verts.2 ha, ite_true]
        have e2 : out N2 f g (k + 1) b = out N2 f g k (f (g b)) := by simp only [out, contains_verts.2 hb, ite_true]
        rw [e1] at hk ⊢
        rw [e2]
        exact out_edge hc k _ _ h3 hk
    · have hS : (a, b) ∈ S2 := by
        rcases List.mem_append.1 hmem with h | h
        · exact h
        · exact absurd (V_fst h) ha
      have hb : ¬ V N2 b := fun h => d2 b h (V_snd hS)
      have hN0 : N2.count (a, b) = 0 := count_eq_zero_of_not_V (Or.inl ha)
      have hcS : S2.count (a, b) = c := by rw [List.count_append, hN0] at hcount; omega
      rw [out_stop f g k ha, out_stop f g k hb]; exact hcS

end

/-- Cancellation of separate pieces. -/
theorem cancel {S1 S2 N1 N2 : Graph} (hi : Iso (S1 ++ N1) (S2 ++ N2)) (hn : Iso N2 N1)
    (d1 : ∀ v, V N1 v → ¬ V S1 v) (d2 : ∀ v, V N2 v → ¬ V S2 v) : Iso S1 S2 := by
  have hlen : S1.length = S2.length := by
    have h1 := hi.length
    have h2 := hn.length
    simp only [List.length_append] at h1; omega
  obtain ⟨f, hf, hp⟩ := hi
  obtain ⟨g, hg, hq⟩ := hn
  let K := (verts N2).length + 1
  let ψ : Nat → Nat := fun v => out N2 f g K (f v)
  have hψ : InjOn ψ (V S1) := by
    intro u v hu hv huv
    obtain ⟨i, _, he, hj, _⟩ := out_eq_itn N2 f g K (f u)
    obtain ⟨l, _, he', hj', _⟩ := out_eq_itn N2 f g K (f v)
    have heq : itn f g i (f u) = itn f g l (f v) := by rw [← he, ← he']; exact huv
    -- one of the two orbits starts inside the other; both start outside `N1`
    have main : ∀ {x y : Nat} {a b : Nat}, V S1 x → V S1 y → a ≤ b → itn f g a (f x) = itn f g b (f y) →
        (∀ j, j < a → V N2 (itn f g j (f x))) → (∀ j, j < b → V N2 (itn f g j (f y))) → x = y := by
      intro x y a b hx hy hab h hjx hjy
      have h1 := itn_cancel hf hg hq a b hab h hjx hjy
      cases hd : b - a with
      | zero =>
        rw [hd] at h1
        exact hf _ _ (V_append.2 (Or.inl hx)) (V_append.2 (Or.inl hy)) h1
      | succ c =>
        rw [hd] at h1
        have hN := g_N1 hq (hjy c (by omega))
        have : x = g (itn f g c (f y)) := hf _ _ (V_append.2 (Or.inl hx)) (V_append.2 (Or.inr hN)) h1
        exact absurd (this ▸ hx) (d1 _ hN)
    rcases Nat.le_total i l with h | h
    · exact main hu hv h heq hj hj'
    · exact (main hv hu h heq.symm hj' hj).symm
  refine ⟨ψ, hψ, ?_⟩
  -- multiplicities agree on the image, and the numbers of edges are equal
  refine perm_of_count_le _ _ ?_ (by simp [hlen])
  intro e
  by_cases he : e ∈ S1.map (ren ψ)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    have hVd : V S1 d.1 ∧ V S1 d.2 := ⟨V_fst hd, V_snd hd⟩
    rw [count_map_ren hψ d hVd S1 (fun _ h => h)]
    have hpos : 0 < S1.count d := List.count_pos_iff.2 hd
    have h0 : (S1 ++ N1).count d = S1.count d := by
      have hN : ¬ V N1 d.1 := fun h => d1 _ h hVd.1
      rw [List.count_append, count_eq_zero_of_not_V (G := N1) (Or.inl hN)]; omega
    have h1 : (S2 ++ N2).count (f d.1, f d.2) = S1.count d := by
      have := count_map_ren hf d ⟨V_append.2 (Or.inl hVd.1), V_append.2 (Or.inl hVd.2)⟩ (S1 ++ N1) (fun _ h => h)
      rw [hp.count_eq] at this
      exact this.trans h0
    have h2 := out_edge hf hp hg hq d1 d2 hpos K (f d.1) (f d.2) h1 (out_not_N2 hf hg hq d1 hVd.1)
    exact Nat.le_of_eq h2.symm
  · rw [List.count_eq_zero.2 he]; exact Nat.zero_le _

/-- If the rule only adds a separate piece, a graph determines its predecessor. -/
theorem injective_of_onlyAdds {r : Rule} (h : OnlyAdds r) :
    ∀ G G' H H', Step r G H → Step r G' H' → Iso H H' → Iso G G' := by
  obtain ⟨N, hN, hd⟩ := h
  have hfresh : ∀ x, V N x → r.fresh x := fun x hx =>
    ⟨(V_perm hN).2 (V_append.2 (Or.inr hx)), hd x hx⟩
  -- every step adds a renamed copy of `N` on new vertices
  have key : ∀ {G H : Graph}, Step r G H → ∃ m : Nat → Nat, InjOn m (V N) ∧
      H.Perm (G ++ N.map (ren m)) ∧ ∀ v, V (N.map (ren m)) v → ¬ V G v := by
    rintro G H ⟨C, m, hs⟩
    refine ⟨m, fun x y hx hy => hs.inj x y (Or.inr (hfresh x hx).1) (Or.inr (hfresh y hy).1), ?_, ?_⟩
    · have h1 : (r.rhs.map (ren m)).Perm (r.lhs.map (ren m) ++ N.map (ren m)) := by
        have := hN.map (ren m); rwa [List.map_append] at this
      refine hs.tgt.trans ((h1.append_left C).trans ?_)
      rw [← List.append_assoc]
      exact hs.src.symm.append_right _
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := V_map.1 hv
      exact hs.new x (hfresh x hx)
  intro G G' H H' h h' hi
  obtain ⟨m, hm, hp, hnew⟩ := key h
  obtain ⟨m', hm', hp', hnew'⟩ := key h'
  have hNN : Iso (N.map (ren m')) (N.map (ren m)) :=
    (Iso.symm ⟨m', hm', List.Perm.refl _⟩).trans ⟨m, hm, List.Perm.refl _⟩
  exact cancel ((Iso.of_perm hp.symm).trans (hi.trans (Iso.of_perm hp'))) hNN hnew hnew'

/-- **Every scheduler of a rule is reversible if and only if the rule only adds a separate piece.** -/
theorem every_scheduler_iff (r : Rule) : (∀ s : Scheduler r, s.Reversible) ↔ OnlyAdds r :=
  all_reversible_iff.trans ⟨onlyAdds_of_injective, injective_of_onlyAdds⟩

end Sched
