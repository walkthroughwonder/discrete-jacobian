/-
  Sched/Fair.lean -- a reversible scheduler that is fair: in every run each site is used infinitely often.

  Starting from a scheduler that feeds the largest load we change the values along a chain of graphs
  (`free`), so that any given site is used in the first or second step of a given run (`serve`).  Such changes concern
  only two numbers of edges, so infinitely many of them can be combined (`fair`).
-/
import Sched.Feeding
namespace Sched

namespace Feeding
variable {r : Rule} (D : Feeding r)

/-- the site `z` has load `p`, the site `w` has load `q`, and every site except `z` has at most the load `q` -/
structure Pair (H : Graph) (z w : Edge) (p q : Nat) : Prop where
  ne : w ≠ z
  hz : D.S H z
  hw : D.S H w
  lz : D.load H z = p
  lw : D.load H w = q
  le : ∀ y, D.S H y → y ≠ z → D.load H y ≤ q

/-- If the two largest loads of `H` differ by an even number, a reversible scheduler can avoid the value `H`. -/
theorem free {A : Scheduler r} (hA : A.Follows D.Largest) (hAr : A.Reversible) : ∀ (t q : Nat) (H : Graph) (z w : Edge), 1 ≤ q →
    D.Pair H z w (q + 2 * t) q → ∃ B : Scheduler r, B.Reversible ∧
      (∀ X, (∃ y, D.S X y ∧ q + 2 * t ≤ D.load X y) → Iso (B.next X) (A.next X)) ∧
      (∀ X, X.length + 1 ≠ H.length → Iso (B.next X) (A.next X)) ∧
      ∀ X, Active r X → ¬ Iso (B.next X) H := by
  intro t
  induction t with
  | zero =>
    intro q H z w _ hP
    refine ⟨A, hAr, fun _ _ => Iso.refl _, fun _ _ => Iso.refl _, ?_⟩
    rintro X hX ⟨φ, hφ, hp⟩
    obtain ⟨z1, h1, h2⟩ := D.concrete hA hX
    have hT := (D.top_of_largest h1 h2).iso hφ hp
    have a1 := hP.lz; have a2 := hP.lw
    by_cases e : ren φ z1 = z
    · have := hT.2 w hP.hw (fun hh => hP.ne (hh.trans e)); rw [e] at this; omega
    · have b1 := hT.2 z hP.hz (fun hh => e hh.symm)
      have b2 := hP.le _ hT.1 e; omega
  | succ t ih =>
    intro q H z w hq hP
    by_cases hex : ∃ X, Active r X ∧ Iso (A.next X) H
    · obtain ⟨X, hX, φ, hφ, hp⟩ := hex
      obtain ⟨z1, h1, h2⟩ := D.concrete hA hX
      have hT := D.top_of_largest h1 h2
      have hT' := hT.iso hφ hp
      have a1 := hP.lz; have a2 := hP.lw
      -- the site of the last step corresponds to `z`
      have e : ren φ z1 = z := by
        apply Classical.byContradiction; intro e
        have b1 := hT'.2 z hP.hz (fun hh => e hh.symm)
        have b2 := hP.le _ hT'.1 e; omega
      have l1 : D.load (A.next X) z1 = q + 2 * (t + 1) := by rw [← (D.iso hφ hp hT.1).2, e]; exact a1
      have o1 := D.own h1
      have pos : 0 < D.load X z1 := by omega
      obtain ⟨w1, hw1, hww, hlw⟩ := D.back hφ hp hP.hw
      have nw : w1 ≠ z1 := fun hh => hP.ne (by rw [← hww, hh, e])
      have sw : D.S X w1 := D.created h1 hw1 (by omega)
      have lw : D.load X w1 = q := by have := D.keep h1 sw nw pos; omega
      have lo : ∀ y, D.S X y → y ≠ z1 → D.load X y ≤ q := by
        intro y hy hne
        have b1 := D.keep h1 hy hne pos
        obtain ⟨b2, b3⟩ := D.iso hφ hp (D.persist h1 hy)
        have b4 : ren φ y ≠ z := by
          intro hh
          have := hT'.unique (z' := ren φ y) (by rw [hh, ← e]; exact hT')
          have c1 := D.ends (D.persist h1 hy); have c2 := D.ends hT.1
          exact hne (ren_injOn hφ c1 c2 this.symm)
        have b5 := hP.le _ b2 b4; omega
      -- feed the second largest site instead
      obtain ⟨K, hK⟩ := D.ex sw
      have hsK := D.persist hK (D.site h1)
      have kz : D.load K z1 = D.load X z1 := D.keep hK (D.site h1) (fun hh => nw hh.symm) (by omega)
      have kw := D.own hK
      have hPK : D.Pair K z1 w1 (q + 1 + 2 * t) (q + 1) := by
        refine ⟨nw, hsK, D.persist hK sw, by omega, by omega, fun y hy hne => ?_⟩
        by_cases hyw : y = w1
        · rw [hyw]; omega
        · by_cases hl : 0 < D.load K y
          · have c1 := D.created hK hy hl
            have c2 := (D.other hK c1 hyw).1
            have c3 := lo y c1 hne; omega
          · omega
      obtain ⟨B, hB, hB1, hB2, hB3⟩ := ih (q + 1) K z1 w1 (by omega) hPK
      obtain ⟨B', _, hu1, hu2⟩ := exists_update B (D.step hK)
      have lenH : H.length = X.length + 1 := by rw [← (show Iso (A.next X) H from ⟨φ, hφ, hp⟩).length]; exact D.len (D.step h1)
      have lenK : K.length = X.length + 1 := D.len (D.step hK)
      -- a graph with a site of load `q + 2t + 2` is not `X`
      have small : ∀ Y, (∃ y, D.S Y y ∧ q + 2 * (t + 1) ≤ D.load Y y) → ¬ Iso X Y := by
        rintro Y ⟨y, hy, hl⟩ ⟨χ, hχ, hpχ⟩
        obtain ⟨x, hx, _, hlx⟩ := D.back hχ hpχ hy
        have := h2 x hx; omega
      refine ⟨B', update_reversible hB hu1 hu2 (fun Y hY _ => hB3 Y hY), fun Y hY => ?_, fun Y hY => ?_, fun Y hY hi => ?_⟩
      · rw [hu2 Y (small Y hY)]
        obtain ⟨y, hy, hl⟩ := hY
        exact hB1 Y ⟨y, hy, by omega⟩
      · rw [hu2 Y (fun hh => hY (by rw [lenH, hh.length]))]
        exact hB2 Y (by rw [lenK, ← lenH]; exact hY)
      · by_cases hXY : Iso X Y
        · -- the new value of `X` has only smaller loads
          obtain ⟨χ, hχ, hpχ⟩ := hi.symm.trans (hu1 Y hXY)
          obtain ⟨c1, c2⟩ := D.iso hχ hpχ hP.hz
          by_cases hc : ren χ z = z1
          · rw [hc] at c2; omega
          · have := hPK.le _ c1 hc; omega
        · rw [hu2 Y hXY] at hi
          have hBX : Iso (B.next X) (A.next X) := hB1 X ⟨z1, D.site h1, by omega⟩
          exact hXY (hB Y X hY hX (hi.trans (Iso.trans hBX ⟨φ, hφ, hp⟩).symm)).symm
    · exact ⟨A, hAr, fun _ _ => Iso.refl _, fun _ _ => Iso.refl _, fun X hX hi => hex ⟨X, hX, hi⟩⟩

/-- Any site of a graph can be used in the first or in the second step. -/
theorem serve {G : Graph} {y : Edge} (hy : D.S G y) : ∃ B : Scheduler r, B.Reversible ∧
    (D.F G y (B.next G) ∨ (∃ z, D.F G z (B.next G)) ∧ D.F (B.next G) y (B.next (B.next G))) := by
  obtain ⟨⟨A, hA⟩, hall⟩ := D.feed
  have hAr := hall A hA
  obtain ⟨H, hH⟩ := D.ex hy
  have hG : Active r G := ⟨H, D.step hH⟩
  by_cases hfree : ∀ X, Active r X → ¬ Iso G X → ¬ Iso (A.next X) H
  · obtain ⟨B, e, h1, h2⟩ := exists_update A (D.step hH)
    exact ⟨B, update_reversible hAr h1 h2 hfree, Or.inl (by rw [e]; exact hH)⟩
  · have hex : ∃ X, Active r X ∧ ¬ Iso G X ∧ Iso (A.next X) H := by
      apply Classical.byContradiction; intro hh
      exact hfree (fun X h1 h2 h3 => hh ⟨X, h1, h2, h3⟩)
    obtain ⟨X, hX, hGX, φ, hφ, hp⟩ := hex
    obtain ⟨z1, h1, h2⟩ := D.concrete hA hX
    have hT := (D.top_of_largest h1 h2).iso hφ hp
    -- `z` is the only site of `H` with the largest load, and it is not `y`
    obtain ⟨z, rfl⟩ : ∃ z, z = ren φ z1 := ⟨_, rfl⟩
    have hzy : y ≠ ren φ z1 := fun hh => hGX (D.undo h1 hH hφ hp hh.symm).symm
    have ly := D.own hH
    obtain ⟨w, hw, hwz, hmax⟩ := D.exists_largest (P := fun u => u ≠ ren φ z1) ⟨y, D.persist hH hy, hzy⟩
    have q1 : 1 ≤ D.load H w := by have := hmax y (D.persist hH hy) hzy; omega
    have pq := hT.2 w hw hwz
    have hP : D.Pair H (ren φ z1) w (D.load H (ren φ z1)) (D.load H w) := ⟨hwz, hT.1, hw, rfl, rfl, hmax⟩
    by_cases hpar : (D.load H (ren φ z1) - D.load H w) % 2 = 0
    · obtain ⟨t, ht⟩ : ∃ t, D.load H (ren φ z1) = D.load H w + 2 * t := ⟨(D.load H (ren φ z1) - D.load H w) / 2, by omega⟩
      rw [ht] at hP
      obtain ⟨B0, hB0, _, _, hB3⟩ := D.free hA hAr t _ H _ w q1 hP
      obtain ⟨B, e, h1', h2'⟩ := exists_update B0 (D.step hH)
      exact ⟨B, update_reversible hB0 h1' h2' (fun Y hY _ => hB3 Y hY), Or.inl (by rw [e]; exact hH)⟩
    · -- use `z` first
      obtain ⟨t, ht⟩ : ∃ t, D.load H (ren φ z1) + 1 = D.load H w + 2 * t := ⟨(D.load H (ren φ z1) - D.load H w + 1) / 2, by omega⟩
      have hz : D.S G (ren φ z1) := D.created hH hT.1 (by omega)
      have pz : 0 < D.load G (ren φ z1) := by have := (D.other hH hz (fun hh => hzy hh.symm)).1; omega
      obtain ⟨G1, hG1⟩ := D.ex hz
      have hy1 := D.persist hG1 hy
      obtain ⟨H1, hH1⟩ := D.ex hy1
      obtain ⟨c1, c2⟩ := D.comm hH hG1 hH1 hzy pz
      have hwG : D.S G w := D.created hH hw (by omega)
      have hP1 : D.Pair H1 (ren φ z1) w (D.load H w + 2 * t) (D.load H w) := by
        refine ⟨hwz, D.persist hH1 (D.persist hG1 hz), D.persist hH1 (D.persist hG1 hwG), by omega, c2 w hwG hwz, fun v hv hne => ?_⟩
        by_cases hl : 0 < D.load H1 v
        · have hv1 := D.created hH1 hv hl
          have hvG : D.S G v := by
            by_cases hl1 : 0 < D.load G1 v
            · exact D.created hG1 hv1 hl1
            · by_cases hvy : v = y
              · exact hvy ▸ hy
              · have := (D.other hH1 hv1 hvy).1; omega
          rw [c2 v hvG hne]; exact hmax v (D.persist hH hvG) hne
        · omega
      obtain ⟨B0, hB0, _, hB2, hB3⟩ := D.free hA hAr t _ H1 _ w q1 hP1
      obtain ⟨B1, e1, h1', h2'⟩ := exists_update B0 (D.step hH1)
      have hB1 := update_reversible hB0 h1' h2' (fun Y hY _ => hB3 Y hY)
      obtain ⟨B, e, h1'', h2''⟩ := exists_update B1 (D.step hG1)
      have len1 := D.len (D.step hG1)
      have len2 := D.len (D.step hH1)
      have hTG : D.Top G1 (ren φ z1) := by
        refine D.top_of_largest hG1 (fun v hv => ?_)
        by_cases hvz : v = ren φ z1
        · rw [hvz]; exact Nat.le_refl _
        · have b1 := (D.other hH hz (fun hh => hzy hh.symm)).1
          have b2 := hmax v (D.persist hH hv) hvz
          by_cases hvy : v = y
          · rw [hvy] at b2 ⊢; omega
          · have := (D.other hH hv hvy).2; omega
      have hBr : B.Reversible := by
        refine update_reversible hB1 h1'' h2'' (fun Y hY hGY hi => ?_)
        have lY : Y.length = G.length := by have := hi.length; rw [D.len (B1.step Y hY)] at this; omega
        rw [h2' Y (fun hh => by have := hh.length; omega)] at hi
        obtain ⟨χ, hχ, hpχ⟩ := (hB2 Y (by omega)).symm.trans hi
        obtain ⟨u, hu1, hu2⟩ := D.concrete hA hY
        exact hGY (D.undo hu1 hG1 hχ hpχ (((D.top_of_largest hu1 hu2).iso hχ hpχ).unique hTG)).symm
      refine ⟨B, hBr, Or.inr ?_⟩
      rw [e, h2'' G1 (fun hh => by have := hh.length; omega), e1]
      exact ⟨⟨_, hG1⟩, hH1⟩

/-! ### runs -/

include D in
theorem run_active {s : Scheduler r} {G : Graph} (hG : Active r G) : ∀ n, Active r (s.run n G) ∧ (s.run n G).length = G.length + n
  | 0 => ⟨hG, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := run_active hG n
    have hs := s.step _ h1
    obtain ⟨z, hz⟩ := D.of_step hs
    obtain ⟨K, hK⟩ := D.ex (D.persist hz (D.site hz))
    exact ⟨⟨K, D.step hK⟩, by show (s.next _).length = _; rw [D.len hs, h2]; omega⟩

theorem run_site {s : Scheduler r} {G : Graph} (hG : Active r G) {n : Nat} {z : Edge} (h : D.S (s.run n G) z) :
    ∀ k, D.S (s.run (n + k) G) z
  | 0 => h
  | k + 1 => by
    obtain ⟨u, hu⟩ := D.of_step (s.step _ (D.run_active hG (n + k)).1)
    exact D.persist hu (run_site hG h k)

include D in
theorem run_congr {s s' : Scheduler r} {N : Nat} (h : ∀ Y : Graph, Y.length < N → s'.next Y = s.next Y) {G : Graph}
    (hG : Active r G) : ∀ n, G.length + n ≤ N → s'.run n G = s.run n G
  | 0, _ => rfl
  | n + 1, hn => by
    show s'.next (s'.run n G) = s.next (s.run n G)
    rw [run_congr h hG n (by omega)]
    exact h _ (by rw [(D.run_active hG n).2]; omega)

/-! ### combining schedulers -/

include D in
/-- `s` on the graphs with fewer than `N` edges and `B` on the others -/
theorem exists_join {s B : Scheduler r} (hs : s.Reversible) (hB : B.Reversible) (N : Nat) : ∃ s' : Scheduler r, s'.Reversible ∧
    (∀ Y : Graph, Y.length < N → s'.next Y = s.next Y) ∧ ∀ Y : Graph, N ≤ Y.length → s'.next Y = B.next Y := by
  let nx : Graph → Graph := fun Y => if Y.length < N then s.next Y else B.next Y
  have h1 : ∀ Y : Graph, Y.length < N → nx Y = s.next Y := fun Y h => by simp only [nx, h, ite_true]
  have h2 : ∀ Y : Graph, N ≤ Y.length → nx Y = B.next Y := fun Y h => by simp only [nx, Nat.not_lt.2 h, ite_false]
  have h3 : ∀ Y, Active r Y → Step r Y (nx Y) := fun Y hY => by
    by_cases h : Y.length < N
    · rw [h1 Y h]; exact s.step Y hY
    · rw [h2 Y (Nat.not_lt.1 h)]; exact B.step Y hY
  refine ⟨⟨nx, h3, fun Y Y' hi => ?_⟩, fun Y Y' hY hY' (hi : Iso (nx Y) (nx Y')) => ?_, h1, h2⟩
  · by_cases h : Y.length < N
    · rw [h1 Y h, h1 Y' (hi.length ▸ h)]; exact s.iso _ _ hi
    · rw [h2 Y (Nat.not_lt.1 h), h2 Y' (hi.length ▸ Nat.not_lt.1 h)]; exact B.iso _ _ hi
  · have hl := hi.length
    rw [D.len (h3 Y hY), D.len (h3 Y' hY')] at hl
    by_cases h : Y.length < N
    · rw [h1 Y h, h1 Y' (by omega)] at hi; exact hs _ _ hY hY' hi
    · rw [h2 Y (by omega), h2 Y' (by omega)] at hi; exact hB _ _ hY hY' hi

/-- One task: use the site `z` in the run from `G` at some time after `n`, without changing the values on graphs with fewer than
    `N` edges. -/
theorem stage {s : Scheduler r} (hs : s.Reversible) (N : Nat) (G : Graph) (n : Nat) (z : Edge) :
    ∃ (s' : Scheduler r) (N' : Nat), s'.Reversible ∧ N < N' ∧ (∀ Y : Graph, Y.length < N → s'.next Y = s.next Y) ∧
      (Active r G → G.length + n ≤ N' ∧ (D.S (s'.run n G) z →
        ∃ k, n ≤ k ∧ G.length + k + 1 ≤ N' ∧ D.F (s'.run k G) z (s'.run (k + 1) G))) := by
  by_cases hG : Active r G
  · by_cases hz : D.S (s.run n G) z
    · have hX := D.run_site hG hz N
      have lX := (D.run_active (s := s) hG (n + N)).2
      obtain ⟨B, hB, hF⟩ := D.serve hX
      obtain ⟨s', hs', h1, h2⟩ := D.exists_join hs hB (s.run (n + N) G).length
      have hrun : s'.run (n + N) G = s.run (n + N) G := D.run_congr h1 hG _ (by omega)
      have e1 : s'.run (n + N + 1) G = B.next (s.run (n + N) G) := by
        show s'.next (s'.run (n + N) G) = _; rw [hrun]; exact h2 _ (Nat.le_refl _)
      refine ⟨s', G.length + n + N + 2, hs', by omega, fun Y hY => h1 Y (by omega), fun _ => ⟨by omega, fun _ => ?_⟩⟩
      rcases hF with hF | ⟨⟨u, hu⟩, hF⟩
      · exact ⟨n + N, by omega, by omega, by rw [hrun, e1]; exact hF⟩
      · refine ⟨n + N + 1, by omega, by omega, ?_⟩
        have e2 : s'.run (n + N + 1 + 1) G = B.next (B.next (s.run (n + N) G)) := by
          show s'.next (s'.run (n + N + 1) G) = _; rw [e1]
          exact h2 _ (by rw [D.len (D.step hu)]; omega)
        rw [e2, e1]; exact hF
    · exact ⟨s, N + G.length + n + 1, hs, by omega, fun _ _ => rfl, fun _ => ⟨by omega, fun h => absurd h hz⟩⟩
  · exact ⟨s, N + 1, hs, by omega, fun _ _ => rfl, fun h => absurd h hG⟩

end Feeding

/-! ### an enumeration of all tasks -/

def pr (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

theorem pr_pos (a b : Nat) : 0 < pr a b := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

theorem pr_inj : ∀ {a b a' b' : Nat}, pr a b = pr a' b' → a = a' ∧ b = b'
  | 0, b, 0, b', h => by simp only [pr, Nat.pow_zero, Nat.one_mul] at h; exact ⟨rfl, by omega⟩
  | 0, b, a' + 1, b', h => by
    exfalso
    have : pr (a' + 1) b' = 2 * pr a' b' := by simp only [pr, Nat.pow_succ]; rw [Nat.mul_comm (2 ^ a') 2, Nat.mul_assoc]
    rw [this] at h; simp only [pr, Nat.pow_zero, Nat.one_mul] at h; omega
  | a + 1, b, 0, b', h => by
    exfalso
    have : pr (a + 1) b = 2 * pr a b := by simp only [pr, Nat.pow_succ]; rw [Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [this] at h; simp only [pr, Nat.pow_zero, Nat.one_mul] at h; omega
  | a + 1, b, a' + 1, b', h => by
    have e : ∀ a b, pr (a + 1) b = 2 * pr a b := fun a b => by
      simp only [pr, Nat.pow_succ]; rw [Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [e, e] at h
    obtain ⟨h1, h2⟩ := pr_inj (Nat.eq_of_mul_eq_mul_left (by omega) h)
    exact ⟨by omega, h2⟩

def graphCode : Graph → Nat
  | [] => 0
  | e :: G => pr e.1 (pr e.2 (graphCode G))

theorem graphCode_inj : ∀ {G H : Graph}, graphCode G = graphCode H → G = H
  | [], [], _ => rfl
  | [], e :: H, h => by have := pr_pos e.1 (pr e.2 (graphCode H)); simp only [graphCode] at h; omega
  | e :: G, [], h => by have := pr_pos e.1 (pr e.2 (graphCode G)); simp only [graphCode] at h; omega
  | e :: G, d :: H, h => by
    simp only [graphCode] at h
    obtain ⟨h1, h2⟩ := pr_inj h
    obtain ⟨h3, h4⟩ := pr_inj h2
    rw [graphCode_inj h4, show e = d from Prod.ext h1 h3]

/-- all triples of a graph, a number and a pair of vertices, in one list -/
theorem tasks : ∃ f : Nat → Graph × Nat × Edge, ∀ x, ∃ n, f n = x := by
  classical
  let c : Graph × Nat × Edge → Nat := fun x => pr (graphCode x.1) (pr x.2.1 (pr x.2.2.1 x.2.2.2))
  have hc : ∀ x y, c x = c y → x = y := by
    rintro ⟨G, n, a, b⟩ ⟨G', n', a', b'⟩ h
    obtain ⟨h1, h2⟩ := pr_inj h
    obtain ⟨h3, h4⟩ := pr_inj h2
    obtain ⟨h5, h6⟩ := pr_inj h4
    simp only at h1 h3 h5 h6
    rw [graphCode_inj h1, h3, h5, h6]
  refine ⟨fun n => if h : ∃ x, c x = n then Classical.choose h else ([], 0, (0, 0)), fun x => ⟨c x, ?_⟩⟩
  have h : ∃ y, c y = c x := ⟨x, rfl⟩
  simp only [h, dite_eq_left]
  exact hc _ _ (Classical.choose_spec h)

theorem exists_seq {α : Type} (P : Nat → α → α → Prop) (a : α) (h : ∀ j a, ∃ b, P j a b) :
    ∃ f : Nat → α, f 0 = a ∧ ∀ j, P j (f j) (f (j + 1)) := by
  classical
  exact ⟨fun n => Nat.rec a (fun j b => Classical.choose (h j b)) n, rfl, fun j => Classical.choose_spec (h j _)⟩

/-- **Fair schedulers.**  There is a reversible scheduler such that every run uses each of its sites infinitely often: if `z` is a site
    of the graph after `n` steps, then `z` is used in some step after that. -/
theorem Feeding.fair {r : Rule} (D : Feeding r) : ∃ s : Scheduler r, s.Reversible ∧ ∀ G, Active r G → ∀ n z, D.S (s.run n G) z →
    ∃ k, n ≤ k ∧ D.F (s.run k G) z (s.run (k + 1) G) := by
  obtain ⟨task, htask⟩ := tasks
  obtain ⟨A, hA⟩ := D.feed.exists
  let α := { p : Scheduler r × Nat // p.1.Reversible }
  obtain ⟨f, _, hf⟩ := exists_seq (α := α) (fun j a b => a.1.2 < b.1.2 ∧ (∀ Y : Graph, Y.length < a.1.2 → b.1.1.next Y = a.1.1.next Y) ∧
      (Active r (task j).1 → (task j).1.length + (task j).2.1 ≤ b.1.2 ∧ (D.S (b.1.1.run (task j).2.1 (task j).1) (task j).2.2 →
        ∃ k, (task j).2.1 ≤ k ∧ (task j).1.length + k + 1 ≤ b.1.2 ∧
          D.F (b.1.1.run k (task j).1) (task j).2.2 (b.1.1.run (k + 1) (task j).1)))) ⟨(A, 0), hA⟩
    (fun j a => by
      obtain ⟨s', N', h1, h2, h3, h4⟩ := D.stage a.2 a.1.2 (task j).1 (task j).2.1 (task j).2.2
      exact ⟨⟨(s', N'), h1⟩, h2, h3, h4⟩)
  have hN : ∀ j, j ≤ (f j).1.2 := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := (hf j).1; omega
  have hmono : ∀ j k, (f j).1.2 ≤ (f (j + k)).1.2 := by
    intro j k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (hf (j + k)).1)
  have hsame : ∀ j k (Y : Graph), Y.length < (f j).1.2 → (f (j + k)).1.1.next Y = (f j).1.1.next Y := by
    intro j k Y hY
    induction k with
    | zero => rfl
    | succ k ih => exact ((hf (j + k)).2.1 Y (Nat.lt_of_lt_of_le hY (hmono j k))).trans ih
  -- the limit
  let nx : Graph → Graph := fun Y => (f (Y.length + 1)).1.1.next Y
  have hnx : ∀ j (Y : Graph), Y.length < (f j).1.2 → nx Y = (f j).1.1.next Y := by
    intro j Y hY
    rcases Nat.le_total j (Y.length + 1) with h | h
    · obtain ⟨k, hk⟩ := Nat.le.dest h
      show (f (Y.length + 1)).1.1.next Y = _
      rw [← hk]; exact hsame j k Y hY
    · obtain ⟨k, hk⟩ := Nat.le.dest h
      rw [← hk]; exact (hsame (Y.length + 1) k Y (Nat.lt_of_lt_of_le (by omega) (hN _))).symm
  let s : Scheduler r := ⟨nx, fun Y hY => (f (Y.length + 1)).1.1.step Y hY, fun Y Y' hi => by
    show Iso ((f (Y.length + 1)).1.1.next Y) ((f (Y'.length + 1)).1.1.next Y')
    rw [← hi.length]; exact (f (Y.length + 1)).1.1.iso Y Y' hi⟩
  refine ⟨s, fun Y Y' hY hY' hi => ?_, fun G hG n z hz => ?_⟩
  · have hl := hi.length
    rw [D.len (s.step Y hY), D.len (s.step Y' hY')] at hl
    have hl' : Y'.length = Y.length := by omega
    have hi' : Iso ((f (Y.length + 1)).1.1.next Y) ((f (Y'.length + 1)).1.1.next Y') := hi
    rw [hl'] at hi'
    exact (f (Y.length + 1)).2 Y Y' hY hY' hi'
  · obtain ⟨j, hj⟩ := htask (G, n, z)
    have h := (hf j).2.2
    rw [hj] at h
    obtain ⟨h1, h2⟩ := h hG
    have hrun : ∀ i, G.length + i ≤ (f (j + 1)).1.2 → s.run i G = (f (j + 1)).1.1.run i G := D.run_congr (hnx (j + 1)) hG
    obtain ⟨k, hk, hk', hF⟩ := h2 (by rw [← hrun n h1]; exact hz)
    exact ⟨k, hk, by rw [hrun k (by simp only at hk'; omega), hrun (k + 1) (by simp only at hk'; omega)]; exact hF⟩

end Sched
