/-
  Sched/Graded.lean -- components that run in cycles (`graded_connected`).

  Let the left-hand side be connected, and let `l` be a finite closed set of connected active graphs with a number
  modulo `p ≥ 2` attached to each of them that increases by one in every step.  Then the rule has no reversible
  scheduler.  Such a scheduler would permute the unions of `n` members of `l` and raise the sum of the numbers by one.
  So `p` would divide the number of these unions, for every `n ≥ 1`, which is impossible.
-/
import Sched.Connected
namespace Sched

/-! ### a union determines its parts -/

theorem un_nil {Ls : List Graph} (hn : ∀ K ∈ Ls, K ≠ []) (h : Un Ls []) : Ls = [] := by
  cases Ls with
  | nil => rfl
  | cons L Ls =>
    obtain ⟨K', D, h1, _, _, h4⟩ := h
    have a1 := h4.length_eq
    have a2 := h1.length
    simp only [List.length_nil, List.length_append] at a1
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) (hn L List.mem_cons_self)

theorem un_parts {l : List Graph} (hl : l.Pairwise (fun G H => ¬ Iso G H)) (hc : ∀ K ∈ l, Conn K) (hn : ∀ K ∈ l, K ≠ []) :
    ∀ {Ks Ls : List Graph} {G : Graph}, (∀ K ∈ Ks, K ∈ l) → (∀ K ∈ Ls, K ∈ l) → Un Ks G → Un Ls G → Ks.Perm Ls
  | [], Ls, G, _, h2, h3, h4 => by
    rw [show G = [] from h3] at h4
    rw [un_nil (fun K hK => hn K (h2 K hK)) h4]
  | K :: Ks, Ls, G, h1, h2, h3, h4 => by
    have hK : K ∈ l := h1 K List.mem_cons_self
    obtain ⟨L, hL, hLK⟩ := un_comp (hc K hK) (hn K hK) h4 (un_mem_comp h3 List.mem_cons_self)
    have e : K = L := eq_of_iso_mem hl hK (h2 L hL) (hasComp_conn (hc L (h2 L hL)) (hn K hK) hLK)
    subst e
    have hp := List.perm_cons_erase hL
    obtain ⟨K1, D1, a1, a2, a3, a4⟩ := h3
    obtain ⟨K2, D2, b1, b2, b3, b4⟩ := un_list_perm hp h4
    have hD : Iso D1 D2 := cancel (N1 := K1) (N2 := K2)
      (Iso.of_perm (List.perm_append_comm.trans (a4.symm.trans (b4.trans List.perm_append_comm)))) (b1.symm.trans a1) a3 b3
    have ih := un_parts hl hc hn (fun M hM => h1 M (List.mem_cons_of_mem _ hM)) (fun M hM => h2 M (List.mem_of_mem_erase hM))
      a2 (un_iso b2 hD.symm)
    exact (ih.cons K).trans hp.symm

/-! ### multisets -/

/-- Different members of the list of multisets are different as multisets. -/
theorem multi_pairwise {α : Type} [DecidableEq α] : ∀ {l : List α}, l.Nodup → ∀ n, (multi l n).Pairwise (fun Ks Ls => ¬ Ks.Perm Ls)
  | [], _, 0 => by simp [multi]
  | [], _, n+1 => by simp [multi]
  | H :: Hs, hl, n => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have cnt : ∀ k m, ∀ Ls ∈ multi Hs m, (List.replicate k H ++ Ls).count H = k := by
      intro k m Ls hL
      have : Ls.count H = 0 := List.count_eq_zero.2 (fun h => h1 ((multi_mem hL).2 H h))
      rw [List.count_append, List.count_replicate_self, this, Nat.add_zero]
    show ((List.range (n+1)).flatMap (fun k => (multi Hs (n - k)).map (List.replicate k H ++ ·))).Pairwise _
    rw [List.pairwise_flatMap]
    constructor
    · intro k _
      rw [List.pairwise_map]
      exact (multi_pairwise h2 (n - k)).imp (fun h hp => h ((List.perm_append_left_iff _).1 hp))
    · refine List.nodup_range.imp ?_
      intro k k' hkk x hx y hy hp
      obtain ⟨Ls, hL, rfl⟩ := List.mem_map.1 hx
      obtain ⟨Ls', hL', rfl⟩ := List.mem_map.1 hy
      have := hp.count_eq H
      rw [cnt _ _ _ hL, cnt _ _ _ hL'] at this
      exact hkk this

theorem multi_zero {α : Type} (l : List α) : (multi l 0).length = 1 := by
  induction l with
  | nil => rfl
  | cons H Hs ih => simp [multi, ih]

/-- the rule of Pascal's triangle -/
theorem multi_succ {α : Type} (H : α) (Hs : List α) (n : Nat) :
    (multi (H :: Hs) (n+1)).length = (multi Hs (n+1)).length + (multi (H :: Hs) n).length := by
  have key : ∀ m, (multi (H :: Hs) m).length = ((List.range (m+1)).map (fun k => (multi Hs (m - k)).length)).sum := by
    intro m
    show ((List.range (m+1)).flatMap (fun k => (multi Hs (m - k)).map (List.replicate k H ++ ·))).length = _
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [List.length_map]
  rw [key, key, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  congr 2
  apply List.map_congr_left
  intro k _
  show (multi Hs (n + 1 - (k + 1))).length = _
  rw [show n + 1 - (k + 1) = n - k by omega]

/-- The numbers of multisets of size `n` are not all divisible by `p ≥ 2`, not even from some `n` on. -/
theorem multi_not_dvd {p : Nat} (hp : 2 ≤ p) : ∀ {l : List Graph}, l ≠ [] → ∀ N, ¬ ∀ n, N ≤ n → p ∣ (multi l n).length
  | [], h, _, _ => h rfl
  | [H], _, N, h => by
    have key : ∀ n, (multi [H] n).length = 1 := by
      intro n
      induction n with
      | zero => exact multi_zero _
      | succ n ih => rw [multi_succ, ih]; rfl
    have := h N (Nat.le_refl _)
    rw [key] at this
    have := Nat.le_of_dvd (by omega) this; omega
  | H :: H' :: Hs, _, N, h => by
    refine multi_not_dvd hp (l := H' :: Hs) (by simp) (N + 1) (fun n hn => ?_)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := h (m+1) (by omega)
    rw [multi_succ] at h1
    exact (Nat.dvd_add_left (h m (by omega))).1 h1

/-! ### classes of equal size -/

theorem sum_indicator (p x : Nat) (hx : x < p) : ((List.range p).map (fun c => if x = c then 1 else 0)).sum = 1 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : x = p
    · subst h
      have : ((List.range x).map (fun c => if x = c then 1 else 0)) = List.replicate x 0 := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        have := List.mem_range.1 hc
        have : ¬ x = c := by omega
        simp [this]
      rw [this]; simp
    · rw [ih (by omega)]; simp [h]

theorem perm_sum {l l' : List Nat} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sum_add_map {α : Type} (f g : α → Nat) (l : List α) : (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem length_by_class {α : Type} (v : α → Nat) (p : Nat) (A : List α) (h : ∀ a ∈ A, v a < p) :
    A.length = ((List.range p).map (fun c => (A.filter (fun a => decide (v a = c))).length)).sum := by
  induction A with
  | nil => simp only [List.filter_nil, List.length_nil]; induction p with
    | zero => rfl
    | succ p ih => rw [List.range_succ, List.map_append, List.sum_append, ← ih (by simp)]; rfl
  | cons a A ih =>
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h2 := sum_indicator p (v a) (h a List.mem_cons_self)
    have h3 : (List.range p).map (fun c => ((a :: A).filter (fun b => decide (v b = c))).length) =
        (List.range p).map (fun c => (if v a = c then 1 else 0) + (A.filter (fun b => decide (v b = c))).length) := by
      apply List.map_congr_left
      intro c _
      by_cases hc : v a = c
      · simp [hc]; omega
      · simp [hc]
    rw [h3, sum_add_map, h2, ← h1, List.length_cons]; omega

/-- If every class is at most as large as the next one, in cyclic order, then the number of classes divides the total number. -/
theorem dvd_of_cycle {α : Type} (v : α → Nat) {p : Nat} (A : List α) (h : ∀ a ∈ A, v a < p)
    (hc : ∀ c, c < p → (A.filter (fun a => decide (v a = c))).length ≤ (A.filter (fun a => decide (v a = (c+1) % p))).length) :
    p ∣ A.length := by
  let a : Nat → Nat := fun c => (A.filter (fun x => decide (v x = c))).length
  have up : ∀ c, c < p → a 0 ≤ a c := by
    intro c
    induction c with
    | zero => intro _; exact Nat.le_refl _
    | succ c ih =>
      intro hcp
      have h1 := hc c (by omega)
      rw [Nat.mod_eq_of_lt hcp] at h1
      exact Nat.le_trans (ih (by omega)) h1
  have down : ∀ k c, c + k = p → a c ≤ a 0 := by
    intro k
    induction k with
    | zero =>
      intro c hcp
      have : a c = 0 := by
        show (A.filter _).length = 0
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; have := h x hx; simp; omega
      omega
    | succ k ih =>
      intro c hcp
      have h1 := hc c (by omega)
      by_cases hk : c + 1 = p
      · rw [hk, Nat.mod_self] at h1; exact h1
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        exact Nat.le_trans h1 (ih (c+1) (by omega))
  have h1 := length_by_class v p A h
  have h2 : (List.range p).map (fun c => (A.filter (fun x => decide (v x = c))).length) = List.replicate p (a 0) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨c, hcr, rfl⟩ := List.mem_map.1 hb
    have hcp := List.mem_range.1 hcr
    exact Nat.le_antisymm (down (p - c) c (by omega)) (up c hcp)
  rw [h2, sum_replicate] at h1
  exact ⟨a 0, h1⟩

/-! ### the theorem -/

/-- **Graded components.** -/
theorem graded_connected {r : Rule} (hne : r.lhs ≠ []) (hL : Conn r.lhs) {l : List Graph} (hl : l ≠ [])
    (hpw : l.Pairwise (fun G H => ¬ Iso G H)) (hc : ∀ K ∈ l, Conn K) (ha : ∀ K ∈ l, Active r K) (hcl : Closed r l)
    {p : Nat} (hp : 2 ≤ p) (g : Graph → Nat)
    (hg : ∀ K ∈ l, ∀ H, Step r K H → ∀ K' ∈ l, Iso H K' → g K' % p = (g K + 1) % p) :
    ¬ ∃ s : Scheduler r, s.Reversible := by
  classical
  rintro ⟨s, hs⟩
  have hn : ∀ K ∈ l, K ≠ [] := by
    intro K hK h0
    obtain ⟨H, C, m, h⟩ := ha K hK
    have := h.src.length_eq
    rw [h0] at this
    simp only [List.length_nil, List.length_append, List.length_map] at this
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  have hnd : l.Nodup := List.Pairwise.imp (fun {a b} h (e : a = b) => h (e ▸ Iso.refl a)) hpw
  refine multi_not_dvd hp hl 1 (fun n hn1 => ?_)
  let v : List Graph → Nat := fun Ks => (Ks.map g).sum % p
  refine dvd_of_cycle v (multi l n) (fun Ks _ => Nat.mod_lt _ (by omega)) (fun c hcp => ?_)
  apply pigeonhole (fun Ks Ls => Iso (s.next (mk Ks)) (mk Ls)) List.Perm
  · exact (multi_pairwise hnd n).filter _
  · intro Ks hKs
    obtain ⟨hKs, hv⟩ := List.mem_filter.1 hKs
    have hv : v Ks = c := by simpa using hv
    obtain ⟨h1, h2⟩ := multi_mem hKs
    -- the union is active, and the scheduler acts in one of its parts
    have hact : Active r (mk Ks) := by
      cases Ks with
      | nil => simp at h1; omega
      | cons K Ks => exact hasComp_active (un_mem_comp (mk_spec _) List.mem_cons_self) (ha K (h2 K List.mem_cons_self))
    obtain ⟨Ks1, K, Ks2, K', e, hst, hu⟩ := un_step hne hL (mk_spec Ks) (s.step _ hact)
    have hK : K ∈ l := h2 K (by rw [e]; simp)
    obtain ⟨K'', hK'', hi⟩ := hcl K hK K' hst
    obtain ⟨Ls, hLs, hperm⟩ := multi_cover l n (Ks1 ++ K'' :: Ks2) (by rw [← h1, e]; simp) (by
      intro M hM
      rcases List.mem_append.1 hM with hM | hM
      · exact h2 M (by rw [e]; exact List.mem_append.2 (Or.inl hM))
      · rcases List.mem_cons.1 hM with rfl | hM
        · exact hK''
        · exact h2 M (by rw [e]; exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hM))))
    refine ⟨Ls, List.mem_filter.2 ⟨hLs, ?_⟩, un_unique (un_list_perm hperm (un_replace hi hu)) (mk_spec Ls)⟩
    have e1 : (Ls.map g).sum = ((Ks1 ++ K'' :: Ks2).map g).sum := (perm_sum (hperm.map g)).symm
    have e2 := hg K hK K' hst K'' hK'' hi
    have e3 : (Ls.map g).sum = (Ks1.map g).sum + (g K'' + (Ks2.map g).sum) := by
      rw [e1, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have e4 : (Ks.map g).sum = (Ks1.map g).sum + (g K + (Ks2.map g).sum) := by
      rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have e5 : ((Ls.map g).sum) % p = ((Ks.map g).sum + 1) % p := by
      rw [e3, e4]
      have a1 : (Ks1.map g).sum + (g K'' + (Ks2.map g).sum) = g K'' + ((Ks1.map g).sum + (Ks2.map g).sum) := by omega
      have a2 : (Ks1.map g).sum + (g K + (Ks2.map g).sum) + 1 = (g K + 1) + ((Ks1.map g).sum + (Ks2.map g).sum) := by omega
      rw [a1, a2, Nat.add_mod, e2, ← Nat.add_mod]
    have : v Ls = (c + 1) % p := by
      show (Ls.map g).sum % p = _
      rw [e5, ← hv]; show _ = ((Ks.map g).sum % p + 1) % p
      rw [Nat.mod_add_mod]
    simpa using this
  · intro Ks hKs Ls hLs M h1 h2
    obtain ⟨hKs, _⟩ := List.mem_filter.1 hKs
    obtain ⟨hLs, _⟩ := List.mem_filter.1 hLs
    obtain ⟨a1, a2⟩ := multi_mem hKs
    obtain ⟨b1, b2⟩ := multi_mem hLs
    have act : ∀ {Ks : List Graph}, Ks.length = n → (∀ K ∈ Ks, K ∈ l) → Active r (mk Ks) := by
      intro Ks h1 h2
      cases Ks with
      | nil => simp at h1; omega
      | cons K Ks => exact hasComp_active (un_mem_comp (mk_spec _) List.mem_cons_self) (ha K (h2 K List.mem_cons_self))
    have hi := hs _ _ (act a1 a2) (act b1 b2) (h1.trans h2.symm)
    exact un_parts hpw hc hn a2 b2 (mk_spec Ks) (un_iso (mk_spec Ls) hi.symm)

end Sched
