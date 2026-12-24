/-
  Sched/Subdivide.lean -- `a→b ⟹ a→c, c→b` with `c` new: subdivide an edge.  The scheduler:
   (F) if some non-loop edge `u → x` starts at a vertex that is not a through vertex, subdivide such an
       edge with the longest run of through vertices behind it;
   (C) otherwise the non-loop edges form disjoint directed cycles; subdivide an edge of a longest cycle.
-/
import Sched.FlipHead
namespace Sched

def subdivide : Rule := ⟨[(0,1)], [(0,2),(2,1)]⟩

def SubData (G H C : Graph) (u x z : Nat) : Prop := u ≠ x ∧ ¬ V G z ∧ G.Perm (C ++ [(u,x)]) ∧ H.Perm (C ++ [(u,z),(z,x)])

theorem subdivide_elim {G H : Graph} (h : Step subdivide G H) : ∃ C u x z, SubData G H C u x z := by
  obtain ⟨C, m, h⟩ := h
  have v0 : subdivide.var 0 := Or.inl ⟨(0,1), by simp [subdivide], Or.inl rfl⟩
  have v1 : subdivide.var 1 := Or.inl ⟨(0,1), by simp [subdivide], Or.inr rfl⟩
  have w2 : V subdivide.rhs 2 := ⟨(0,2), by simp [subdivide], Or.inr rfl⟩
  have n2 : ¬ V subdivide.lhs 2 := by rintro ⟨e, he, hv⟩; simp [subdivide] at he; subst he; simp at hv
  exact ⟨C, m 0, m 1, m 2, fun hh => absurd (h.inj _ _ v0 v1 hh) (by omega), h.new 2 ⟨w2, n2⟩, h.src, h.tgt⟩

theorem subdivide_intro {G H C : Graph} {u x z : Nat} (h : SubData G H C u x z) : Step subdivide G H := by
  obtain ⟨hab, hc, hs, ht⟩ := h
  have ha : V G u := (V_perm hs).2 (V_append.2 (Or.inr ⟨(u,x), by simp, Or.inl rfl⟩))
  have hb : V G x := (V_perm hs).2 (V_append.2 (Or.inr ⟨(u,x), by simp, Or.inr rfl⟩))
  have h1 : u ≠ z := fun h => hc (h ▸ ha)
  have h3 : x ≠ z := fun h => hc (h ▸ hb)
  refine step_intro (C := C) (mk4 u x z 0) [0,1] [2] (by decide) (by decide) (by decide) ?_ ?_ hs ht
  · intro a ha b hb hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [mk4] at hxy ⊢ <;> omega
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; exact hc

/-- `u → x` is a non-loop edge and `u` is not a through vertex. -/
def FrontEdge (G : Graph) (u x : Nat) : Prop := u ≠ x ∧ (u,x) ∈ G ∧ ¬ Through G u
def FrontStart (G : Graph) (s x : Nat) : Prop := s = x ∧ ∃ u, FrontEdge G u x
def HasFront (G : Graph) : Prop := ∃ u x, FrontEdge G u x

theorem not_through_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {v : Nat}
    (hv : V G v) (h : ¬ Through G v) : ¬ Through H (φ v) := by
  obtain ⟨ψ, hψ, hpψ, h1, _⟩ := iso_inverse hφ hp
  intro ht
  have := through_map hψ hpψ ht
  rw [h1 v hv] at this; exact h this

theorem frontEdge_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {u x : Nat}
    (h : FrontEdge G u x) : FrontEdge H (φ u) (φ x) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun h => h1 (hφ _ _ (V_fst h2) (V_snd h2) h), hp.mem_iff.1 (List.mem_map.2 ⟨_, h2, rfl⟩),
    not_through_map hφ hp (V_fst h2) h3⟩

theorem frontStart_map {G H : Graph} {φ : Nat → Nat} {s x : Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H)
    (h : FrontStart G s x) : FrontStart H (φ s) (φ x) := by
  obtain ⟨rfl, u, hu⟩ := h
  exact ⟨rfl, φ u, frontEdge_map hφ hp hu⟩

/-- the moves of case (F) -/
def FMove (G H : Graph) : Prop := ∃ C u x z, SubData G H C u x z ∧ ¬ Through G u ∧
  ∃ k, Run G k x ∧ ∀ u' x' j, FrontEdge G u' x' → Run G j x' → j ≤ k

theorem fmove_facts {G H C : Graph} {u x z : Nat} (h : SubData G H C u x z) (hu : ¬ Through G u)
    (hm : ∃ k, Run G k x ∧ ∀ u' x' j, FrontEdge G u' x' → Run G j x' → j ≤ k) :
    Champion FrontStart H z ∧ Through H z ∧ (u,z) ∈ H ∧ (z,x) ∈ H ∧ FrontEdge H u z := by
  obtain ⟨hux, hz, hs, ht⟩ := h
  have uG : V G u := (V_perm hs).2 (V_append.2 (Or.inr ⟨(u,x), by simp, Or.inl rfl⟩))
  have xG : V G x := (V_perm hs).2 (V_append.2 (Or.inr ⟨(u,x), by simp, Or.inr rfl⟩))
  have nuz : u ≠ z := fun h => hz (h ▸ uG)
  have nxz : x ≠ z := fun h => hz (h ▸ xG)
  have cC : ∀ v, V C v → V G v := fun v hv => (V_perm hs).2 (V_append.2 (Or.inl hv))
  have zC : ¬ V C z := fun h => hz (cC _ h)
  have CG : ∀ e, e ∈ C → e ∈ G := fun e he => hs.mem_iff.2 (List.mem_append.2 (Or.inl he))
  have CH : ∀ e, e ∈ C → e ∈ H := fun e he => ht.mem_iff.2 (List.mem_append.2 (Or.inl he))
  have mux : (u,x) ∈ G := hs.mem_iff.2 (by simp)
  have muz : (u,z) ∈ H := ht.mem_iff.2 (by simp)
  have mzx : (z,x) ∈ H := ht.mem_iff.2 (by simp)
  have mem : ∀ e, e ∈ H → e ∈ C ∨ e = (u,z) ∨ e = (z,x) := by intro e he; simpa using ht.mem_iff.1 he
  have memG : ∀ e, e ∈ G → e ∈ C ∨ e = (u,x) := by intro e he; simpa using hs.mem_iff.1 he
  have dH : ∀ y, y ≠ z → degAt H y = degAt G y := by
    intro y hy
    have hy' : ¬ z = y := fun h => hy h.symm
    rw [degAt_perm ht, degAt_perm hs, degAt_append, degAt_append, degAt_two, degAt_singleton]
    simp only [hy', ite_false]; omega
  have zT : Through H z := by
    refine ⟨?_, ⟨u, nuz, muz⟩, ⟨x, nxz, mzx⟩⟩
    rw [degAt_perm ht, degAt_append, degAt_eq_zero zC, degAt_two]; simp [nuz, nxz]
  -- apart from `z`, the through vertices are the same
  have fwd : ∀ v, Through G v → Through H v ∧ ∀ y, (v,y) ∈ G → (v,y) ∈ H := by
    rintro v hv
    have hvu : v ≠ u := fun h => hu (h ▸ hv)
    obtain ⟨hd, ⟨w, hw, hwv⟩, ⟨y, hy, hvy⟩⟩ := hv
    have hvz : v ≠ z := fun h => hz (h ▸ V_fst hvy)
    have o : ∀ y, (v,y) ∈ G → (v,y) ∈ H := by
      intro y hy
      rcases memG _ hy with h | h
      · exact CH _ h
      · exact absurd (congrArg Prod.fst h) hvu
    refine ⟨⟨by rw [dH v hvz]; exact hd, ?_, ⟨y, hy, o _ hvy⟩⟩, o⟩
    rcases memG _ hwv with h | h
    · exact ⟨w, hw, CH _ h⟩
    · have h1 : v = x := congrArg Prod.snd h
      exact ⟨z, fun h => hvz h.symm, h1 ▸ mzx⟩
  have uT : ¬ Through H u := by
    rintro ⟨hd, ⟨w, hw, hwu⟩, _⟩
    apply hu
    refine ⟨by rw [← dH u nuz]; exact hd, ?_, ⟨x, fun h => hux h.symm, mux⟩⟩
    rcases mem _ hwu with h | h | h
    · exact ⟨w, hw, CG _ h⟩
    · exact absurd (congrArg Prod.snd h) nuz
    · exact absurd (congrArg Prod.snd h) hux
  have back : ∀ v, v ≠ z → Through H v → Through G v ∧ ∀ y, (v,y) ∈ H → (v,y) ∈ G := by
    rintro v hvz hv
    have hvu : v ≠ u := fun h => uT (h ▸ hv)
    obtain ⟨hd, ⟨w, hw, hwv⟩, ⟨y, hy, hvy⟩⟩ := hv
    have o : ∀ y, (v,y) ∈ H → (v,y) ∈ G := by
      intro y hy
      rcases mem _ hy with h | h | h
      · exact CG _ h
      · exact absurd (congrArg Prod.fst h) hvu
      · exact absurd (congrArg Prod.fst h) hvz
    refine ⟨⟨by rw [← dH v hvz]; exact hd, ?_, ⟨y, hy, o _ hvy⟩⟩, o⟩
    rcases mem _ hwv with h | h | h
    · exact ⟨w, hw, CG _ h⟩
    · exact absurd (congrArg Prod.snd h) hvz
    · have h1 : v = x := congrArg Prod.snd h
      exact ⟨u, fun h => hvu h.symm, h1 ▸ mux⟩
  have hin : ∀ v, (v,z) ∈ H → ¬ Through H v := by
    intro v hv; rw [← through_in zT muz hv]; exact uT
  have fe : FrontEdge H u z := ⟨nuz, muz, uT⟩
  obtain ⟨k, hr, hmax⟩ := hm
  have others : ∀ s y j, s ≠ z → FrontStart H s y → Run H j y → j ≤ k := by
    rintro s y j hsz ⟨rfl, v, h1, h2, h3⟩ hj
    refine hmax v s j ?_ (run_back hin back hj hsz)
    rcases mem _ h2 with h | h | h
    · exact ⟨h1, CG _ h, fun h4 => h3 (fwd _ h4).1⟩
    · exact absurd (congrArg Prod.snd h) hsz
    · have e : v = z := congrArg Prod.fst h
      exact absurd (e ▸ zT) h3
  refine ⟨⟨k+1, z, ⟨rfl, u, fe⟩, Run.succ zT mzx (run_mono fwd hr), ?_, ?_⟩, zT, muz, mzx, fe⟩
  · intro s y j hs' hj
    by_cases hsz : s = z
    · obtain ⟨rfl, _⟩ := hs'
      subst hsz
      cases hj with
      | zero => omega
      | succ ht' he hj' =>
        have := through_out zT he mzx
        subst this
        have := hmax u _ _ ⟨hux, mux, hu⟩ (run_back hin back hj' nxz)
        omega
    · have := others s y j hsz hs' hj; omega
  · intro s y hs' hj
    by_cases hsz : s = z
    · exact hsz
    · have := others s y _ hsz hs' hj; omega

/-! ### directed cycles -/

/-- the cycle `q 0 ← q 1 ← ... ← q n = q 0` -/
def cyc (n : Nat) (q : Nat → Nat) : Graph := (List.range n).map fun i => (q (i+1), q i)

structure IsRing (n : Nat) (q : Nat → Nat) : Prop where
  two : 2 ≤ n
  close : q n = q 0
  inj : ∀ i j, i < n → j < n → q i = q j → i = j

theorem mem_cyc {n : Nat} {q : Nat → Nat} {e : Edge} : e ∈ cyc n q ↔ ∃ i, i < n ∧ e = (q (i+1), q i) := by
  constructor
  · intro h; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h; exact ⟨i, List.mem_range.1 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem V_cyc {n : Nat} {q : Nat → Nat} (h : IsRing n q) {v : Nat} : V (cyc n q) v ↔ ∃ i, i < n ∧ q i = v := by
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨i, hi, rfl⟩ := mem_cyc.1 he
    rcases hv with hv | hv
    · by_cases h1 : i + 1 < n
      · exact ⟨i+1, h1, hv⟩
      · have : i + 1 = n := by omega
        exact ⟨0, by omega, by rw [← h.close, ← this]; exact hv⟩
    · exact ⟨i, hi, hv⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, mem_cyc.2 ⟨i, hi, rfl⟩, Or.inr rfl⟩

theorem nodup_map_range {n : Nat} {f : Nat → Nat} (h : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ((List.range n).map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.nodup_range.imp_of_mem (fun {a b} ha hb hab hh => hab (h a b (List.mem_range.1 ha) (List.mem_range.1 hb) hh))

theorem ring_succ_inj {n : Nat} {q : Nat → Nat} (h : IsRing n q) : ∀ i j, i < n → j < n → q (i+1) = q (j+1) → i = j := by
  intro i j hi hj hij
  by_cases h1 : i + 1 < n <;> by_cases h2 : j + 1 < n
  · have := h.inj _ _ h1 h2 hij; omega
  · have e : j + 1 = n := by omega
    rw [e, h.close] at hij
    have := h.inj _ _ h1 (by omega) hij; omega
  · have e : i + 1 = n := by omega
    rw [e, h.close] at hij
    have := h.inj _ _ (by omega) h2 hij; omega
  · omega

theorem count_map_eq (l : List Nat) (f : Nat → Nat) (v : Nat) : (l.map f).count v = l.countP (fun i => f i == v) := by
  rw [List.count, List.countP_map]; rfl

theorem degAt_cyc {n : Nat} {q : Nat → Nat} (h : IsRing n q) {i : Nat} (hi : i < n) : degAt (cyc n q) (q i) = 2 := by
  have e1 : (cyc n q).countP (fun e => e.1 == q i) = ((List.range n).map (fun i => q (i+1))).count (q i) := by
    rw [cyc, List.countP_map, count_map_eq]; rfl
  have e2 : (cyc n q).countP (fun e => e.2 == q i) = ((List.range n).map q).count (q i) := by
    rw [cyc, List.countP_map, count_map_eq]; rfl
  have m1 : q i ∈ (List.range n).map (fun i => q (i+1)) := by
    cases i with
    | zero => exact List.mem_map.2 ⟨n-1, List.mem_range.2 (by omega), by
        have : n - 1 + 1 = n := by omega
        rw [this, h.close]⟩
    | succ i => exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩
  have m2 : q i ∈ (List.range n).map q := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  rw [degAt, e1, e2, (nodup_map_range (ring_succ_inj h)).count, (nodup_map_range h.inj).count]
  simp only [m1, m2, ite_true]

theorem cyc_iso {n : Nat} {q q' : Nat → Nat} (h : IsRing n q) (h' : IsRing n q') : Iso (cyc n q) (cyc n q') := by
  classical
  let f : Nat → Nat := fun v => if hv : ∃ i, i < n ∧ q i = v then q' (Classical.choose hv) else 0
  have hf : ∀ i, i < n → f (q i) = q' i := by
    intro i hi
    have hv : ∃ j, j < n ∧ q j = q i := ⟨i, hi, rfl⟩
    simp only [f, hv, dite_eq_left]
    have := Classical.choose_spec hv
    rw [h.inj _ _ this.1 hi this.2]
  have hf' : ∀ i, i ≤ n → f (q i) = q' i := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h1 | h1
    · exact hf i h1
    · rw [h1, h.close, h'.close]; exact hf 0 (by have := h.two; omega)
  refine ⟨f, ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨i, hi, rfl⟩ := (V_cyc h).1 hx
    obtain ⟨j, hj, rfl⟩ := (V_cyc h).1 hy
    rw [hf i hi, hf j hj] at hxy
    rw [h'.inj _ _ hi hj hxy]
  · apply List.Perm.of_eq
    simp only [cyc, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.1 hi
    simp only [Function.comp, ren, hf' (i+1) (by omega), hf' i (by omega)]

theorem iso_add {D D' K K' : Graph} (h1 : Iso D D') (h2 : Iso K K') (d : ∀ v, V K v → ¬ V D v) (d' : ∀ v, V K' v → ¬ V D' v) :
    Iso (D ++ K) (D' ++ K') := by
  classical
  obtain ⟨f, hf, hp⟩ := h1
  obtain ⟨g, hg, hq⟩ := h2
  let F : Nat → Nat := fun v => if V D v then f v else g v
  have FD : ∀ v, V D v → F v = f v := fun v hv => by simp only [F, ite_eq_left hv]
  have FK : ∀ v, V K v → F v = g v := fun v hv => by simp only [F, ite_eq_right (d v hv)]
  have i1 : ∀ v, V D v → V D' (f v) := fun v hv => (V_perm hp).1 (V_map.2 ⟨v, hv, rfl⟩)
  have i2 : ∀ v, V K v → V K' (g v) := fun v hv => (V_perm hq).1 (V_map.2 ⟨v, hv, rfl⟩)
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy hxy
    rcases V_append.1 hx with hx | hx <;> rcases V_append.1 hy with hy | hy
    · rw [FD x hx, FD y hy] at hxy; exact hf _ _ hx hy hxy
    · rw [FD x hx, FK y hy] at hxy; exact absurd (i1 x hx) (hxy ▸ d' _ (i2 y hy))
    · rw [FK x hx, FD y hy] at hxy; exact absurd (i1 y hy) (hxy ▸ d' _ (i2 x hx))
    · rw [FK x hx, FK y hy] at hxy; exact hg _ _ hx hy hxy
  · rw [List.map_append, map_ren_congr FD, map_ren_congr FK]
    exact hp.append hq

/-- a cycle all of whose vertices are through vertices of `G` -/
def Cyc (G : Graph) (n : Nat) (q : Nat → Nat) : Prop := IsRing n q ∧ ∀ i, i < n → (q (i+1), q i) ∈ G ∧ Through G (q i)

theorem extract {G : Graph} : ∀ R : Graph, R.Nodup → (∀ e ∈ R, e ∈ G) → ∃ D, G.Perm (R ++ D)
  | [], _, _ => ⟨G, List.Perm.refl _⟩
  | e :: R, hn, hR => by
    rw [List.nodup_cons] at hn
    have he := List.perm_cons_erase (hR e List.mem_cons_self)
    obtain ⟨D, hD⟩ := extract (G := G.erase e) R hn.2 (fun d hd => by
      have hde : d ≠ e := fun h => hn.1 (h ▸ hd)
      exact (List.mem_erase_of_ne hde).2 (hR d (List.mem_cons_of_mem _ hd)))
    exact ⟨D, he.trans (hD.cons e)⟩

theorem cyc_split {G : Graph} {n : Nat} {q : Nat → Nat} (h : Cyc G n q) :
    ∃ D, G.Perm (D ++ cyc n q) ∧ ∀ v, V (cyc n q) v → ¬ V D v := by
  obtain ⟨hr, he⟩ := h
  have nd : (cyc n q).Nodup := by
    rw [cyc, List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp_of_mem (fun {a b} ha hb hab hh =>
      hab (hr.inj a b (List.mem_range.1 ha) (List.mem_range.1 hb) (congrArg Prod.snd hh)))
  obtain ⟨D, hD⟩ := extract (G := G) (cyc n q) nd (by
    intro e hh; obtain ⟨i, hi, rfl⟩ := mem_cyc.1 hh; exact (he i hi).1)
  refine ⟨D, hD.trans List.perm_append_comm, ?_⟩
  intro v hv hvD
  obtain ⟨i, hi, rfl⟩ := (V_cyc hr).1 hv
  have h1 := (he i hi).2.1
  rw [degAt_perm hD, degAt_append, degAt_cyc hr hi] at h1
  have := degAt_pos hvD; omega

theorem cyc_bounded {G : Graph} {n : Nat} {q : Nat → Nat} (h : Cyc G n q) : n ≤ (verts G).length := by
  have hlen := pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) (verts G) ((List.range n).map q)
    (nodup_map_range h.1.inj)
    (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact ⟨_, mem_verts.2 (V_snd (h.2 j (List.mem_range.1 hj)).1), rfl⟩)
    (fun a _ b _ n h1 h2 => h1.trans h2.symm)
  rwa [List.length_map, List.length_range] at hlen

/-- Without front edges, a non-loop edge lies on a cycle of through vertices. -/
theorem exists_cyc {G : Graph} (hF : ¬ HasFront G) {u x : Nat} (hux : u ≠ x) (he : (u,x) ∈ G) : ∃ n q, Cyc G n q := by
  classical
  have tail : ∀ {a b : Nat}, a ≠ b → (a,b) ∈ G → Through G a := by
    intro a b hab h
    by_cases ht : Through G a
    · exact ht
    · exact absurd ⟨a, b, hab, h, ht⟩ hF
  -- walk backwards
  let prev : Nat → Nat := fun v => if h : ∃ w, w ≠ v ∧ (w,v) ∈ G then Classical.choose h else 0
  have hprev : ∀ v, Through G v → prev v ≠ v ∧ (prev v, v) ∈ G ∧ Through G (prev v) := by
    intro v hv
    have h := hv.2.1
    simp only [prev, h, dite_eq_left]
    have := Classical.choose_spec h
    exact ⟨this.1, this.2, tail this.1 this.2⟩
  let q : Nat → Nat := fun i => Nat.rec u (fun _ v => prev v) i
  have q0 : q 0 = u := rfl
  have qs : ∀ i, q (i+1) = prev (q i) := fun _ => rfl
  have qT : ∀ i, Through G (q i) := by
    intro i
    induction i with
    | zero => exact tail hux he
    | succ i ih => rw [qs]; exact (hprev _ ih).2.2
  have qE : ∀ i, (q (i+1), q i) ∈ G := fun i => by rw [qs]; exact (hprev _ (qT i)).2.1
  -- repetition moves back to the start
  have shift : ∀ i j, q (i+1) = q (j+1) → q i = q j := by
    intro i j h
    have h1 := qE i
    rw [h] at h1
    exact through_out (qT (j+1)) h1 (qE j)
  have shift' : ∀ i d, q i = q (i+d) → q 0 = q d := by
    intro i
    induction i with
    | zero => intro d h; simpa using h
    | succ i ih =>
      intro d h
      have e : i + 1 + d = (i + d) + 1 := by omega
      rw [e] at h
      exact ih d (shift i (i+d) h)
  have hrep : ∃ d, 0 < d ∧ q d = q 0 := by
    by_cases h : ∃ d, 0 < d ∧ q d = q 0
    · exact h
    · exfalso
      have hinj : ∀ i j, i < j → q i ≠ q j := by
        intro i j hij heq
        obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
        exact h ⟨d, by omega, (shift' i d heq).symm⟩
      have hlen := pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) (verts G)
        ((List.range ((verts G).length + 1)).map q)
        (by
          rw [List.pairwise_map]
          exact (List.pairwise_lt_range).imp (fun hab => hinj _ _ hab))
        (by
          intro a ha
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
          exact ⟨_, mem_verts.2 (V_snd (qE j)), rfl⟩)
        (fun a _ b _ n h1 h2 => h1.trans h2.symm)
      rw [List.length_map, List.length_range] at hlen; omega
  -- the smallest period
  obtain ⟨n, ⟨hn, hqn⟩, hmin⟩ : ∃ n, (0 < n ∧ q n = q 0) ∧ ∀ m, 0 < m → q m = q 0 → n ≤ m := by
    obtain ⟨d, hd⟩ := hrep
    induction d using Nat.strongRecOn with
    | _ d ih =>
      by_cases h : ∃ m, m < d ∧ 0 < m ∧ q m = q 0
      · obtain ⟨m, hm, h1⟩ := h; exact ih m hm h1
      · exact ⟨d, hd, fun m h1 h2 => by
          by_cases hmd : m < d
          · exact absurd ⟨m, hmd, h1, h2⟩ h
          · omega⟩
  refine ⟨n, q, ⟨?_, hqn, ?_⟩, fun i _ => ⟨qE i, qT i⟩⟩
  · by_cases h1 : n = 1
    · subst h1
      have h3 : q 1 = prev (q 0) := qs 0
      exact absurd (h3.symm.trans hqn) (hprev _ (qT 0)).1
    · omega
  · intro i j hi hj hij
    rcases Nat.lt_trichotomy i j with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      have := hmin d (by omega) (shift' i d hij).symm; omega
    · exact h
    · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
      have := hmin d (by omega) (shift' j d hij.symm).symm; omega

/-- the moves of case (C): replace a longest cycle by one that is longer by one -/
def CMove (G H : Graph) : Prop := ∃ D n q q', IsRing n q ∧ IsRing (n+1) q' ∧ G.Perm (D ++ cyc n q) ∧ H.Perm (D ++ cyc (n+1) q') ∧
  (∀ v, V (cyc n q) v → ¬ V D v) ∧ (∀ v, V (cyc (n+1) q') v → ¬ V D v) ∧ ∀ m p, Cyc G m p → m ≤ n

theorem cyc_grow {n z : Nat} {q : Nat → Nat} (h : IsRing n q) (hz : ∀ i, i < n → q i ≠ z) :
    ∃ q', IsRing (n+1) q' ∧ (cyc (n+1) q').Perm ((cyc n q).erase (q 1, q 0) ++ [(q 1, z), (z, q 0)]) ∧
      ∀ v, V (cyc (n+1) q') v → v = z ∨ V (cyc n q) v := by
  let q' : Nat → Nat := fun i => match i with | 0 => q 0 | 1 => z | i+2 => q (i+1)
  have h2 := h.two
  have hr : IsRing (n+1) q' := by
    refine ⟨by omega, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      show q (m+1) = q 0
      exact h.close
    · intro i j hi hj hij
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => exact absurd hij (hz 0 (by omega))
      | 0, j+2 => have := h.inj 0 (j+1) (by omega) (by omega) hij; omega
      | 1, 0 => exact absurd hij.symm (hz 0 (by omega))
      | 1, 1 => rfl
      | 1, j+2 => exact absurd hij.symm (hz (j+1) (by omega))
      | i+2, 0 => have := h.inj (i+1) 0 (by omega) (by omega) hij; omega
      | i+2, 1 => exact absurd hij (hz (i+1) (by omega))
      | i+2, j+2 => have := h.inj (i+1) (j+1) (by omega) (by omega) hij; omega
  refine ⟨q', hr, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e1 : cyc (m+1) q = (q 1, q 0) :: (List.range m).map (fun i => (q (i+1+1), q (i+1))) := by
      simp only [cyc, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have e2 : cyc (m+1+1) q' = (z, q 0) :: (q 1, z) :: (List.range m).map (fun i => (q (i+1+1), q (i+1))) := by
      simp only [cyc, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [e1, e2, List.erase_cons_head]
    refine (List.Perm.swap _ _ _).trans ?_
    exact (List.perm_append_comm (l₁ := [(q 1, z), (z, q 0)]))
  · intro v hv
    obtain ⟨i, hi, hv⟩ := (V_cyc hr).1 hv
    match i with
    | 0 => exact Or.inr ((V_cyc h).2 ⟨0, by omega, hv⟩)
    | 1 => exact Or.inl hv.symm
    | i+2 => exact Or.inr ((V_cyc h).2 ⟨i+1, by omega, hv⟩)

/-- Subdividing an edge of a longest directed cycle of through vertices makes the cycle longer by one. -/
theorem cmove_of_edge {G H C : Graph} {n z : Nat} {q : Nat → Nat} (hq : Cyc G n q) (hd : SubData G H C (q 1) (q 0) z)
    (hmax : ∀ m p, Cyc G m p → m ≤ n) : CMove G H := by
  obtain ⟨_, hz0, hs, ht⟩ := hd
  obtain ⟨D, hD, hdis⟩ := cyc_split hq
  have hn := hq.1.two
  have m1 : (q 1, q 0) ∈ cyc n q := mem_cyc.2 ⟨0, by omega, rfl⟩
  have hz : ∀ i, i < n → q i ≠ z := fun i hi h => hz0 (h ▸ V_snd (hq.2 i hi).1)
  obtain ⟨q', hr', hp', hv'⟩ := cyc_grow hq.1 hz
  have hs' : G.Perm ((D ++ (cyc n q).erase (q 1, q 0)) ++ [(q 1, q 0)]) := by
    refine hD.trans ?_
    rw [List.append_assoc]
    exact List.Perm.append_left D ((List.perm_cons_erase m1).trans (List.perm_append_comm (l₁ := [_])))
  have hC : C.Perm (D ++ (cyc n q).erase (q 1, q 0)) := (List.perm_append_right_iff _).1 (hs.symm.trans hs')
  refine ⟨D, n, q, q', hq.1, hr', hD, ?_, hdis, ?_, hmax⟩
  · refine ht.trans ((hC.append_right _).trans ?_)
    rw [List.append_assoc]; exact List.Perm.append_left D hp'.symm
  · intro v hv hvD
    rcases hv' v hv with h | h
    · exact hz0 (h ▸ (V_perm hD).2 (V_append.2 (Or.inl hvD)))
    · exact hdis v h hvD

/-- **The scheduler for the subdivision** (Table 1 of the paper): if some edge starts at a vertex that is not a through
    vertex, at such an edge with the longest run; otherwise at an edge of a longest directed cycle (of through vertices). -/
def SubMove (G H : Graph) : Prop := ∃ C u x z, SubData G H C u x z ∧
  (HasFront G → ¬ Through G u ∧ ∃ k, Run G k x ∧ ∀ u' x' j, FrontEdge G u' x' → Run G j x' → j ≤ k) ∧
  (¬ HasFront G → ∃ n q, Cyc G n q ∧ q 1 = u ∧ q 0 = x ∧ ∀ m p, Cyc G m p → m ≤ n)

/-- what the comparison of results uses -/
def SubRel (G H : Graph) : Prop := Step subdivide G H ∧ (HasFront G → FMove G H) ∧ (¬ HasFront G → CMove G H)

theorem SubMove.rel {G H : Graph} : SubMove G H → SubRel G H := by
  rintro ⟨C, u, x, z, hd, h1, h2⟩
  refine ⟨subdivide_intro hd, fun h => ⟨C, u, x, z, hd, h1 h⟩, fun h => ?_⟩
  obtain ⟨n, q, hq, rfl, rfl, hmax⟩ := h2 h
  exact cmove_of_edge hq hd hmax

theorem subdivide_total {G : Graph} (hG : Active subdivide G) : ∃ H, SubMove G H := by
  obtain ⟨H0, h0⟩ := hG
  obtain ⟨C0, a0, b0, c0, hab0, hc0, hs0, _⟩ := subdivide_elim h0
  have m0 : (a0,b0) ∈ G := hs0.mem_iff.2 (by simp)
  have hc : ¬ V G (top G) := fun h => by have := lt_top h; omega
  have split : ∀ {x y : Nat}, (x,y) ∈ G → G.Perm (G.erase (x,y) ++ [(x,y)]) := fun h =>
    (List.perm_cons_erase h).trans (List.perm_append_comm (l₁ := [_]))
  by_cases hF : HasFront G
  · obtain ⟨u0, x0, hu0⟩ := hF
    obtain ⟨k, ⟨u, x, hu, hr⟩, hmax⟩ := exists_max (P := fun k => ∃ u x, FrontEdge G u x ∧ Run G k x)
      ⟨0, u0, x0, hu0, Run.zero _⟩ (verts G).length
      (by rintro n ⟨u, x, hu, hr⟩; exact run_bounded hu.2.1 hu.2.2 hr)
    exact ⟨_, _, u, x, _, ⟨hu.1, hc, split hu.2.1, List.Perm.refl _⟩,
      fun _ => ⟨hu.2.2, k, hr, fun u' x' j h1 h2 => hmax j ⟨u', x', h1, h2⟩⟩, fun h => absurd ⟨u0, x0, hu0⟩ h⟩
  · obtain ⟨n0, q0, hq0⟩ := exists_cyc hF hab0 m0
    obtain ⟨n, ⟨q, hq⟩, hmax⟩ := exists_max (P := fun n => ∃ q, Cyc G n q) ⟨n0, q0, hq0⟩ (verts G).length
      (by rintro n ⟨q, hq⟩; exact cyc_bounded hq)
    have hn := hq.1.two
    have h01 : q 1 ≠ q 0 := fun h => by have := hq.1.inj 1 0 (by omega) (by omega) h; omega
    exact ⟨_, _, q 1, q 0, _, ⟨h01, hc, split (hq.2 0 (by omega)).1, List.Perm.refl _⟩, fun h => absurd h hF,
      fun _ => ⟨n, q, hq, rfl, rfl, fun m p hp => hmax m ⟨p, hp⟩⟩⟩

/-- vertices of a ring that is separate from the rest are through vertices -/
theorem ring_through {H D : Graph} {n : Nat} {q : Nat → Nat} (hr : IsRing n q) (hp : H.Perm (D ++ cyc n q))
    (hd : ∀ v, V (cyc n q) v → ¬ V D v) {i : Nat} (hi : i < n) : (q (i+1), q i) ∈ H ∧ Through H (q i) := by
  have hn := hr.two
  have mem : ∀ j, j < n → (q (j+1), q j) ∈ H := fun j hj => hp.mem_iff.2 (List.mem_append.2 (Or.inr (mem_cyc.2 ⟨j, hj, rfl⟩)))
  have ne : ∀ j, j < n → q (j+1) ≠ q j := by
    intro j hj h
    by_cases h1 : j + 1 < n
    · have := hr.inj _ _ h1 hj h; omega
    · have : j + 1 = n := by omega
      rw [this, hr.close] at h
      have := hr.inj _ _ (by omega) hj h; omega
  refine ⟨mem i hi, ?_, ⟨q (i+1), ne i hi, mem i hi⟩, ?_⟩
  · rw [degAt_perm hp, degAt_append, degAt_eq_zero (hd _ ((V_cyc hr).2 ⟨i, hi, rfl⟩)), degAt_cyc hr hi]
  · cases i with
    | zero =>
      have e : q (n - 1 + 1) = q 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, hr.close]
      refine ⟨q (n-1), ?_, ?_⟩
      · have := ne (n-1) (by omega); rw [e] at this; exact fun h => this h.symm
      · have := mem (n-1) (by omega); rwa [e] at this
    | succ i => exact ⟨q i, fun h => ne i (by omega) h.symm, mem i (by omega)⟩

theorem cmove_facts {G H : Graph} (hF : ¬ HasFront G) (h : CMove G H) :
    ¬ HasFront H ∧ ∃ D n q q', IsRing n q ∧ IsRing (n+1) q' ∧ G.Perm (D ++ cyc n q) ∧ H.Perm (D ++ cyc (n+1) q') ∧
      (∀ v, V (cyc n q) v → ¬ V D v) ∧ (∀ v, V (cyc (n+1) q') v → ¬ V D v) ∧ Cyc H (n+1) q' ∧ ∀ m p, Cyc H m p → m ≤ n + 1 := by
  obtain ⟨D, n, q, q', hr, hr', hG, hH, hd, hd', hmax⟩ := h
  have dD : ∀ v, V D v → degAt H v = degAt D v ∧ degAt G v = degAt D v := by
    intro v hv
    constructor
    · rw [degAt_perm hH, degAt_append, degAt_eq_zero (G := cyc (n+1) q') (fun h => hd' v h hv), Nat.add_zero]
    · rw [degAt_perm hG, degAt_append, degAt_eq_zero (G := cyc n q) (fun h => hd v h hv), Nat.add_zero]
  have DG : ∀ e, e ∈ D → e ∈ G := fun e he => hG.mem_iff.2 (List.mem_append.2 (Or.inl he))
  have DH : ∀ e, e ∈ D → e ∈ H := fun e he => hH.mem_iff.2 (List.mem_append.2 (Or.inl he))
  -- an edge of `H` or `G` that touches `D` lies in `D`
  have inD : ∀ a b, (a,b) ∈ H → V D a ∨ V D b → (a,b) ∈ D := by
    intro a b h hv
    rcases List.mem_append.1 (hH.mem_iff.1 h) with h | h
    · exact h
    · rcases hv with hv | hv
      · exact absurd hv (hd' a (V_fst h))
      · exact absurd hv (hd' b (V_snd h))
  have inD' : ∀ a b, (a,b) ∈ G → V D a ∨ V D b → (a,b) ∈ D := by
    intro a b h hv
    rcases List.mem_append.1 (hG.mem_iff.1 h) with h | h
    · exact h
    · rcases hv with hv | hv
      · exact absurd hv (hd a (V_fst h))
      · exact absurd hv (hd b (V_snd h))
  have thr : ∀ v, V D v → (Through G v ↔ Through H v) := by
    intro v hv
    constructor
    · rintro ⟨h1, ⟨u, hu, huv⟩, ⟨y, hy, hvy⟩⟩
      exact ⟨by rw [(dD v hv).1, ← (dD v hv).2]; exact h1, ⟨u, hu, DH _ (inD' _ _ huv (Or.inr hv))⟩, ⟨y, hy, DH _ (inD' _ _ hvy (Or.inl hv))⟩⟩
    · rintro ⟨h1, ⟨u, hu, huv⟩, ⟨y, hy, hvy⟩⟩
      exact ⟨by rw [(dD v hv).2, ← (dD v hv).1]; exact h1, ⟨u, hu, DG _ (inD _ _ huv (Or.inr hv))⟩, ⟨y, hy, DG _ (inD _ _ hvy (Or.inl hv))⟩⟩
  refine ⟨?_, D, n, q, q', hr, hr', hG, hH, hd, hd', ⟨hr', fun i hi => ring_through hr' hH hd' hi⟩, ?_⟩
  · rintro ⟨u, x, hux, he, hu⟩
    rcases List.mem_append.1 (hH.mem_iff.1 he) with h | h
    · apply hF
      exact ⟨u, x, hux, DG _ h, fun ht => hu ((thr u (V_fst h)).1 ht)⟩
    · apply hu
      obtain ⟨i, hi, hiu⟩ := (V_cyc hr').1 (V_fst h)
      have : q' i = u := hiu
      rw [← this]; exact (ring_through hr' hH hd' hi).2
  · intro m p hp
    have hm := hp.1.two
    by_cases h0 : V D (p 0)
    · -- the whole cycle lies in `D`, hence in `G`
      have all : ∀ i, i ≤ m → V D (p i) := by
        intro i
        induction i with
        | zero => intro _; exact h0
        | succ i ih => intro hi; exact V_fst (inD _ _ (hp.2 i (by omega)).1 (Or.inr (ih (by omega))))
      have : Cyc G m p := ⟨hp.1, fun i hi => ⟨DG _ (inD _ _ (hp.2 i hi).1 (Or.inr (all i (by omega)))), (thr _ (all i (by omega))).2 (hp.2 i hi).2⟩⟩
      have := hmax m p this; omega
    · have all : ∀ i, i ≤ m → ¬ V D (p i) := by
        intro i
        induction i with
        | zero => intro _; exact h0
        | succ i ih => intro hi h; exact ih (by omega) (V_snd (inD _ _ (hp.2 i (by omega)).1 (Or.inl h)))
      have hlen := pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) ((List.range (n+1)).map q') ((List.range m).map p)
        (nodup_map_range hp.1.inj)
        (by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
          have hj := List.mem_range.1 hj
          have h1 : V H (p j) := V_snd (hp.2 j hj).1
          rcases V_append.1 ((V_perm hH).1 h1) with h | h
          · exact absurd h (all j (by omega))
          · obtain ⟨i, hi, hij⟩ := (V_cyc hr').1 h
            exact ⟨q' i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hij.symm⟩)
        (fun a _ b _ n h1 h2 => h1.trans h2.symm)
      simpa only [List.length_map, List.length_range] using hlen

theorem cyc_map {G H : Graph} {φ : Nat → Nat} (hφ : InjOn φ (V G)) (hp : (G.map (ren φ)).Perm H) {n : Nat} {q : Nat → Nat}
    (h : Cyc G n q) : Cyc H n (fun i => φ (q i)) := by
  obtain ⟨hr, he⟩ := h
  have hV : ∀ i, i < n → V G (q i) := fun i hi => V_snd (he i hi).1
  refine ⟨⟨hr.two, congrArg φ hr.close, fun i j hi hj hij => hr.inj i j hi hj (hφ _ _ (hV i hi) (hV j hj) hij)⟩, fun i hi => ?_⟩
  exact ⟨hp.mem_iff.1 (List.mem_map.2 ⟨_, (he i hi).1, rfl⟩), through_map hφ hp (he i hi).2⟩

theorem subdivide_inj : ∀ G G' H H', SubRel G H → SubRel G' H' → Iso H H' → Iso G G' := by
  have mixed : ∀ {G G' H H' : Graph}, FMove G H → ¬ HasFront G' → CMove G' H' → Iso H H' → False := by
    rintro G G' H H' ⟨C, u, x, z, hd, hu, hm⟩ hF' hC ⟨φ, hφ, hp⟩
    have h1 := (fmove_facts hd hu hm).2.2.2.2
    exact (cmove_facts hF' hC).1 ⟨φ u, φ z, frontEdge_map hφ hp h1⟩
  rintro G G' H H' ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩ hi
  by_cases g : HasFront G <;> by_cases g' : HasFront G'
  · obtain ⟨C, u, x, z, hd, hu, hm⟩ := h1 g
    obtain ⟨C', u', x', z', hd', hu', hm'⟩ := h1' g'
    obtain ⟨φ, hφ, hp⟩ := hi
    obtain ⟨c1, _, muz, mzx, _⟩ := fmove_facts hd hu hm
    obtain ⟨c1', tz', muz', mzx', _⟩ := fmove_facts hd' hu' hm'
    have ez : φ z = z' := champion_iso (fun h1 h2 h3 => frontStart_map h1 h2 h3) hφ hp c1 c1'
    have eu : φ u = u' := by
      have := hp.mem_iff.1 (List.mem_map.2 ⟨_, muz, rfl⟩)
      simp only [ren, ez] at this
      exact through_in tz' this muz'
    have ex : φ x = x' := by
      have := hp.mem_iff.1 (List.mem_map.2 ⟨_, mzx, rfl⟩)
      simp only [ren, ez] at this
      exact through_out tz' this mzx'
    obtain ⟨_, _, hs, ht⟩ := hd
    obtain ⟨_, _, hs', ht'⟩ := hd'
    have hperm : (C.map (ren φ)).Perm C' := by
      have h1 := (hp.symm.trans (ht.map (ren φ))).symm.trans ht'
      rw [List.map_append] at h1
      simp only [List.map_cons, List.map_nil, ren, ez, eu, ex] at h1
      exact (List.perm_append_right_iff _).1 h1
    have sub' : ∀ v, V G v → V H v := by
      intro v hv
      rcases V_append.1 ((V_perm hs).1 hv) with h | ⟨e, he, h⟩
      · exact (V_perm ht).2 (V_append.2 (Or.inl h))
      · simp only [List.mem_singleton] at he; subst he
        rcases h with h | h
        · exact h ▸ (V_fst muz : V H u)
        · exact h ▸ (V_snd mzx : V H x)
    refine ⟨φ, fun x y hx hy => hφ x y (sub' x hx) (sub' y hy), ?_⟩
    have h2 := hs.map (ren φ)
    rw [List.map_append] at h2
    simp only [List.map_cons, List.map_nil, ren, eu, ex] at h2
    exact h2.trans ((hperm.append_right _).trans hs'.symm)
  · exact (mixed (h1 g) g' (h2' g') hi).elim
  · exact (mixed (h1' g') g (h2 g) hi.symm).elim
  · obtain ⟨_, D, n, q, q1, hr, hr1, hG, hH, hd, hd1, hc, hmax⟩ := cmove_facts g (h2 g)
    obtain ⟨_, D', n', q', q1', hr', hr1', hG', hH', hd', hd1', hc', hmax'⟩ := cmove_facts g' (h2' g')
    have hi' := hi
    obtain ⟨φ, hφ, hp⟩ := hi
    obtain ⟨ψ, hψ, hpψ, _, _⟩ := iso_inverse hφ hp
    have a1 := hmax' _ _ (cyc_map hφ hp hc)
    have a2 := hmax _ _ (cyc_map hψ hpψ hc')
    have : n = n' := by omega
    subst this
    have hDD := cancel ((Iso.of_perm hH.symm).trans (hi'.trans (Iso.of_perm hH'))) (cyc_iso hr1' hr1) hd1 hd1'
    exact (Iso.of_perm hG).trans ((iso_add hDD (cyc_iso hr hr') hd hd').trans (Iso.of_perm hG'.symm))

theorem subdivide_table : ReversibleUnder subdivide SubMove :=
  reversibleUnder _ (fun _ _ h => h.rel.1) (fun _ hG => subdivide_total hG) (fun _ _ _ _ h h' => subdivide_inj _ _ _ _ h.rel h'.rel)

theorem subdivide_reversible : ∃ s : Scheduler subdivide, s.Reversible := subdivide_table.exists

end Sched
