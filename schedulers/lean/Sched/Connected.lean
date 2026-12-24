/-
  Sched/Connected.lean -- what a rule with a connected left-hand side and a reversible scheduler looks like
  (`connected_rules`): it forgets no vertex and does not lose edges; if it keeps the number of edges, then it
  creates no vertex, and without their loops its two sides are isomorphic.
-/
import Sched.Forget
namespace Sched

/-- If every step decreases a number, all runs halt. -/
theorem halts_of_measure {r : Rule} (μ : Graph → Nat) (h : ∀ G H, Step r G H → μ H < μ G) (G : Graph) : Halts r G := by
  rintro ⟨f, _, hs⟩
  have key : ∀ n, μ (f n) + n ≤ μ (f 0) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => have := h _ _ (hs n); omega
  have := key (μ (f 0) + 1); omega

theorem halts_of_successors {r : Rule} {G : Graph} (h : ∀ H, Step r G H → ¬ Active r H) : Halts r G := by
  rintro ⟨f, h0, hs⟩
  exact h (f 1) (h0 ▸ hs 0) ⟨_, hs 1⟩

theorem step_length {r : Rule} {G H : Graph} (h : Step r G H) : H.length + r.lhs.length = G.length + r.rhs.length := by
  obtain ⟨C, m, h⟩ := h
  have h1 := h.src.length_eq
  have h2 := h.tgt.length_eq
  simp only [List.length_append, List.length_map] at h1 h2; omega

theorem verts_le (G : Graph) : (verts G).length ≤ 2 * G.length := by
  have h1 : (verts G).length ≤ (G.flatMap (fun e => [e.1, e.2])).length := by
    apply pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b)
    · exact verts_nodup G
    · intro v hv
      obtain ⟨e, he, h⟩ := mem_verts.1 hv
      refine ⟨v, List.mem_flatMap.2 ⟨e, he, ?_⟩, rfl⟩
      rcases h with rfl | rfl <;> simp
    · intro a _ b _ n h1 h2; exact h1.trans h2.symm
  have h2 : (G.flatMap (fun e => [e.1, e.2])).length = G.length * 2 := flatMap_length_eq (fun _ _ => rfl)
  omega

/-- A step that forgets no vertex and creates one increases the number of vertices. -/
theorem more_verts {r : Rule} (keep : ∀ x, V r.lhs x → V r.rhs x) {c : Nat} (hc : r.fresh c) {G H : Graph} (h : Step r G H) :
    (verts G).length < (verts H).length := by
  obtain ⟨C, m, h⟩ := h
  have hsub : ∀ v, V G v → V H v := by
    intro v hv
    rcases V_append.1 ((V_perm h.src).1 hv) with h1 | h1
    · exact (V_perm h.tgt).2 (V_append.2 (Or.inl h1))
    · obtain ⟨x, hx, rfl⟩ := V_map.1 h1
      exact (V_perm h.tgt).2 (V_append.2 (Or.inr (V_map.2 ⟨x, keep x hx, rfl⟩)))
  have hnew : V H (m c) := (V_perm h.tgt).2 (V_append.2 (Or.inr (V_map.2 ⟨c, hc.1, rfl⟩)))
  have hn : (m c :: verts G).Nodup := List.nodup_cons.2 ⟨fun h1 => h.new c hc (mem_verts.1 h1), verts_nodup G⟩
  have h1 : (m c :: verts G).length ≤ (verts H).length := by
    apply pigeonhole (fun a b : Nat => a = b) (fun a b : Nat => a = b) _ _ hn
    · intro v hv
      refine ⟨v, mem_verts.2 ?_, rfl⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hnew
      · exact hsub v (mem_verts.1 hv)
    · intro a _ b _ n h1 h2; exact h1.trans h2.symm
  rw [List.length_cons] at h1; omega

theorem cnt_eq_nl (G : Graph) : cnt false G = (nl G).length := List.countP_eq_length_filter ..
theorem cnt_eq_lo (G : Graph) : cnt true G = (lo G).length := List.countP_eq_length_filter ..

/-- **Connected left-hand sides.** -/
theorem connected_rules {r : Rule} (hc : Conn r.lhs) (hne : r.lhs ≠ []) (h : ∃ s : Scheduler r, s.Reversible) :
    (∀ x, V r.lhs x → V r.rhs x) ∧ r.lhs.length ≤ r.rhs.length ∧
    (r.lhs.length = r.rhs.length → (∀ x, V r.rhs x → V r.lhs x) ∧ Iso (nl r.lhs) (nl r.rhs)) := by
  classical
  have keep : ∀ x, V r.lhs x → V r.rhs x := fun x hx =>
    Classical.byContradiction (fun hf => forgetting_connected hc hx hf h)
  refine ⟨keep, ?_, ?_⟩
  · apply Nat.le_of_not_lt
    intro hlt
    exact terminating_connected hc (halts_of_measure List.length (fun G H hs => by have := step_length hs; omega)) h
  · intro hlen
    have nocreate : ∀ x, V r.rhs x → V r.lhs x := by
      intro c hcR
      apply Classical.byContradiction
      intro hcL
      refine terminating_connected hc (halts_of_measure (fun G => 2 * G.length - (verts G).length) (fun G H hs => ?_)) h
      have h1 := step_length hs
      have h2 := more_verts keep ⟨hcR, hcL⟩ hs
      have h3 := verts_le H
      show 2 * H.length - (verts H).length < 2 * G.length - (verts G).length
      omega
    refine ⟨nocreate, ?_⟩
    -- neither loops nor other edges are lost
    have hL := cnt_perm (b := false) (lo_nl r.lhs)
    have tot : ∀ G : Graph, G.length = cnt true G + cnt false G := by
      intro G
      rw [cnt_eq_lo, cnt_eq_nl, ← List.length_append]; exact (lo_nl G).length_eq
    have h1 : ¬ cnt true r.rhs < cnt true r.lhs := fun hlt => losing_rule nocreate true hlt h
    have h2 : ¬ cnt false r.rhs < cnt false r.lhs := fun hlt => losing_rule nocreate false hlt h
    have h3 : (nl r.lhs).length = (nl r.rhs).length := by
      have a1 := tot r.lhs
      have a2 := tot r.rhs
      rw [← cnt_eq_nl, ← cnt_eq_nl]; omega
    apply Classical.byContradiction
    intro hiso
    -- a copy of `L` with additional loops becomes inactive after one step
    have one : ∀ (k x : Nat), ∀ H, Step r (r.lhs ++ List.replicate k (x, x)) H → ¬ Active r H := by
      rintro k x H ⟨C, m, hst⟩ ⟨H', C', m', hst'⟩
      have im : InjOn m (V r.lhs) := fun a b ha hb => hst.inj a b (Or.inl ha) (Or.inl hb)
      have im' : InjOn m' (V r.lhs) := fun a b ha hb => hst'.inj a b (Or.inl ha) (Or.inl hb)
      have imR : InjOn m (V r.rhs) := fun a b ha hb => hst.inj a b (Or.inr ha) (Or.inr hb)
      have a1 := nl_perm hst.src
      rw [nl_append, nl_append, nl_map im, nl_nil (G := List.replicate k (x, x)) (by
        intro e he; rw [List.eq_of_mem_replicate he]; simp), List.append_nil] at a1
      have a2 : nl C = [] := by
        have := a1.length_eq
        simp only [List.length_append, List.length_map] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      have a3 := nl_perm hst.tgt
      rw [nl_append, a2, List.nil_append, nl_map imR] at a3
      have a4 := nl_perm hst'.src
      rw [nl_append, nl_map im'] at a4
      have a5 := a3.symm.trans a4
      have a6 : nl C' = [] := by
        have := a5.length_eq
        simp only [List.length_append, List.length_map] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [a6, List.nil_append] at a5
      apply hiso
      have sub : ∀ {G : Graph} {v}, V (nl G) v → V G v := by
        rintro G v ⟨e, he, hv⟩; exact ⟨e, (List.mem_filter.1 he).1, hv⟩
      exact Iso.trans ⟨m', fun a b ha hb => im' a b (sub ha) (sub hb), a5.symm⟩
        (Iso.symm ⟨m, fun a b ha hb => imR a b (sub ha) (sub hb), List.Perm.refl _⟩)
    obtain ⟨e, L, hr⟩ := List.exists_cons_of_ne_nil hne
    have hx : V r.lhs e.1 := V_fst (by rw [hr]; exact List.mem_cons_self)
    have hid : r.lhs.map (ren id) = r.lhs := map_ren_id (fun _ _ => rfl)
    have act : ∀ k, Active r (r.lhs ++ List.replicate k (e.1, e.1)) := by
      intro k
      obtain ⟨m, _, hs⟩ := step_of_match (r := r) (G := r.lhs ++ List.replicate k (e.1, e.1)) (C := List.replicate k (e.1, e.1)) (m := id)
        (fun _ _ _ _ h => h) (by rw [hid]; exact List.perm_append_comm)
      exact ⟨_, _, _, hs⟩
    have con : ∀ k, Conn (r.lhs ++ List.replicate k (e.1, e.1)) := by
      intro k P hP ⟨w, hw, hPw⟩ v hv
      have hV : ∀ u, V (r.lhs ++ List.replicate k (e.1, e.1)) u → V r.lhs u := by
        intro u hu
        rcases V_append.1 hu with h4 | ⟨d, hd, h4⟩
        · exact h4
        · rw [List.eq_of_mem_replicate hd] at h4
          rcases h4 with rfl | rfl <;> exact hx
      exact hc P (fun d hd => hP d (List.mem_append.2 (Or.inl hd))) ⟨w, hV w hw, hPw⟩ v (hV v hv)
    exact halting_connected hc (con 0) (con 1) (act 0) (act 1) (fun hi => by have := hi.length; simp at this)
      (halts_of_successors (one 0 e.1)) (halts_of_successors (one 1 e.1)) h

end Sched
