import Graffiti255

/-! Counting lemmas for the total domination and edge-neighborhood invariants of
a finite simple graph. Only the Lean standard library is used. -/

namespace Graffiti255.Graph

variable {n : Nat} (G : Graph n)

/-- The number of vertices in the open neighborhood of a vertex. -/
def degree (x : Fin n) : Nat :=
  ((List.finRange n).filter (G.edge x)).length

private theorem union_count_le {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter (fun x => p x || q x)).length ≤
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp [hp, hq] <;> omega

private theorem covered_count_le (D : List (Fin n)) {bound : Nat}
    (hdeg : ∀ x, G.degree x ≤ bound) :
    ((List.finRange n).filter (fun w => D.any (fun x => G.edge x w))).length ≤
      D.length * bound := by
  induction D with
  | nil => simp
  | cons x D ih =>
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    have h := union_count_le (List.finRange n) (G.edge x) (fun w => D.any (fun u => G.edge u w))
    change _ ≤ G.degree x + _ at h
    exact Nat.le_trans h (by have := hdeg x; omega)

/-- The covering inequality n ≤ |D| d, for any uniform upper bound d on vertex degrees. -/
theorem order_le_cover_mul_degreeBound {D : List (Fin n)}
    (hD : G.TotallyDominates D) {bound : Nat} (hdeg : ∀ x, G.degree x ≤ bound) :
    n ≤ D.length * bound := by
  have ha (w : Fin n) : D.any (fun x => G.edge x w) = true := by
    obtain ⟨x, hx, he⟩ := hD w
    exact List.any_eq_true.mpr ⟨x, hx, (G.symm x w).trans he⟩
  have hlen := (List.length_filter_eq_length_iff
    (l := List.finRange n) (p := fun w => D.any (fun x => G.edge x w))).mpr (fun w _ => ha w)
  have h := G.covered_count_le D hdeg
  simpa only [hlen, List.length_finRange] using h

theorem order_le_domination_mul_degreeBound {t bound : Nat}
    (ht : G.IsTotalDominationNumber t) (hdeg : ∀ x, G.degree x ≤ bound) :
    n ≤ t * bound := by
  obtain ⟨⟨D, _, hlen, hD⟩, _⟩ := ht
  simpa only [hlen] using G.order_le_cover_mul_degreeBound hD hdeg

theorem centerCount_le_order : G.centerCount ≤ n := by
  classical
  unfold centerCount
  simpa only [List.length_finRange] using
    List.length_filter_le (fun x => decide (G.IsCenter x)) (List.finRange n)

theorem edgeNeighborhoodSize_le_order (u v : Fin n) :
    G.edgeNeighborhoodSize u v ≤ n := by
  simpa only [edgeNeighborhoodSize, List.length_finRange] using
    List.length_filter_le (fun w => G.edge u w || G.edge v w) (List.finRange n)

theorem degree_le_edgeNeighborhoodSize (u v : Fin n) :
    G.degree u ≤ G.edgeNeighborhoodSize u v := by
  unfold degree edgeNeighborhoodSize
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left (fun x _ hx => by simp [hx])

/-- Coefficient one is valid, even with the order in place of the center size. -/
theorem order_le_domination_mul_maxEdge {t m : Nat} (ht : G.IsTotalDominationNumber t)
    (hm : G.IsMaxEdgeNeighborhood m) : n ≤ t * m := by
  obtain ⟨D, _, _, hD⟩ := ht.1
  apply G.order_le_domination_mul_degreeBound ht
  intro x
  obtain ⟨y, _, he⟩ := hD x
  exact Nat.le_trans (G.degree_le_edgeNeighborhoodSize x y) (hm.2 x y he)

theorem coefficient_one {t m : Nat} (ht : G.IsTotalDominationNumber t)
    (hm : G.IsMaxEdgeNeighborhood m) : G.centerCount ≤ t * m :=
  Nat.le_trans G.centerCount_le_order (G.order_le_domination_mul_maxEdge ht hm)

theorem degree_lt_incident_edge {u v : Fin n} (e : G.edge u v = true) :
    G.degree u < G.edgeNeighborhoodSize u v := by
  let U := (List.finRange n).filter (fun w => G.edge u w || G.edge v w)
  have hu : u ∈ U := List.mem_filter.mpr
    ⟨List.mem_finRange u, by simp [G.symm v u, e]⟩
  have smaller : (U.filter (G.edge u)).length < U.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨u, hu, by simp [G.loopless]⟩
  have absorb : (fun w => G.edge u w && (G.edge u w || G.edge v w)) = G.edge u := by
    funext w
    cases G.edge u w <;> rfl
  simpa only [U, List.filter_filter, absorb, degree, edgeNeighborhoodSize] using smaller

/-- No finite nontrivial graph with these two invariants attains ratio one. -/
theorem order_lt_domination_mul_maxEdge (hn : 0 < n) {t m : Nat}
    (ht : G.IsTotalDominationNumber t) (hm : G.IsMaxEdgeNeighborhood m) : n < t * m := by
  obtain ⟨D, _, _, hD⟩ := ht.1
  have weak := G.order_le_domination_mul_maxEdge ht hm
  have htpos : 0 < t := by
    cases t <;> simp_all
  have hmpos : 0 < m := by
    cases m <;> simp_all
  have bounded : n ≤ t * (m - 1) := by
    apply G.order_le_domination_mul_degreeBound ht
    intro x
    obtain ⟨y, _, he⟩ := hD x
    have h := G.degree_lt_incident_edge he
    have h' := hm.2 x y he
    omega
  exact Nat.lt_of_le_of_lt bounded (Nat.mul_lt_mul_of_pos_left (by omega) htpos)

private theorem least_witness {P : Nat → Prop} (ex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  classical
  have go : ∀ a, P a → ∃ u, P u ∧ ∀ b, P b → u ≤ b := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro ha
      by_cases h : ∃ b, b < a ∧ P b
      · obtain ⟨b, hba, hb⟩ := h
        exact ih b hba hb
      · exact ⟨a, ha, fun b hb => Nat.le_of_not_gt (fun hba => h ⟨b, hba, hb⟩)⟩
  obtain ⟨a, ha⟩ := ex
  exact go a ha

theorem centerCount_pos (hn : 0 < n) (hc : G.Connected) : 0 < G.centerCount := by
  classical
  let x : Fin n := ⟨0, hn⟩
  have uniform (L : List (Fin n)) : ∃ k, ∀ y ∈ L, G.Within k x y := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons y L ih =>
      obtain ⟨i, hi⟩ := hc x y
      obtain ⟨j, hj⟩ := ih
      refine ⟨max i j, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact G.within_mono hi (Nat.le_max_left ..)
      · exact G.within_mono (hj _ hz) (Nat.le_max_right ..)
  obtain ⟨k, hk⟩ := uniform (List.finRange n)
  obtain ⟨r, ⟨c, hcover⟩, minimal⟩ := least_witness (P := fun j => ∃ v, G.Covers v j)
    ⟨k, x, fun y => hk y (List.mem_finRange _)⟩
  have hcenter : G.IsCenter c := fun z j hz w => G.within_mono (hcover w) (minimal j ⟨z, hz⟩)
  unfold centerCount
  exact List.length_filter_pos_iff.mpr ⟨c, List.mem_finRange c, decide_eq_true hcenter⟩

theorem exists_neighbor (hn : 2 ≤ n) (hc : G.Connected) (x : Fin n) :
    ∃ y, G.edge x y = true := by
  have other : ∃ y : Fin n, x ≠ y := by
    by_cases hx : x.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro e
      have e' : x.val = 1 := congrArg Fin.val e
      omega
    · exact ⟨⟨0, by omega⟩, fun e => hx (congrArg Fin.val e)⟩
  obtain ⟨y, hxy⟩ := other
  obtain ⟨k, hwalk⟩ := hc x y
  cases k with
  | zero => exact False.elim (hxy hwalk)
  | succ k =>
    rcases hwalk with same | ⟨z, he, _⟩
    · exact False.elim (hxy same)
    · exact ⟨z, he⟩

/-- Both integer invariants are attained on every nontrivial connected graph. -/
theorem exists_invariants (hn : 2 ≤ n) (hc : G.Connected) :
    ∃ t m, G.IsTotalDominationNumber t ∧ G.IsMaxEdgeNeighborhood m := by
  let feasible (a : Nat) := ∃ D : List (Fin n), D.Nodup ∧ D.length = a ∧ G.TotallyDominates D
  have allDom : G.TotallyDominates (List.finRange n) := by
    intro x
    obtain ⟨y, e⟩ := G.exists_neighbor hn hc x
    exact ⟨y, List.mem_finRange y, e⟩
  obtain ⟨t, Dt, hmin⟩ := least_witness (P := feasible)
    ⟨n, List.finRange n, List.nodup_finRange n, List.length_finRange, allDom⟩
  have ht : G.IsTotalDominationNumber t :=
    ⟨Dt, fun D hd hD => hmin D.length ⟨D, hd, rfl, hD⟩⟩
  let deficit (a : Nat) := ∃ x y, G.edge x y = true ∧ n - G.edgeNeighborhoodSize x y = a
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨v, he⟩ := G.exists_neighbor hn hc u
  obtain ⟨a, ⟨x, y, hxy, hval⟩, hleast⟩ := least_witness (P := deficit)
    ⟨_, u, v, he, rfl⟩
  refine ⟨t, G.edgeNeighborhoodSize x y, ht, ⟨⟨x, y, hxy, rfl⟩, ?_⟩⟩
  intro i j hij
  have h := hleast (n - G.edgeNeighborhoodSize i j) ⟨i, j, hij, rfl⟩
  have h₁ := G.edgeNeighborhoodSize_le_order x y
  have h₂ := G.edgeNeighborhoodSize_le_order i j
  omega

end Graffiti255.Graph
