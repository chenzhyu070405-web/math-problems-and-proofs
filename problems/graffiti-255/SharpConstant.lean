import RookFamily

/-! The optimal coefficient is one, including on self-centered graphs of
diameter two. The last theorem quantifies over real coefficients via the
standard Dedekind lower-cut model over Lean's signed rational numbers. -/

namespace Graffiti255.Sharp

/-- All vertices have eccentricity exactly two. -/
def AllEccentricityTwo {n : Nat} (G : Graph n) : Prop :=
  (∀ x, G.Covers x 2) ∧ (∀ x, ¬ G.Covers x 1)

noncomputable def ratio {n : Nat} (G : Graph n) (t m : Nat) : Rat :=
  ((t * m : Nat) : Rat) / (G.centerCount : Rat)

/-- The strict inequality also records nonattainment of the infimum. -/
theorem one_lt_ratio {n t m : Nat} (G : Graph n) (hn : 2 ≤ n)
    (hc : G.Connected) (ht : G.IsTotalDominationNumber t)
    (hm : G.IsMaxEdgeNeighborhood m) : 1 < ratio G t m := by
  have hpos := G.centerCount_pos (by omega) hc
  have hposQ : (0 : Rat) < (G.centerCount : Rat) := by exact_mod_cast hpos
  have h : G.centerCount < t * m :=
    Nat.lt_of_le_of_lt G.centerCount_le_order (G.order_lt_domination_mul_maxEdge (by omega) ht hm)
  apply (Rat.lt_div_iff hposQ).2
  simpa only [Rat.one_mul] using (Rat.natCast_lt_natCast.mpr h)

/-- The invariant specification in the inequalities has witnesses on every
graph in the stated domain. -/
theorem every_graph_has_ratio {n : Nat} (G : Graph n) (hn : 2 ≤ n) (hc : G.Connected) :
    ∃ t m, G.IsTotalDominationNumber t ∧ G.IsMaxEdgeNeighborhood m ∧ 1 < ratio G t m := by
  obtain ⟨t, m, ht, hm⟩ := G.exists_invariants hn hc
  exact ⟨t, m, ht, hm, one_lt_ratio G hn hc ht hm⟩

private theorem ratio_lt_of_cross {r : Rat} {N A : Nat} (hN : 0 < N)
    (cross : (A : Int) * r.den < r.num * (N : Int)) : (A : Rat) / (N : Rat) < r := by
  have hden : (0 : Rat) < (r.den : Rat) := by exact_mod_cast r.den_pos
  have hsize : (0 : Rat) < (N : Rat) := by exact_mod_cast hN
  have hrepr : (r.num : Rat) / (r.den : Rat) = r := by
    simpa only [Rat.divInt_eq_div, Rat.intCast_natCast] using Rat.num_divInt_den r
  rw [← hrepr]
  apply (Rat.lt_div_iff hden).2
  rw [show (A : Rat) / (N : Rat) * (r.den : Rat) = (A : Rat) * (r.den : Rat) / (N : Rat) by
    simp only [Rat.div_def]; grind]
  apply (Rat.div_lt_iff hsize).2
  exact_mod_cast cross

/-- An explicit modulus: every index k ≥ 4 den(r) + 2 suffices for r > 1. -/
theorem rook_tail_lt (r : Rat) (hr : 1 < r) (k : Nat) (large : 4*r.den+2 ≤ k) :
    ratio (Rook.graph k) (k+1) (2*(k*k)+2*k) < r := by
  have hk : 2 ≤ k := by omega
  have near : r.den * ((k+1)*(2*(k*k)+2*k)) < (r.den+1) * Rook.order k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le large
    unfold Rook.order
    grind
  have numerator : (r.den : Int) < r.num := by simpa [Rat.lt_iff] using hr
  have positive : 0 ≤ r.num := by omega
  have integral : (k+1)*(2*(k*k)+2*k)*r.den < r.num.toNat * Rook.order k := by
    calc
      _ = r.den * ((k+1)*(2*(k*k)+2*k)) := Nat.mul_comm ..
      _ < (r.den+1) * Rook.order k := near
      _ ≤ r.num.toNat * Rook.order k := Nat.mul_le_mul_right _ (by omega)
  unfold ratio
  rw [Rook.center_count hk]
  apply ratio_lt_of_cross (by simp [Rook.order])
  rw [← Int.toNat_of_nonneg positive]
  exact_mod_cast integral

theorem rook_ratio_lt (r : Rat) (hr : 1 < r) :
    ∃ k, 2 ≤ k ∧ ratio (Rook.graph k) (k+1) (2*(k*k)+2*k) < r :=
  ⟨4*r.den+2, by omega, rook_tail_lt r hr _ (Nat.le_refl _)⟩

/-- Rational epsilon formulation of convergence of the whole sequence, from above. -/
theorem rook_tends_to_one (ε : Rat) (hε : 0 < ε) :
    ∃ K, ∀ k, K ≤ k → 1 < ratio (Rook.graph k) (k+1) (2*(k*k)+2*k) ∧
      ratio (Rook.graph k) (k+1) (2*(k*k)+2*k) < 1+ε := by
  let r : Rat := 1+ε
  have hr : 1 < r := by dsimp [r]; grind
  refine ⟨4*r.den+2, ?_⟩
  intro k large
  have hk : 2 ≤ k := by omega
  have hn : 2 ≤ Rook.order k := by unfold Rook.order; omega
  exact ⟨one_lt_ratio _ hn (Rook.connected k) (Rook.total_domination_number hk)
    (Rook.max_edge_neighborhood hk), rook_tail_lt r hr k large⟩

/-- Reusable graph-level version of sharpness, with the two exact invariants
and diameter/eccentricity witnesses in the same existential statement. -/
theorem strict_approximants (r : Rat) (hr : 1 < r) :
    ∃ (n : Nat) (G : Graph n) (t m : Nat), 2 ≤ n ∧ G.Connected ∧ AllEccentricityTwo G ∧
      G.centerCount = n ∧ G.IsTotalDominationNumber t ∧ G.IsMaxEdgeNeighborhood m ∧
      ratio G t m < r := by
  obtain ⟨k, hk, h⟩ := rook_ratio_lt r hr
  refine ⟨Rook.order k, Rook.graph k, k+1, 2*(k*k)+2*k,
    ?_, Rook.connected k, ⟨Rook.covers_two, Rook.no_radius_one hk⟩,
    Rook.center_count hk, Rook.total_domination_number hk, Rook.max_edge_neighborhood hk, h⟩
  unfold Rook.order
  omega

abbrev rook19 : Graph 19 := Rook.graph 2

/-- The case k=2 has exactly the edges of the original 19-vertex certificate,
even with the original labels. -/
theorem same_nineteen_edges :
    ∀ x y : Fin 19, rook19.edge x y = witness.edge x y := by decide

/-- Each undirected edge in the original graph, listed once in increasing order. -/
def nineteenEdges : List (Fin 19 × Fin 19) :=
  (List.finRange 19).flatMap fun x =>
    ((List.finRange 19).filter fun y => decide (x < y) && witness.edge x y).map (fun y => (x,y))

noncomputable def nineteenCount (s : Nat) : Nat :=
  (nineteenEdges.filter fun e => decide (witness.edgeNeighborhoodSize e.1 e.2 = s)).length

theorem nineteen_edge_counts :
    nineteenEdges.length = 66 ∧ nineteenCount 11 = 34 ∧ nineteenCount 12 = 32 := by
  decide +kernel

/-- Integer form of the numerator of the excess above one in equation (3). -/
theorem exact_excess (k : Nat) :
    (k+1)*(2*(k*k)+2*k) + 1 = Rook.order k + (4*(k*k)+k) := by
  unfold Rook.order
  grind

/-- The ratio is less than 1 + 3/k, with denominators cleared. -/
theorem quantitative_excess {k : Nat} (hk : 2 ≤ k) :
    k*((k+1)*(2*(k*k)+2*k)) < (k+3)*Rook.order k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold Rook.order
  grind

/-- The additive deficit in the original coefficient-two bound on H_k. -/
theorem coefficient_two_deficit {k : Nat} (hk : 2 ≤ k) :
    2 * (Rook.graph k).centerCount =
      (k+1) * (2*(k*k)+2*k) + (2*(k*k)*(k-2)+2) := by
  rw [Rook.center_count hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Rook.order, Nat.add_sub_cancel_left]
  grind

/-- A real number in the Dedekind model: an inhabited proper downward-closed
set of rationals with no greatest member. No real arithmetic library is needed. -/
structure RealCut where
  below : Rat → Prop
  inhabited : ∃ r, below r
  proper : ∃ r, ¬below r
  downward : ∀ {r s}, r ≤ s → below s → below r
  rounded : ∀ {r}, below r → ∃ s, below s ∧ r < s

namespace RealCut

/-- Inclusion of the lower sets is the order on real cuts. -/
instance : LE RealCut where
  le x y := ∀ r, x.below r → y.below r

def ofRat (v : Rat) : RealCut where
  below r := r < v
  inhabited := ⟨v-1, by grind⟩
  proper := ⟨v, by grind⟩
  downward := by intro r s hrs hsv; grind
  rounded := by intro r hr; exact ⟨(r+v)/2, by grind, by grind⟩

end RealCut

/-- The existential clause of the main theorem for an arbitrary real c > 1.
Membership of a rational in its lower cut means strict inequality with c. -/
theorem real_counterexample (c : RealCut) (above : c.below 1) :
    ∃ k, 2 ≤ k ∧ c.below (ratio (Rook.graph k) (k+1) (2*(k*k)+2*k)) := by
  obtain ⟨s, hs, greater⟩ := c.rounded above
  obtain ⟨k, hk, close⟩ := rook_ratio_lt s greater
  exact ⟨k, hk, c.downward (Rat.le_of_lt close) hs⟩

/-- A real coefficient c is admissible on S exactly when it lies below the
rational ratio of every graph in S. The center is nonempty by Graph.centerCount_pos,
and both invariants exist by Graph.exists_invariants. -/
def AdmissibleOn (S : {n : Nat} → Graph n → Prop) (c : RealCut) : Prop :=
  ∀ (n : Nat) (G : Graph n), 2 ≤ n → G.Connected → S G → ∀ t m,
    G.IsTotalDominationNumber t → G.IsMaxEdgeNeighborhood m →
    c ≤ RealCut.ofRat (ratio G t m)

private theorem optimal_on (S : {n : Nat} → Graph n → Prop)
    (contains : ∀ k, 2 ≤ k → S (Rook.graph k)) (c : RealCut) :
    AdmissibleOn S c ↔ c ≤ RealCut.ofRat 1 := by
  constructor
  · intro valid r member
    obtain ⟨s, hs, hrs⟩ := c.rounded member
    change r < 1
    by_cases high : 1 < s
    · obtain ⟨k, hk, close⟩ := rook_ratio_lt s high
      have size : 2 ≤ Rook.order k := by unfold Rook.order; omega
      have bound := valid (Rook.order k) (Rook.graph k) size (Rook.connected k) (contains k hk)
        (k+1) (2*(k*k)+2*k) (Rook.total_domination_number hk) (Rook.max_edge_neighborhood hk)
      have lower : s < ratio (Rook.graph k) (k+1) (2*(k*k)+2*k) := bound s hs
      exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt lower)) close)
    · grind
  · intro h n G hn hc _ t m ht hm r hr
    have h₁ : r < 1 := h r hr
    have h₂ := one_lt_ratio G hn hc ht hm
    change r < ratio G t m
    grind

/-- For all real coefficients c, admissibility is equivalent to c ≤ 1. -/
theorem sharp_constant_one (c : RealCut) :
    AdmissibleOn (fun _ => True) c ↔ c ≤ RealCut.ofRat 1 :=
  optimal_on (fun _ => True) (by simp) c

/-- The same optimality statement on the smaller class with every eccentricity two. -/
theorem sharp_constant_one_diameter_two (c : RealCut) :
    AdmissibleOn AllEccentricityTwo c ↔ c ≤ RealCut.ofRat 1 :=
  optimal_on AllEccentricityTwo
    (fun _ hk => ⟨Rook.covers_two, Rook.no_radius_one hk⟩) c

end Graffiti255.Sharp
