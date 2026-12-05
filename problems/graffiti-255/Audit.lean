import SharpConstant

#check Graffiti255.Graph.coefficient_one
#check Graffiti255.Rook.vertex_degree
#check Graffiti255.Rook.edge_neighborhood_size
#check Graffiti255.Rook.total_domination_number
#check Graffiti255.Rook.max_edge_neighborhood
#check Graffiti255.Sharp.every_graph_has_ratio
#check Graffiti255.Sharp.strict_approximants
#check Graffiti255.Sharp.rook_tends_to_one
#check Graffiti255.Sharp.coefficient_two_deficit
#check Graffiti255.Sharp.exact_excess
#check Graffiti255.Sharp.quantitative_excess
#check Graffiti255.Sharp.same_nineteen_edges
#check Graffiti255.Sharp.nineteen_edge_counts
#check Graffiti255.Sharp.sharp_constant_one
#check Graffiti255.Sharp.sharp_constant_one_diameter_two
#check Graffiti255.Sharp.real_counterexample

#print axioms Graffiti255.Sharp.sharp_constant_one
#print axioms Graffiti255.Sharp.sharp_constant_one_diameter_two
#print axioms Graffiti255.Sharp.real_counterexample
#print axioms Graffiti255.Sharp.strict_approximants
#print axioms Graffiti255.Sharp.rook_tends_to_one
#print axioms Graffiti255.Sharp.coefficient_two_deficit
#print axioms Graffiti255.Rook.edge_neighborhood_size
#print axioms Graffiti255.Rook.vertex_degree
#print axioms Graffiti255.Sharp.same_nineteen_edges
#print axioms Graffiti255.Sharp.nineteen_edge_counts
#print axioms Graffiti255.conjecture255_false

open Graffiti255.Sharp

example : AdmissibleOn (fun _ => True) (RealCut.ofRat 1) :=
  (sharp_constant_one _).mpr (fun _ h => h)

example : ¬ AdmissibleOn AllEccentricityTwo (RealCut.ofRat (1001/1000)) := by
  intro h
  have bad : (2001/2000 : Rat) < 1 :=
    (sharp_constant_one_diameter_two _).mp h (2001/2000) (by
      change (2001/2000 : Rat) < 1001/1000
      decide +kernel)
  exact (by decide +kernel : ¬(2001/2000 : Rat) < 1) bad
