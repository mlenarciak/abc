import TriangleAudit

/- Display selected definitions and theorem statements without printing proof terms. -/

#eval IO.println "The abc inequality and 120-degree triangles\n===========================================\n"
#print Iut.ClassicalABC
#print Triangle.S
#print Triangle.T
#print TriangleForward.Q
#print TriangleForward.G
#print Triangle.Criterion
#print TriangleKernel.F
#print FreshFactor.sf
#print TriangleArticle.Family
#print TriangleArticle.H
#print TriangleArticle.R
#print TriangleArticle.lower
#print TriangleArticle.upper
#print TriangleArticle.Estimate

#check @Triangle.classicalABC_iff
#check @TriangleArticle.classicalABC_iff
#check @TriangleArticle.full_cubic_iff
#check @TriangleArticle.forward
#check @TriangleArticle.reverse
#check @TriangleArticle.Family.radical_exact
#check @TriangleArticle.Endpoint.all_log_powers
#check @TriangleArticle.Endpoint.all_denominators

#eval IO.println "\n\nA sharp radical bound for 120-degree triangles\n==============================================\n"
#print Carrier.a
#print Carrier.b
#print Carrier.L
#print SharpTriangle.d
#print SharpTriangle.x
#print SharpTriangle.y
#print SharpTriangle.W
#print SharpTriangle.M
#print SharpTriangle.P
#print SharpTriangle.Allowed
#print SharpTriangle.Five
#print SharpTriangle.Miss
#print SharpTriangle.Candidates
#print SharpTriangle.Listed

#check @SharpTriangle.exact_product
#check @SharpTriangle.sharp
#check @SharpTriangle.equality_iff
#check @SharpTriangle.outside_first
#check @SharpTriangle.next_attained
#check @SharpTriangle.classification
#check @SharpTriangle.of_candidates
#check @SharpTriangle.census
#check @SharpTriangle.census_five

#eval IO.println "\n\nCounting all exceptions\n=======================\n"
#print TriangleCount.Small
#print TriangleCount.exceptions
#print TriangleCount.sums

#check @TriangleCount.count
#check @TriangleCount.sum_estimate
#check @TriangleCount.triangle_estimate
#check @TriangleCount.endpoint_count
#check @TriangleCount.delta_count

#eval IO.println "\n\nSquare classes in a family of 120-degree triangles\n==================================================\n"
#print FourMarks.mark
#print TriangleArticle.Recurrence.mark

#check @FourMarks.no_four
#check @FourMarks.no_twice
#check @FourMarks.three_cofactors
#check @FourMarks.odd_minimum
#check @FourMarks.even_minimum
#check @FourMarks.odd_at_bound
#check @FourMarks.even_at_bound
#check @FourMarks.odd_attained
#check @FourMarks.even_attained
#check @TriangleArticle.Family.odd_support
#check @TriangleArticle.Recurrence.iterate
#check @TriangleArticle.Recurrence.ceiling
#check @TriangleArticle.Recurrence.three_sequences

#eval IO.println "\n\nThe prescribed family\n=====================\n"
#print TriangleArticle.Prescribed.Pair
#print TriangleArticle.Prescribed.Image
#print TriangleArticle.Prescribed.period
#print TriangleArticle.Prescribed.Aligned
#print TriangleArticle.Prescribed.Restricted
#print TriangleArticle.Prescribed.Test
#print TriangleArticle.Prescribed.Witness
#print TriangleArticle.Prescribed.ratio

#check @TriangleArticle.Prescribed.classicalABC_iff
#check @TriangleArticle.Prescribed.logarithmic_endpoint
#check @TriangleArticle.Prescribed.Restricted.clean
#check @TriangleArticle.Prescribed.Restricted.support
#check @TriangleArticle.Prescribed.Restricted.growth
#check @TriangleArticle.SmallResidues.squarefree_lower

#eval IO.println "\n\nThe abc inequality for powers of the Eisenstein norm\n====================================================\n"
#print EisensteinPower.Lower
#print EisensteinPower.Estimate
#print EisensteinPower.UniformEstimate

#check @EisensteinPower.classicalABC_iff
#check @EisensteinPower.classicalABC_iff_uniform
#check @EisensteinPower.simultaneous_endpoint
#check @EisensteinPower.fixed_endpoint

#eval IO.println "\n\nSquare class on both families\n=============================\n"
#print TriangleArticle.Scale.weight
#print TriangleArticle.Scale.Condition

#check @TriangleArticle.Scale.squeeze
#check @TriangleArticle.Scale.classicalABC_iff
#check @TriangleArticle.Scale.restricted_iff
#check @TriangleArticle.Scale.logarithmic_endpoint

#eval IO.println "\n\nPointwise bounds, counting, tripling and logistic sampling\n==========================================================\n"
#print SharpTriangle.excess
#print TriangleCount.cutoff
#print TriangleCount.recover
#print TriangleCount.shell
#print TriangleCount.Logistic.F
#print TriangleCount.Logistic.cost
#print TriangleCount.Logistic.dist
#check @TriangleNote.three_in_product
#check @TriangleNote.radical_sum
#check @TriangleNote.power_sum
#check @TriangleNote.triangle_sum
#check @TriangleNote.threshold
#check @SharpTriangle.product_excess
#check @SharpTriangle.excess_eq
#check @SharpTriangle.ratio_eq
#check @SharpTriangle.second_equality_iff
#check @SharpTriangle.first_beyond
#check @TriangleCount.Dual.select_large
#check @TriangleCount.subset_with_cutoff
#check @TriangleCount.count_with_cutoff
#check @TriangleArticle.Recurrence.triple_chord
#check @TriangleArticle.Recurrence.triple_coordinates
#check @TriangleCount.Dual.upper
#check @TriangleCount.sum_height
#check @TriangleCount.one_sum_ratio
#check @TriangleCount.hit_gain
#check @TriangleCount.from_small
#check @TriangleCount.ordered
#check @TriangleCount.lower_subset
#check @TriangleCount.count_lower
#check @TriangleCount.count_hits
#check @TriangleCount.shell_pos
#check @TriangleCount.shell_height
#check @TriangleCount.shell_miss
#check @TriangleCount.shell_growth
#check @TriangleCount.shell_count
#check @TriangleCount.Logistic.symm
#check @TriangleCount.Logistic.mean_distance
#check @TriangleCount.Logistic.many_near

#eval IO.println "\n\nSpacing on conics\n=================\n"
#print TriangleCount.Valid
#print TriangleCount.key
#print TriangleCount.triple
#print TriangleCount.mixed
#print TriangleCount.defect
#print TriangleCount.label
#print TriangleCount.chordX
#print TriangleCount.chordY
#print TriangleCount.chord
#check @TriangleCount.chord_bounds
#check @TriangleCount.chord_spacing
#check @TriangleCount.chord_class
#check @TriangleCount.conic_chord
