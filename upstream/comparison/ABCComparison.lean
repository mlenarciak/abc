import ABCCompact
import ABCStandalone
import CutArc
import CutIncidence
import CutLaw
import CutRankLaw
import CutRigidity
import CutSpectrum
import CyclicBits
import CyclicRank
import CyclicScale
import DecoderArithmetic
import FiniteScale
import ForkBand
import ForkCuts
import ForkMenu
import ForkOscillation
import ForkPlane
import ForkPrice
import ForkRanks
import ForkRotate
import GroupedObstruction
import MomentMargin
import OverlapArch
import OverlapBound
import OverlapEnergy
import OverlapGlobal
import PanelReplacement
import PriceCuts
import PriceEuclidean
import PriceHeight
import PriceMinors
import PriceNoMenu
import PriceSharp
import PriceStability
import PriceTransfer
import PriceUniform
import ProbeReplacement
import ProbeVolume
import RankBlocks
import RankCost
import RankDegree
import RankTransfer
import RatioArch
import RatioBound
import RatioFinite
import RatioGlobal
import RatioGram
import RatioLimit
import RatioRotation
import RatioScale
import TwoSidedVolume
import WeightedCutFinite
import TangentStack
import WeightedTag

/-! Selected results on prices, ordinary ranks and determinant bounds. -/

#print axioms ABCHeight.CutArc.centre_max
#print axioms ABCHeight.CutArc.tag_no_gain
#print axioms ABCHeight.CutArc.strict_crossing
#print axioms ABCHeight.CutPrice.incidence
#print axioms ABCHeight.CutPrice.Law.linear_price
#print axioms ABCHeight.CutPrice.RankRule.classification
#print axioms ABCHeight.CutPrice.Law.single_cut
#print axioms ABCHeight.CutDual.Family.finite_cover
#print axioms ABCHeight.CutDual.Family.dual_iff
#print axioms ABCHeight.Cyclic.all_ranks
#print axioms ABCHeight.Cyclic.factor_rank
#print axioms ABCHeight.Cyclic.sharp_scalars
#print axioms ABCHeight.Decoder.small_marked
#print axioms ABCHeight.Decoder.eliminate
#print axioms ABCHeight.Decoder.marked_gain
#print axioms ABCHeight.Decoder.threshold
#print axioms ABCHeight.Cyclic.legal_height
#print axioms ABCHeight.Cyclic.size_exp
#print axioms ABCHeight.Cyclic.scalar_size
#print axioms ABCHeight.Cyclic.scalar_error
#print axioms ABCHeight.Cyclic.excess
#print axioms ABCHeight.Cuts.fork_band
#print axioms ABCHeight.Cuts.distinguish_cuts
#print axioms ABCHeight.Cuts.no_profile_menu
#print axioms ABCHeight.Cuts.spread_eventually
#print axioms ABCHeight.Cuts.not_rank_only
#print axioms ABCHeight.Cuts.no_plane_menu
#print axioms ABCHeight.Cuts.no_planar_rank_menu
#print axioms ABCHeight.Cuts.profile_both
#print axioms ABCHeight.Cuts.profile_ghz
#print axioms ABCHeight.Cuts.no_three_wire_menu
#print axioms ABCHeight.Grouped.alternatives
#print axioms ABCHeight.Grouped.hit_budget
#print axioms ABCHeight.Grouped.benchmark_scale
#print axioms ABCHeight.PolarMargin.affine
#print axioms ABCHeight.PolarMargin.critical
#print axioms ABCHeight.PolarMargin.boundary
#print axioms ABCHeight.PolarMargin.nine_percent
#print axioms ABCHeight.Ratio.Overlap.arch
#print axioms ABCHeight.Ratio.Menu.overlap_balance
#print axioms ABCHeight.Ratio.Menu.strict_entropy
#print axioms ABCHeight.Ratio.Overlap.tangent_exp
#print axioms ABCHeight.Ratio.Overlap.balance
#print axioms ProbeVolume.two_sided_replacement
#print axioms ABCHeight.Stability.single_iff_euclidean
#print axioms ABCHeight.Minors.rank_loss
#print axioms ABCHeight.Minors.minor_dvd
#print axioms ABCHeight.Cuts.no_menu
#print axioms ABCHeight.Stability.sharp
#print axioms ABCHeight.Stability.arch_iff_single
#print axioms ABCHeight.Minors.four_sites
#print axioms ABCHeight.Stability.arch_iff_uniform
#print axioms ProbeVolume.combined
#print axioms ProbeVolume.one_target
#print axioms ProbeVolume.budget
#print axioms ProbeVolume.rank_budget
#print axioms ABCHeight.Displacement.taylor_bound
#print axioms ABCHeight.Displacement.rank_displacement
#print axioms ABCHeight.Displacement.projected_displacement
#print axioms ABCHeight.Displacement.translation_bound
#print axioms ABCHeight.Displacement.degree_floor
#print axioms ABCHeight.Displacement.fixed_block
#print axioms ABCHeight.Displacement.triangular_choice
#print axioms ABCHeight.Displacement.transport_choice
#print axioms ABCHeight.Displacement.transport_bound
#print axioms ABCHeight.Ratio.arch_log
#print axioms ABCHeight.Ratio.cost_entropy
#print axioms ABCHeight.Ratio.Menu.rank_bound
#print axioms ABCHeight.Ratio.Menu.entropy_balance
#print axioms ABCHeight.Ratio.finite_log
#print axioms ABCHeight.Ratio.Data.balance
#print axioms ABCHeight.Ratio.gram_log
#print axioms ABCHeight.Ratio.rank_eventually
#print axioms ABCHeight.Ratio.limiting_le
#print axioms ABCHeight.Ratio.choose_rotation
#print axioms ABCHeight.Ratio.energy_scale
#print axioms ProbeVolume.two_sided
#print axioms ABCHeight.CutDual.finite_actual
#print axioms ABCHeight.CutDual.midpoint_cap
#print axioms ABCHeight.CutDual.long_mask
#print axioms ABCHeight.CutDual.mixed_cover
#print axioms ABCHeight.Tangent.lower
