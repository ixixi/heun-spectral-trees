module

import HeunSpectralTrees
import all HeunSpectralTrees.Band.Compact
import all HeunSpectralTrees.Band.Exterior
import all HeunSpectralTrees.Finite.Block05
import all HeunSpectralTrees.Finite.Block06
import all HeunSpectralTrees.Finite.Block07
import all HeunSpectralTrees.Finite.Block08
import all HeunSpectralTrees.Finite.Block09
import all HeunSpectralTrees.Finite.Block10
import all HeunSpectralTrees.Finite.BoxCost
import all HeunSpectralTrees.Finite.BoxPhase
import all HeunSpectralTrees.Finite.BoxPlan
import all HeunSpectralTrees.Finite.BoxPolynomial
import all HeunSpectralTrees.Finite.BoxProducts
import all HeunSpectralTrees.Finite.BoxRadius
import all HeunSpectralTrees.Finite.BoxRatios
import all HeunSpectralTrees.Finite.BoxSound
import all HeunSpectralTrees.Finite.HighAngle
import all HeunSpectralTrees.Finite.HighFrames
import all HeunSpectralTrees.Finite.HighProfiles
import all HeunSpectralTrees.Finite.HighReference
import all HeunSpectralTrees.Finite.HighTurn
import all HeunSpectralTrees.Finite.LowAxis
import all HeunSpectralTrees.Finite.LowAxisIntegrable
import all HeunSpectralTrees.Finite.LowBandLimit
import all HeunSpectralTrees.Finite.LowFlux
import all HeunSpectralTrees.Finite.LowFluxJump
import all HeunSpectralTrees.Finite.LowFluxLimit
import all HeunSpectralTrees.Finite.LowNormalization
import all HeunSpectralTrees.Finite.LowPrimitive
import all HeunSpectralTrees.Finite.LowSector
import all HeunSpectralTrees.Finite.LowSectorArea
import all HeunSpectralTrees.Finite.LowSectorIntegral
import all HeunSpectralTrees.Finite.LowShoreCycle
import all HeunSpectralTrees.Finite.LowSides
import all HeunSpectralTrees.Finite.LowStokes
import all HeunSpectralTrees.Finite.LowTrace
import all HeunSpectralTrees.Finite.LowUpper
import all HeunSpectralTrees.Finite.Row0Part000
import all HeunSpectralTrees.Finite.Row0Part001
import all HeunSpectralTrees.Finite.Row0Part002
import all HeunSpectralTrees.Finite.Row0Part003
import all HeunSpectralTrees.Finite.Row0Part004
import all HeunSpectralTrees.Finite.Row0Part005
import all HeunSpectralTrees.Finite.Row0Part006
import all HeunSpectralTrees.Finite.Row0Part007
import all HeunSpectralTrees.Finite.Row0Part008
import all HeunSpectralTrees.Finite.Row0Part009
import all HeunSpectralTrees.Finite.Row0Part010
import all HeunSpectralTrees.Finite.Row0Part011
import all HeunSpectralTrees.Finite.Row0Part012
import all HeunSpectralTrees.Finite.Row0Part013
import all HeunSpectralTrees.Finite.Row0Part014
import all HeunSpectralTrees.Finite.Row0Part015
import all HeunSpectralTrees.Finite.Row0Part016
import all HeunSpectralTrees.Finite.Row0Part017
import all HeunSpectralTrees.Finite.Row0Part018
import all HeunSpectralTrees.Finite.Row0Part019
import all HeunSpectralTrees.Finite.Row0Part020
import all HeunSpectralTrees.Finite.Row0Part021
import all HeunSpectralTrees.Finite.Row1Part000
import all HeunSpectralTrees.Finite.Row1Part001
import all HeunSpectralTrees.Finite.Row1Part002
import all HeunSpectralTrees.Finite.Row1Part003
import all HeunSpectralTrees.Finite.Row1Part004
import all HeunSpectralTrees.Finite.Row1Part005
import all HeunSpectralTrees.Finite.Row1Part006
import all HeunSpectralTrees.Finite.Row1Part007
import all HeunSpectralTrees.Finite.Row1Part008
import all HeunSpectralTrees.Finite.Row1Part009
import all HeunSpectralTrees.Finite.Row1Part010
import all HeunSpectralTrees.Finite.Row1Part011
import all HeunSpectralTrees.Finite.Row1Part012
import all HeunSpectralTrees.Finite.Row1Part013
import all HeunSpectralTrees.Finite.Row1Part014
import all HeunSpectralTrees.Finite.Row1Part015
import all HeunSpectralTrees.Finite.Row1Part016
import all HeunSpectralTrees.Finite.Row1Part017
import all HeunSpectralTrees.Finite.Row1Part018
import all HeunSpectralTrees.Finite.Row1Part019
import all HeunSpectralTrees.Finite.Row1Part020
import all HeunSpectralTrees.Finite.Row1Part021
import all HeunSpectralTrees.Finite.Row1Part022
import all HeunSpectralTrees.Finite.Row1Part023
import all HeunSpectralTrees.Finite.Row1Part024
import all HeunSpectralTrees.Finite.Row1Part025
import all HeunSpectralTrees.Finite.Row1Part026
import all HeunSpectralTrees.Finite.Row1Part027
import all HeunSpectralTrees.Finite.Row1Part028
import all HeunSpectralTrees.Finite.Row1Part029
import all HeunSpectralTrees.Finite.Row1Part030
import all HeunSpectralTrees.Finite.Row1Part031
import all HeunSpectralTrees.Finite.Row1Part032
import all HeunSpectralTrees.Finite.Row1Part033
import all HeunSpectralTrees.Finite.Row1Part034
import all HeunSpectralTrees.Finite.Row1Part035
import all HeunSpectralTrees.Finite.Row1Part036
import all HeunSpectralTrees.Finite.Row1Part037
import all HeunSpectralTrees.Finite.Row1Part038
import all HeunSpectralTrees.Finite.Row1Part039
import all HeunSpectralTrees.Finite.Row1Part040
import all HeunSpectralTrees.Finite.Row1Part041
import all HeunSpectralTrees.Finite.Row2Part000
import all HeunSpectralTrees.Finite.Row2Part001
import all HeunSpectralTrees.Finite.Row2Part002
import all HeunSpectralTrees.Finite.Row2Part003
import all HeunSpectralTrees.Finite.Row2Part004
import all HeunSpectralTrees.Finite.Row2Part005
import all HeunSpectralTrees.Finite.Row2Part006
import all HeunSpectralTrees.Finite.Row2Part007
import all HeunSpectralTrees.Finite.Row2Part008
import all HeunSpectralTrees.Finite.Row2Part009
import all HeunSpectralTrees.Finite.Row2Part010
import all HeunSpectralTrees.Finite.Row2Part011
import all HeunSpectralTrees.Finite.Row2Part012
import all HeunSpectralTrees.Finite.Row2Part013
import all HeunSpectralTrees.Finite.Row2Part014
import all HeunSpectralTrees.Finite.Row2Part015
import all HeunSpectralTrees.Finite.Row2Part016
import all HeunSpectralTrees.Finite.Row2Part017
import all HeunSpectralTrees.Finite.Row2Part018
import all HeunSpectralTrees.Finite.Row2Part019
import all HeunSpectralTrees.Finite.Row2Part020
import all HeunSpectralTrees.Finite.Row2Part021
import all HeunSpectralTrees.Finite.Row2Part022
import all HeunSpectralTrees.Finite.Row2Part023
import all HeunSpectralTrees.Finite.Row2Part024
import all HeunSpectralTrees.Finite.Row2Part025
import all HeunSpectralTrees.Finite.Row2Part026
import all HeunSpectralTrees.Finite.Row2Part027
import all HeunSpectralTrees.Finite.Row2Part028
import all HeunSpectralTrees.Finite.Row2Part029
import all HeunSpectralTrees.Finite.Row2Part030
import all HeunSpectralTrees.Geometry.AffineCost
import all HeunSpectralTrees.Geometry.Ascent
import all HeunSpectralTrees.Geometry.Chart
import all HeunSpectralTrees.Geometry.Disk
import all HeunSpectralTrees.Geometry.DiskProfile
import all HeunSpectralTrees.Geometry.FlatLower
import all HeunSpectralTrees.Geometry.FlatUpper
import all HeunSpectralTrees.Geometry.HeightCost
import all HeunSpectralTrees.Geometry.LevelCrossing
import all HeunSpectralTrees.Geometry.LocalCompare
import all HeunSpectralTrees.Geometry.NoTip
import all HeunSpectralTrees.Geometry.PlaneRegular
import all HeunSpectralTrees.Geometry.Profile
import all HeunSpectralTrees.Geometry.Radial
import all HeunSpectralTrees.Geometry.Segment
import all HeunSpectralTrees.Geometry.Shortcut
import all HeunSpectralTrees.Geometry.Slices
import all HeunSpectralTrees.Geometry.Stability
import all HeunSpectralTrees.Geometry.Switch
import all HeunSpectralTrees.LowContact.After
import all HeunSpectralTrees.LowContact.Chord
import all HeunSpectralTrees.LowContact.ChordMean
import all HeunSpectralTrees.LowContact.Comparison
import all HeunSpectralTrees.LowContact.Compensate
import all HeunSpectralTrees.LowContact.Exclusion
import all HeunSpectralTrees.LowContact.FinitePieces
import all HeunSpectralTrees.LowContact.First
import all HeunSpectralTrees.LowContact.Four
import all HeunSpectralTrees.LowContact.Interior
import all HeunSpectralTrees.LowContact.Kernel
import all HeunSpectralTrees.LowContact.Lifts
import all HeunSpectralTrees.LowContact.Near
import all HeunSpectralTrees.LowContact.PieceFormula
import all HeunSpectralTrees.LowContact.Pieces
import all HeunSpectralTrees.LowContact.Radial
import all HeunSpectralTrees.LowContact.Scaling
import all HeunSpectralTrees.LowContact.Sheet
import all HeunSpectralTrees.LowContact.Strict
import all HeunSpectralTrees.LowContact.Tail
import all HeunSpectralTrees.LowContact.Triple
import all HeunSpectralTrees.LowContact.Width
import all HeunSpectralTrees.LowRadial.AxesHull
import all HeunSpectralTrees.LowRadial.FieldLimit
import all HeunSpectralTrees.LowRadial.FixedMotion
import all HeunSpectralTrees.LowRadial.Initial
import all HeunSpectralTrees.LowRadial.Interpolation
import all HeunSpectralTrees.LowRadial.Leading
import all HeunSpectralTrees.LowRadial.Lengths
import all HeunSpectralTrees.LowRadial.PathContacts
import all HeunSpectralTrees.LowRadial.PathGerms
import all HeunSpectralTrees.LowRadial.Ratio
import all HeunSpectralTrees.LowRadial.RatioKernel
import all HeunSpectralTrees.LowRadial.Rho
import all HeunSpectralTrees.LowRadial.Rigidity
import all HeunSpectralTrees.LowRadial.Segments
import all HeunSpectralTrees.LowRadial.StarRank
import all HeunSpectralTrees.LowRadial.SupportMass
import all HeunSpectralTrees.LowRadial.SymmetricTrace
import all HeunSpectralTrees.LowRadial.Trace
import all HeunSpectralTrees.Main.Admissible
import all HeunSpectralTrees.Main.ConvergentBranch
import all HeunSpectralTrees.Main.FrozenTrace
import all HeunSpectralTrees.Main.Inversion
import all HeunSpectralTrees.Main.Laplacian
import all HeunSpectralTrees.Main.LogAtom
import all HeunSpectralTrees.Main.MomentFormula
import all HeunSpectralTrees.Main.Product
import all HeunSpectralTrees.Main.RadialBeta
import all HeunSpectralTrees.Main.RadialIntegral
import all HeunSpectralTrees.Main.RayConvolution
import all HeunSpectralTrees.Main.RayTest
import all HeunSpectralTrees.Main.Recovery
import all HeunSpectralTrees.Main.TreeComponent
import all HeunSpectralTrees.Main.TreeTest
import all HeunSpectralTrees.Main.WeakMoments
import all HeunSpectralTrees.Periods.BarTest
import all HeunSpectralTrees.Periods.BlendSeries
import all HeunSpectralTrees.Periods.Chord
import all HeunSpectralTrees.Periods.Coefficient
import all HeunSpectralTrees.Periods.ContourSeries
import all HeunSpectralTrees.Periods.Deform
import all HeunSpectralTrees.Periods.HarmonicGap
import all HeunSpectralTrees.Periods.Identify
import all HeunSpectralTrees.Periods.Lift
import all HeunSpectralTrees.Periods.PFBound
import all HeunSpectralTrees.Periods.PathPF
import all HeunSpectralTrees.Periods.PoleMoment
import all HeunSpectralTrees.Periods.PullTest
import all HeunSpectralTrees.Periods.Radial
import all HeunSpectralTrees.Periods.Shift
import all HeunSpectralTrees.Periods.StarCoefficients
import all HeunSpectralTrees.Periods.TransportedPF
import all HeunSpectralTrees.Phase.Coverage
import all HeunSpectralTrees.Phase.Forms
import all HeunSpectralTrees.Phase.Interpolation
import all HeunSpectralTrees.Phase.Moments
import all HeunSpectralTrees.Phase.Odd
import all HeunSpectralTrees.Phase.Packed
import all HeunSpectralTrees.Phase.Packed0
import all HeunSpectralTrees.Phase.Packed1
import all HeunSpectralTrees.Phase.Packed2
import all HeunSpectralTrees.Phase.Packed3
import all HeunSpectralTrees.Phase.Quadrature
import all HeunSpectralTrees.Phase.Remainder
import all HeunSpectralTrees.Phase.Rounded
import all HeunSpectralTrees.Phase.Single
import all HeunSpectralTrees.Phase.SingleKernel
import all HeunSpectralTrees.Selection.AELimits
import all HeunSpectralTrees.Selection.ActiveSupport
import all HeunSpectralTrees.Selection.ChartAscent
import all HeunSpectralTrees.Selection.ChartAuxiliary
import all HeunSpectralTrees.Selection.ChartChord
import all HeunSpectralTrees.Selection.ChartDistribution
import all HeunSpectralTrees.Selection.ChartEnvelope
import all HeunSpectralTrees.Selection.ChartEquation
import all HeunSpectralTrees.Selection.ChartPath
import all HeunSpectralTrees.Selection.ChartPole
import all HeunSpectralTrees.Selection.ChartPositive
import all HeunSpectralTrees.Selection.ChartPuncture
import all HeunSpectralTrees.Selection.ChartValue
import all HeunSpectralTrees.Selection.ChartWeakGradient
import all HeunSpectralTrees.Selection.CompactTest
import all HeunSpectralTrees.Selection.Compactness
import all HeunSpectralTrees.Selection.Continuation
import all HeunSpectralTrees.Selection.DiskLimit
import all HeunSpectralTrees.Selection.EigenLimit
import all HeunSpectralTrees.Selection.Essential
import all HeunSpectralTrees.Selection.Exclusion
import all HeunSpectralTrees.Selection.FiniteSlope
import all HeunSpectralTrees.Selection.FlatEnvelope
import all HeunSpectralTrees.Selection.GlobalEnvelope
import all HeunSpectralTrees.Selection.GlueCauchy
import all HeunSpectralTrees.Selection.GlueCutoff
import all HeunSpectralTrees.Selection.GlueHoles
import all HeunSpectralTrees.Selection.GluePole
import all HeunSpectralTrees.Selection.GlueSegment
import all HeunSpectralTrees.Selection.LineContinuation
import all HeunSpectralTrees.Selection.Propagation
import all HeunSpectralTrees.Selection.Test
import all HeunSpectralTrees.Selection.Weak
import all HeunSpectralTrees.Spatial.Difference
import all HeunSpectralTrees.Spatial.Errors
import all HeunSpectralTrees.Spatial.PolyIntegral
import all HeunSpectralTrees.Spatial.Polynomial
import all HeunSpectralTrees.Velocity.Energy
import all HeunSpectralTrees.Velocity.LogEnd
import all HeunSpectralTrees.Velocity.Mixed

#check HeunSpectralTrees.Periods.iteratedDeriv_eval
#print HeunSpectralTrees.Periods.iteratedDeriv_eval
#print axioms HeunSpectralTrees.Periods.iteratedDeriv_eval

#check HeunSpectralTrees.Periods.contour_coefficient
#print HeunSpectralTrees.Periods.contour_coefficient
#print axioms HeunSpectralTrees.Periods.contour_coefficient

#check HeunSpectralTrees.Periods.contour_summand
#print HeunSpectralTrees.Periods.contour_summand
#print axioms HeunSpectralTrees.Periods.contour_summand

#check HeunSpectralTrees.Periods.harmonic_gap
#print HeunSpectralTrees.Periods.harmonic_gap
#print axioms HeunSpectralTrees.Periods.harmonic_gap

#check HeunSpectralTrees.Periods.two_branch_gap
#print HeunSpectralTrees.Periods.two_branch_gap
#print axioms HeunSpectralTrees.Periods.two_branch_gap

#check HeunSpectralTrees.Periods.measure_eq_of_germ
#print HeunSpectralTrees.Periods.measure_eq_of_germ
#print axioms HeunSpectralTrees.Periods.measure_eq_of_germ

#check HeunSpectralTrees.Periods.measure_eq_of_exterior
#print HeunSpectralTrees.Periods.measure_eq_of_exterior
#print axioms HeunSpectralTrees.Periods.measure_eq_of_exterior

#check HeunSpectralTrees.Periods.unique_on_auxiliary_locus
#print HeunSpectralTrees.Periods.unique_on_auxiliary_locus
#print axioms HeunSpectralTrees.Periods.unique_on_auxiliary_locus

#check HeunSpectralTrees.Periods.unique_on_segment
#print HeunSpectralTrees.Periods.unique_on_segment
#print axioms HeunSpectralTrees.Periods.unique_on_segment

#check HeunSpectralTrees.Periods.unique_exterior_on_segment
#print HeunSpectralTrees.Periods.unique_exterior_on_segment
#print axioms HeunSpectralTrees.Periods.unique_exterior_on_segment

#check HeunSpectralTrees.Periods.pf_coeff_diff
#print HeunSpectralTrees.Periods.pf_coeff_diff
#print axioms HeunSpectralTrees.Periods.pf_coeff_diff

#check HeunSpectralTrees.Periods.pf_system_diff
#print HeunSpectralTrees.Periods.pf_system_diff
#print axioms HeunSpectralTrees.Periods.pf_system_diff

#check HeunSpectralTrees.Periods.pfBound
#print HeunSpectralTrees.Periods.pfBound
#print axioms HeunSpectralTrees.Periods.pfBound

#check HeunSpectralTrees.Periods.pf_bound_continuous
#print HeunSpectralTrees.Periods.pf_bound_continuous
#print axioms HeunSpectralTrees.Periods.pf_bound_continuous

#check HeunSpectralTrees.Periods.pf_system_bounds
#print HeunSpectralTrees.Periods.pf_system_bounds
#print axioms HeunSpectralTrees.Periods.pf_system_bounds

#check HeunSpectralTrees.Operator.CoefficientsContinuous
#print HeunSpectralTrees.Operator.CoefficientsContinuous
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous

#check HeunSpectralTrees.Operator.CoefficientsContinuous.along
#print HeunSpectralTrees.Operator.CoefficientsContinuous.along
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous.along

#check HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_symbolEntry
#print HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_symbolEntry
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_symbolEntry

#check HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_symbol_pow_coeff
#print HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_symbol_pow_coeff
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_symbol_pow_coeff

#check HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_moment
#print HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_moment
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous.continuous_moment

#check HeunSpectralTrees.Operator.CoefficientsContinuous.uniform_moments
#print HeunSpectralTrees.Operator.CoefficientsContinuous.uniform_moments
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous.uniform_moments

#check HeunSpectralTrees.Operator.CoefficientsContinuous.uniform_spectral_bound
#print HeunSpectralTrees.Operator.CoefficientsContinuous.uniform_spectral_bound
#print axioms HeunSpectralTrees.Operator.CoefficientsContinuous.uniform_spectral_bound

#check HeunSpectralTrees.exterior_series
#print HeunSpectralTrees.exterior_series
#print axioms HeunSpectralTrees.exterior_series

#check HeunSpectralTrees.log_product_exterior
#print HeunSpectralTrees.log_product_exterior
#print axioms HeunSpectralTrees.log_product_exterior

#check HeunSpectralTrees.norm_roots_power_sum
#print HeunSpectralTrees.norm_roots_power_sum
#print axioms HeunSpectralTrees.norm_roots_power_sum

#check HeunSpectralTrees.Operator.logDet
#print HeunSpectralTrees.Operator.logDet
#print axioms HeunSpectralTrees.Operator.logDet

#check HeunSpectralTrees.Operator.exteriorTerm
#print HeunSpectralTrees.Operator.exteriorTerm
#print axioms HeunSpectralTrees.Operator.exteriorTerm

#check HeunSpectralTrees.Operator.logDet_eq
#print HeunSpectralTrees.Operator.logDet_eq
#print axioms HeunSpectralTrees.Operator.logDet_eq

#check HeunSpectralTrees.Operator.exteriorTerm_bound
#print HeunSpectralTrees.Operator.exteriorTerm_bound
#print axioms HeunSpectralTrees.Operator.exteriorTerm_bound

#check HeunSpectralTrees.Operator.CoefficientsTendsto.exterior_of_bound
#print HeunSpectralTrees.Operator.CoefficientsTendsto.exterior_of_bound
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.exterior_of_bound

#check HeunSpectralTrees.Operator.CoefficientsTendsto.exterior
#print HeunSpectralTrees.Operator.CoefficientsTendsto.exterior
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.exterior

#check HeunSpectralTrees.Operator.boundary
#print HeunSpectralTrees.Operator.boundary
#print axioms HeunSpectralTrees.Operator.boundary

#check HeunSpectralTrees.Operator.boundary_card
#print HeunSpectralTrees.Operator.boundary_card
#print axioms HeunSpectralTrees.Operator.boundary_card

#check HeunSpectralTrees.Operator.frozen_trace_bound
#print HeunSpectralTrees.Operator.frozen_trace_bound
#print axioms HeunSpectralTrees.Operator.frozen_trace_bound

#check HeunSpectralTrees.Operator.frozen_moment_limit
#print HeunSpectralTrees.Operator.frozen_moment_limit
#print axioms HeunSpectralTrees.Operator.frozen_moment_limit

#check HeunSpectralTrees.Operator.moment_integrand
#print HeunSpectralTrees.Operator.moment_integrand
#print axioms HeunSpectralTrees.Operator.moment_integrand

#check HeunSpectralTrees.Operator.first_difference_mul
#print HeunSpectralTrees.Operator.first_difference_mul
#print axioms HeunSpectralTrees.Operator.first_difference_mul

#check HeunSpectralTrees.Operator.power_difference_coeff
#print HeunSpectralTrees.Operator.power_difference_coeff
#print axioms HeunSpectralTrees.Operator.power_difference_coeff

#check HeunSpectralTrees.Operator.recoveryWeight
#print HeunSpectralTrees.Operator.recoveryWeight
#print axioms HeunSpectralTrees.Operator.recoveryWeight

#check HeunSpectralTrees.Operator.recoveryWeight_integral_pos
#print HeunSpectralTrees.Operator.recoveryWeight_integral_pos
#print axioms HeunSpectralTrees.Operator.recoveryWeight_integral_pos

#check HeunSpectralTrees.Operator.spectral_difference
#print HeunSpectralTrees.Operator.spectral_difference
#print axioms HeunSpectralTrees.Operator.spectral_difference

#check HeunSpectralTrees.Operator.recovery
#print HeunSpectralTrees.Operator.recovery
#print axioms HeunSpectralTrees.Operator.recovery

#check HeunSpectralTrees.Selection.active_mem_support
#print HeunSpectralTrees.Selection.active_mem_support
#print axioms HeunSpectralTrees.Selection.active_mem_support

#check HeunSpectralTrees.Selection.envelope_lipschitz
#print HeunSpectralTrees.Selection.envelope_lipschitz
#print axioms HeunSpectralTrees.Selection.envelope_lipschitz

#check HeunSpectralTrees.Selection.strict_ascent
#print HeunSpectralTrees.Selection.strict_ascent
#print axioms HeunSpectralTrees.Selection.strict_ascent

#check HeunSpectralTrees.Selection.barTest_continuous
#print HeunSpectralTrees.Selection.barTest_continuous
#print axioms HeunSpectralTrees.Selection.barTest_continuous

#check HeunSpectralTrees.Selection.barTest_support
#print HeunSpectralTrees.Selection.barTest_support
#print axioms HeunSpectralTrees.Selection.barTest_support

#check HeunSpectralTrees.Selection.chart_pole_positive
#print HeunSpectralTrees.Selection.chart_pole_positive
#print axioms HeunSpectralTrees.Selection.chart_pole_positive

#check HeunSpectralTrees.Selection.chart_pole_derivative
#print HeunSpectralTrees.Selection.chart_pole_derivative
#print axioms HeunSpectralTrees.Selection.chart_pole_derivative

#check HeunSpectralTrees.Selection.regularValue
#print HeunSpectralTrees.Selection.regularValue
#print axioms HeunSpectralTrees.Selection.regularValue

#check HeunSpectralTrees.Selection.neBot_ae_nhds
#print HeunSpectralTrees.Selection.neBot_ae_nhds
#print axioms HeunSpectralTrees.Selection.neBot_ae_nhds

#check HeunSpectralTrees.Selection.regularValue_off_support
#print HeunSpectralTrees.Selection.regularValue_off_support
#print axioms HeunSpectralTrees.Selection.regularValue_off_support

#check HeunSpectralTrees.Selection.chart_regularValue
#print HeunSpectralTrees.Selection.chart_regularValue
#print axioms HeunSpectralTrees.Selection.chart_regularValue

#check HeunSpectralTrees.Selection.compact_probabilities_on
#print HeunSpectralTrees.Selection.compact_probabilities_on
#print axioms HeunSpectralTrees.Selection.compact_probabilities_on

#check HeunSpectralTrees.Selection.joint_subsequence_on
#print HeunSpectralTrees.Selection.joint_subsequence_on
#print axioms HeunSpectralTrees.Selection.joint_subsequence_on

#check HeunSpectralTrees.Selection.joint_jet_subsequence
#print HeunSpectralTrees.Selection.joint_jet_subsequence
#print axioms HeunSpectralTrees.Selection.joint_jet_subsequence

#check HeunSpectralTrees.Selection.essential_slopes_near
#print HeunSpectralTrees.Selection.essential_slopes_near
#print axioms HeunSpectralTrees.Selection.essential_slopes_near

#check HeunSpectralTrees.Selection.positiveBar_increasing
#print HeunSpectralTrees.Selection.positiveBar_increasing
#print axioms HeunSpectralTrees.Selection.positiveBar_increasing

#check HeunSpectralTrees.Selection.finite_slope_cone
#print HeunSpectralTrees.Selection.finite_slope_cone
#print axioms HeunSpectralTrees.Selection.finite_slope_cone

#check HeunSpectralTrees.Finite.Low.block_05
#print HeunSpectralTrees.Finite.Low.block_05
#print axioms HeunSpectralTrees.Finite.Low.block_05

#check HeunSpectralTrees.Finite.High.hatπ_bound
#print HeunSpectralTrees.Finite.High.hatπ_bound
#print axioms HeunSpectralTrees.Finite.High.hatπ_bound

#check HeunSpectralTrees.Finite.High.hatπ_covers
#print HeunSpectralTrees.Finite.High.hatπ_covers
#print axioms HeunSpectralTrees.Finite.High.hatπ_covers

#check HeunSpectralTrees.Finite.High.Datum.Uupper
#print HeunSpectralTrees.Finite.High.Datum.Uupper
#print axioms HeunSpectralTrees.Finite.High.Datum.Uupper

#check HeunSpectralTrees.Finite.High.Datum.Vupper
#print HeunSpectralTrees.Finite.High.Datum.Vupper
#print axioms HeunSpectralTrees.Finite.High.Datum.Vupper

#check HeunSpectralTrees.Finite.High.Datum.Lupper
#print HeunSpectralTrees.Finite.High.Datum.Lupper
#print axioms HeunSpectralTrees.Finite.High.Datum.Lupper

#check HeunSpectralTrees.Finite.High.Datum.MC
#print HeunSpectralTrees.Finite.High.Datum.MC
#print axioms HeunSpectralTrees.Finite.High.Datum.MC

#check HeunSpectralTrees.Finite.High.Datum.V_pos
#print HeunSpectralTrees.Finite.High.Datum.V_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.V_pos

#check HeunSpectralTrees.Finite.High.Datum.U_pos
#print HeunSpectralTrees.Finite.High.Datum.U_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.U_pos

#check HeunSpectralTrees.Finite.High.Datum.P_sub
#print HeunSpectralTrees.Finite.High.Datum.P_sub
#print axioms HeunSpectralTrees.Finite.High.Datum.P_sub

#check HeunSpectralTrees.Finite.High.Datum.P_sub_pos
#print HeunSpectralTrees.Finite.High.Datum.P_sub_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.P_sub_pos

#check HeunSpectralTrees.Finite.High.Datum.V_le
#print HeunSpectralTrees.Finite.High.Datum.V_le
#print axioms HeunSpectralTrees.Finite.High.Datum.V_le

#check HeunSpectralTrees.Finite.High.Datum.Lstar_nonneg
#print HeunSpectralTrees.Finite.High.Datum.Lstar_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.Lstar_nonneg

#check HeunSpectralTrees.Finite.High.Datum.InBox.U_le
#print HeunSpectralTrees.Finite.High.Datum.InBox.U_le
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.U_le

#check HeunSpectralTrees.Finite.High.Datum.InBox.Lstar_le
#print HeunSpectralTrees.Finite.High.Datum.InBox.Lstar_le
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.Lstar_le

#check HeunSpectralTrees.Finite.High.Datum.InBox.hU
#print HeunSpectralTrees.Finite.High.Datum.InBox.hU
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hU

#check HeunSpectralTrees.Finite.High.Datum.InBox.hV
#print HeunSpectralTrees.Finite.High.Datum.InBox.hV
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hV

#check HeunSpectralTrees.Finite.High.Datum.InBox.hM
#print HeunSpectralTrees.Finite.High.Datum.InBox.hM
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hM

#check HeunSpectralTrees.Finite.High.Datum.InBox.hMC
#print HeunSpectralTrees.Finite.High.Datum.InBox.hMC
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hMC

#check HeunSpectralTrees.Finite.High.Interval.Covers.ordered
#print HeunSpectralTrees.Finite.High.Interval.Covers.ordered
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.ordered

#check HeunSpectralTrees.Finite.High.Interval.Covers.mul_floor
#print HeunSpectralTrees.Finite.High.Interval.Covers.mul_floor
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.mul_floor

#check HeunSpectralTrees.Finite.High.Interval.Covers.bot_le
#print HeunSpectralTrees.Finite.High.Interval.Covers.bot_le
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.bot_le

#check HeunSpectralTrees.Finite.High.Datum.InBox.g_floor
#print HeunSpectralTrees.Finite.High.Datum.InBox.g_floor
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.g_floor

#check HeunSpectralTrees.Finite.High.Datum.InBox.Jg_floor
#print HeunSpectralTrees.Finite.High.Datum.InBox.Jg_floor
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.Jg_floor

#check HeunSpectralTrees.Finite.High.Datum.InBox.JgR_pos
#print HeunSpectralTrees.Finite.High.Datum.InBox.JgR_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.JgR_pos

#check HeunSpectralTrees.Finite.High.Datum.radius
#print HeunSpectralTrees.Finite.High.Datum.radius
#print axioms HeunSpectralTrees.Finite.High.Datum.radius

#check HeunSpectralTrees.Finite.High.Datum.radius_pos
#print HeunSpectralTrees.Finite.High.Datum.radius_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.radius_pos

#check HeunSpectralTrees.Finite.High.Datum.radius_le
#print HeunSpectralTrees.Finite.High.Datum.radius_le
#print axioms HeunSpectralTrees.Finite.High.Datum.radius_le

#check HeunSpectralTrees.Finite.High.Datum.radius_exact
#print HeunSpectralTrees.Finite.High.Datum.radius_exact
#print axioms HeunSpectralTrees.Finite.High.Datum.radius_exact

#check HeunSpectralTrees.Finite.High.Datum.InBox.hR
#print HeunSpectralTrees.Finite.High.Datum.InBox.hR
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hR

#check HeunSpectralTrees.Finite.High.Datum.InBox.hG
#print HeunSpectralTrees.Finite.High.Datum.InBox.hG
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hG

#check HeunSpectralTrees.Finite.High.Datum.InBox.hF
#print HeunSpectralTrees.Finite.High.Datum.InBox.hF
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hF

#check HeunSpectralTrees.Finite.High.Datum.InBox.hY
#print HeunSpectralTrees.Finite.High.Datum.InBox.hY
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hY

#check HeunSpectralTrees.Finite.High.Datum.InBox.hiy
#print HeunSpectralTrees.Finite.High.Datum.InBox.hiy
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hiy

#check HeunSpectralTrees.Finite.High.Pair.Close.interpolate
#print HeunSpectralTrees.Finite.High.Pair.Close.interpolate
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.interpolate

#check HeunSpectralTrees.Finite.High.Pair.Close.arg_negative
#print HeunSpectralTrees.Finite.High.Pair.Close.arg_negative
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.arg_negative

#check HeunSpectralTrees.Finite.High.Pair.Close.modulus
#print HeunSpectralTrees.Finite.High.Pair.Close.modulus
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.modulus

#check HeunSpectralTrees.Finite.High.Pair.Close.angle
#print HeunSpectralTrees.Finite.High.Pair.Close.angle
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.angle

#check HeunSpectralTrees.Finite.Low.axis_integrable
#print HeunSpectralTrees.Finite.Low.axis_integrable
#print axioms HeunSpectralTrees.Finite.Low.axis_integrable

#check HeunSpectralTrees.Finite.Low.tipValue
#print HeunSpectralTrees.Finite.Low.tipValue
#print axioms HeunSpectralTrees.Finite.Low.tipValue

#check HeunSpectralTrees.Finite.Low.shorePrimitive
#print HeunSpectralTrees.Finite.Low.shorePrimitive
#print axioms HeunSpectralTrees.Finite.Low.shorePrimitive

#check HeunSpectralTrees.Finite.Low.shoreFlux
#print HeunSpectralTrees.Finite.Low.shoreFlux
#print axioms HeunSpectralTrees.Finite.Low.shoreFlux

#check HeunSpectralTrees.Finite.Low.primitive_Iic
#print HeunSpectralTrees.Finite.Low.primitive_Iic
#print axioms HeunSpectralTrees.Finite.Low.primitive_Iic

#check HeunSpectralTrees.Finite.Low.primitive_continuous
#print HeunSpectralTrees.Finite.Low.primitive_continuous
#print axioms HeunSpectralTrees.Finite.Low.primitive_continuous

#check HeunSpectralTrees.Finite.Low.primitive_norm
#print HeunSpectralTrees.Finite.Low.primitive_norm
#print axioms HeunSpectralTrees.Finite.Low.primitive_norm

#check HeunSpectralTrees.Finite.Low.flux_integrable
#print HeunSpectralTrees.Finite.Low.flux_integrable
#print axioms HeunSpectralTrees.Finite.Low.flux_integrable

#check HeunSpectralTrees.Finite.Low.flux_split
#print HeunSpectralTrees.Finite.Low.flux_split
#print axioms HeunSpectralTrees.Finite.Low.flux_split

#check HeunSpectralTrees.Finite.Low.primitive_congr
#print HeunSpectralTrees.Finite.Low.primitive_congr
#print axioms HeunSpectralTrees.Finite.Low.primitive_congr

#check HeunSpectralTrees.Finite.Low.prefix_scale
#print HeunSpectralTrees.Finite.Low.prefix_scale
#print axioms HeunSpectralTrees.Finite.Low.prefix_scale

#check HeunSpectralTrees.Finite.Low.vertical_limit
#print HeunSpectralTrees.Finite.Low.vertical_limit
#print axioms HeunSpectralTrees.Finite.Low.vertical_limit

#check HeunSpectralTrees.Finite.Low.affine_limit
#print HeunSpectralTrees.Finite.Low.affine_limit
#print axioms HeunSpectralTrees.Finite.Low.affine_limit

#check HeunSpectralTrees.Finite.Low.negative_origin
#print HeunSpectralTrees.Finite.Low.negative_origin
#print axioms HeunSpectralTrees.Finite.Low.negative_origin

#check HeunSpectralTrees.Finite.Low.positive_factor
#print HeunSpectralTrees.Finite.Low.positive_factor
#print axioms HeunSpectralTrees.Finite.Low.positive_factor

#check HeunSpectralTrees.Finite.Low.negative_factor
#print HeunSpectralTrees.Finite.Low.negative_factor
#print axioms HeunSpectralTrees.Finite.Low.negative_factor

#check HeunSpectralTrees.Finite.Low.upper_differentiable
#print HeunSpectralTrees.Finite.Low.upper_differentiable
#print axioms HeunSpectralTrees.Finite.Low.upper_differentiable

#check HeunSpectralTrees.Finite.Low.axis_regular
#print HeunSpectralTrees.Finite.Low.axis_regular
#print axioms HeunSpectralTrees.Finite.Low.axis_regular

#check HeunSpectralTrees.Finite.Low.upper_majorant
#print HeunSpectralTrees.Finite.Low.upper_majorant
#print axioms HeunSpectralTrees.Finite.Low.upper_majorant

#check HeunSpectralTrees.Finite.Low.upper_line_zero
#print HeunSpectralTrees.Finite.Low.upper_line_zero
#print axioms HeunSpectralTrees.Finite.Low.upper_line_zero

#check HeunSpectralTrees.Phase.moment
#print HeunSpectralTrees.Phase.moment
#print axioms HeunSpectralTrees.Phase.moment

#check HeunSpectralTrees.Phase.moment_unit
#print HeunSpectralTrees.Phase.moment_unit
#print axioms HeunSpectralTrees.Phase.moment_unit

#check HeunSpectralTrees.Phase.moment_zero
#print HeunSpectralTrees.Phase.moment_zero
#print axioms HeunSpectralTrees.Phase.moment_zero

#check HeunSpectralTrees.Phase.moment_one
#print HeunSpectralTrees.Phase.moment_one
#print axioms HeunSpectralTrees.Phase.moment_one

#check HeunSpectralTrees.Phase.dkernel
#print HeunSpectralTrees.Phase.dkernel
#print axioms HeunSpectralTrees.Phase.dkernel

#check HeunSpectralTrees.Phase.moment_step
#print HeunSpectralTrees.Phase.moment_step
#print axioms HeunSpectralTrees.Phase.moment_step

#check HeunSpectralTrees.Phase.trunc
#print HeunSpectralTrees.Phase.trunc
#print axioms HeunSpectralTrees.Phase.trunc

#check HeunSpectralTrees.Phase.errorBound
#print HeunSpectralTrees.Phase.errorBound
#print axioms HeunSpectralTrees.Phase.errorBound

#check HeunSpectralTrees.Phase.trunc_error
#print HeunSpectralTrees.Phase.trunc_error
#print axioms HeunSpectralTrees.Phase.trunc_error

#check HeunSpectralTrees.Phase.wave_error
#print HeunSpectralTrees.Phase.wave_error
#print axioms HeunSpectralTrees.Phase.wave_error

#check HeunSpectralTrees.Phase.exp_error
#print HeunSpectralTrees.Phase.exp_error
#print axioms HeunSpectralTrees.Phase.exp_error

#check HeunSpectralTrees.Phase.blend
#print HeunSpectralTrees.Phase.blend
#print axioms HeunSpectralTrees.Phase.blend

#check HeunSpectralTrees.Phase.abs_blend
#print HeunSpectralTrees.Phase.abs_blend
#print axioms HeunSpectralTrees.Phase.abs_blend

#check HeunSpectralTrees.Phase.firstOrder
#print HeunSpectralTrees.Phase.firstOrder
#print axioms HeunSpectralTrees.Phase.firstOrder

#check HeunSpectralTrees.Phase.perturb
#print HeunSpectralTrees.Phase.perturb
#print axioms HeunSpectralTrees.Phase.perturb

#check HeunSpectralTrees.Phase.perturb_le
#print HeunSpectralTrees.Phase.perturb_le
#print axioms HeunSpectralTrees.Phase.perturb_le

#check HeunSpectralTrees.Velocity.energy
#print HeunSpectralTrees.Velocity.energy
#print axioms HeunSpectralTrees.Velocity.energy

#check HeunSpectralTrees.Velocity.cross
#print HeunSpectralTrees.Velocity.cross
#print axioms HeunSpectralTrees.Velocity.cross

#check HeunSpectralTrees.Velocity.angleSq
#print HeunSpectralTrees.Velocity.angleSq
#print axioms HeunSpectralTrees.Velocity.angleSq

#check HeunSpectralTrees.Velocity.energyInt
#print HeunSpectralTrees.Velocity.energyInt
#print axioms HeunSpectralTrees.Velocity.energyInt

#check HeunSpectralTrees.Velocity.crossInt
#print HeunSpectralTrees.Velocity.crossInt
#print axioms HeunSpectralTrees.Velocity.crossInt

#check HeunSpectralTrees.Velocity.energy_nonneg
#print HeunSpectralTrees.Velocity.energy_nonneg
#print axioms HeunSpectralTrees.Velocity.energy_nonneg

#check HeunSpectralTrees.Velocity.equations
#print HeunSpectralTrees.Velocity.equations
#print axioms HeunSpectralTrees.Velocity.equations

#check HeunSpectralTrees.Velocity.displacement_mean
#print HeunSpectralTrees.Velocity.displacement_mean
#print axioms HeunSpectralTrees.Velocity.displacement_mean

#check HeunSpectralTrees.Velocity.displacement_area
#print HeunSpectralTrees.Velocity.displacement_area
#print axioms HeunSpectralTrees.Velocity.displacement_area

#check HeunSpectralTrees.LowRadial.periodMap
#print HeunSpectralTrees.LowRadial.periodMap
#print axioms HeunSpectralTrees.LowRadial.periodMap

#check HeunSpectralTrees.LowRadial.period_c1
#print HeunSpectralTrees.LowRadial.period_c1
#print axioms HeunSpectralTrees.LowRadial.period_c1

#check HeunSpectralTrees.LowRadial.period_mode
#print HeunSpectralTrees.LowRadial.period_mode
#print axioms HeunSpectralTrees.LowRadial.period_mode

#check HeunSpectralTrees.LowRadial.shift
#print HeunSpectralTrees.LowRadial.shift
#print axioms HeunSpectralTrees.LowRadial.shift

#check HeunSpectralTrees.LowRadial.shift_mode
#print HeunSpectralTrees.LowRadial.shift_mode
#print axioms HeunSpectralTrees.LowRadial.shift_mode

#check HeunSpectralTrees.LowRadial.shift_fixed
#print HeunSpectralTrees.LowRadial.shift_fixed
#print axioms HeunSpectralTrees.LowRadial.shift_fixed

#check HeunSpectralTrees.LowRadial.recover_weights
#print HeunSpectralTrees.LowRadial.recover_weights
#print axioms HeunSpectralTrees.LowRadial.recover_weights

#check HeunSpectralTrees.LowRadial.initial_plus
#print HeunSpectralTrees.LowRadial.initial_plus
#print axioms HeunSpectralTrees.LowRadial.initial_plus

#check HeunSpectralTrees.LowRadial.initial_minus
#print HeunSpectralTrees.LowRadial.initial_minus
#print axioms HeunSpectralTrees.LowRadial.initial_minus

#check HeunSpectralTrees.LowRadial.actualRay
#print HeunSpectralTrees.LowRadial.actualRay
#print axioms HeunSpectralTrees.LowRadial.actualRay

#check HeunSpectralTrees.LowRadial.actualPeriods
#print HeunSpectralTrees.LowRadial.actualPeriods
#print axioms HeunSpectralTrees.LowRadial.actualPeriods

#check HeunSpectralTrees.LowRadial.evalRay_actual
#print HeunSpectralTrees.LowRadial.evalRay_actual
#print axioms HeunSpectralTrees.LowRadial.evalRay_actual

#check HeunSpectralTrees.LowRadial.periods_actual
#print HeunSpectralTrees.LowRadial.periods_actual
#print axioms HeunSpectralTrees.LowRadial.periods_actual

#check HeunSpectralTrees.LowRadial.lowerCoeff
#print HeunSpectralTrees.LowRadial.lowerCoeff
#print axioms HeunSpectralTrees.LowRadial.lowerCoeff

#check HeunSpectralTrees.LowRadial.leading
#print HeunSpectralTrees.LowRadial.leading
#print axioms HeunSpectralTrees.LowRadial.leading

#check HeunSpectralTrees.LowRadial.eval_mode
#print HeunSpectralTrees.LowRadial.eval_mode
#print axioms HeunSpectralTrees.LowRadial.eval_mode

#check HeunSpectralTrees.LowRadial.lift_moments
#print HeunSpectralTrees.LowRadial.lift_moments
#print axioms HeunSpectralTrees.LowRadial.lift_moments

#check HeunSpectralTrees.LowRadial.rho
#print HeunSpectralTrees.LowRadial.rho
#print axioms HeunSpectralTrees.LowRadial.rho

#check HeunSpectralTrees.LowRadial.rootVariation
#print HeunSpectralTrees.LowRadial.rootVariation
#print axioms HeunSpectralTrees.LowRadial.rootVariation

#check HeunSpectralTrees.LowRadial.root_value
#print HeunSpectralTrees.LowRadial.root_value
#print axioms HeunSpectralTrees.LowRadial.root_value

#check HeunSpectralTrees.LowRadial.root_equation
#print HeunSpectralTrees.LowRadial.root_equation
#print axioms HeunSpectralTrees.LowRadial.root_equation

#check HeunSpectralTrees.LowRadial.rho_deriv
#print HeunSpectralTrees.LowRadial.rho_deriv
#print axioms HeunSpectralTrees.LowRadial.rho_deriv

#check HeunSpectralTrees.LowRadial.regularized
#print HeunSpectralTrees.LowRadial.regularized
#print axioms HeunSpectralTrees.LowRadial.regularized

#check HeunSpectralTrees.LowRadial.limit_positive
#print HeunSpectralTrees.LowRadial.limit_positive
#print axioms HeunSpectralTrees.LowRadial.limit_positive

#check HeunSpectralTrees.LowRadial.measure_away
#print HeunSpectralTrees.LowRadial.measure_away
#print axioms HeunSpectralTrees.LowRadial.measure_away

#check HeunSpectralTrees.LowRadial.support_positive
#print HeunSpectralTrees.LowRadial.support_positive
#print axioms HeunSpectralTrees.LowRadial.support_positive

#check HeunSpectralTrees.Spatial.poly_gen
#print HeunSpectralTrees.Spatial.poly_gen
#print axioms HeunSpectralTrees.Spatial.poly_gen

#check HeunSpectralTrees.Spatial.poly_gen'
#print HeunSpectralTrees.Spatial.poly_gen'
#print axioms HeunSpectralTrees.Spatial.poly_gen'

#check HeunSpectralTrees.LowContact.after
#print HeunSpectralTrees.LowContact.after
#print axioms HeunSpectralTrees.LowContact.after

#check HeunSpectralTrees.LowContact.principal
#print HeunSpectralTrees.LowContact.principal
#print axioms HeunSpectralTrees.LowContact.principal

#check HeunSpectralTrees.LowContact.principal_phase
#print HeunSpectralTrees.LowContact.principal_phase
#print axioms HeunSpectralTrees.LowContact.principal_phase

#check HeunSpectralTrees.LowContact.principal_range
#print HeunSpectralTrees.LowContact.principal_range
#print axioms HeunSpectralTrees.LowContact.principal_range

#check HeunSpectralTrees.LowContact.principal_small
#print HeunSpectralTrees.LowContact.principal_small
#print axioms HeunSpectralTrees.LowContact.principal_small

#check HeunSpectralTrees.LowContact.after_phases
#print HeunSpectralTrees.LowContact.after_phases
#print axioms HeunSpectralTrees.LowContact.after_phases

#check HeunSpectralTrees.LowContact.pieceMeasure
#print HeunSpectralTrees.LowContact.pieceMeasure
#print axioms HeunSpectralTrees.LowContact.pieceMeasure

#check HeunSpectralTrees.LowContact.pieceMeasure_ne
#print HeunSpectralTrees.LowContact.pieceMeasure_ne
#print axioms HeunSpectralTrees.LowContact.pieceMeasure_ne

#check HeunSpectralTrees.LowContact.on_piece
#print HeunSpectralTrees.LowContact.on_piece
#print axioms HeunSpectralTrees.LowContact.on_piece

#check HeunSpectralTrees.LowContact.beta
#print HeunSpectralTrees.LowContact.beta
#print axioms HeunSpectralTrees.LowContact.beta

#check HeunSpectralTrees.LowContact.beta_integrable
#print HeunSpectralTrees.LowContact.beta_integrable
#print axioms HeunSpectralTrees.LowContact.beta_integrable

#check HeunSpectralTrees.LowContact.beta_phase
#print HeunSpectralTrees.LowContact.beta_phase
#print axioms HeunSpectralTrees.LowContact.beta_phase

#check HeunSpectralTrees.LowContact.rotated_weight
#print HeunSpectralTrees.LowContact.rotated_weight
#print axioms HeunSpectralTrees.LowContact.rotated_weight

#check HeunSpectralTrees.LowContact.kernel
#print HeunSpectralTrees.LowContact.kernel
#print axioms HeunSpectralTrees.LowContact.kernel

#check HeunSpectralTrees.LowContact.phase_kernel
#print HeunSpectralTrees.LowContact.phase_kernel
#print axioms HeunSpectralTrees.LowContact.phase_kernel

#check HeunSpectralTrees.LowContact.kernel_continuous
#print HeunSpectralTrees.LowContact.kernel_continuous
#print axioms HeunSpectralTrees.LowContact.kernel_continuous

#check HeunSpectralTrees.LowContact.Phase.ratio
#print HeunSpectralTrees.LowContact.Phase.ratio
#print axioms HeunSpectralTrees.LowContact.Phase.ratio

#check HeunSpectralTrees.LowContact.Phase.smaller
#print HeunSpectralTrees.LowContact.Phase.smaller
#print axioms HeunSpectralTrees.LowContact.Phase.smaller

#check HeunSpectralTrees.LowContact.Phase.before
#print HeunSpectralTrees.LowContact.Phase.before
#print axioms HeunSpectralTrees.LowContact.Phase.before

#check HeunSpectralTrees.LowContact.Phase.growing
#print HeunSpectralTrees.LowContact.Phase.growing
#print axioms HeunSpectralTrees.LowContact.Phase.growing

#check HeunSpectralTrees.LowContact.Phase.falling
#print HeunSpectralTrees.LowContact.Phase.falling
#print axioms HeunSpectralTrees.LowContact.Phase.falling

#check HeunSpectralTrees.LowContact.reciprocal_points
#print HeunSpectralTrees.LowContact.reciprocal_points
#print axioms HeunSpectralTrees.LowContact.reciprocal_points

#check HeunSpectralTrees.LowContact.Sector.onA
#print HeunSpectralTrees.LowContact.Sector.onA
#print axioms HeunSpectralTrees.LowContact.Sector.onA

#check HeunSpectralTrees.LowContact.Sector.onZ
#print HeunSpectralTrees.LowContact.Sector.onZ
#print axioms HeunSpectralTrees.LowContact.Sector.onZ

#check HeunSpectralTrees.LowContact.Sector.onChord
#print HeunSpectralTrees.LowContact.Sector.onChord
#print axioms HeunSpectralTrees.LowContact.Sector.onChord

#check HeunSpectralTrees.LowContact.Sector.chord_membership
#print HeunSpectralTrees.LowContact.Sector.chord_membership
#print axioms HeunSpectralTrees.LowContact.Sector.chord_membership

#check HeunSpectralTrees.LowContact.Sector.lower_u
#print HeunSpectralTrees.LowContact.Sector.lower_u
#print axioms HeunSpectralTrees.LowContact.Sector.lower_u

#check HeunSpectralTrees.LowContact.Sector.chord_XY
#print HeunSpectralTrees.LowContact.Sector.chord_XY
#print axioms HeunSpectralTrees.LowContact.Sector.chord_XY

#check HeunSpectralTrees.LowContact.Sector.chord_Z
#print HeunSpectralTrees.LowContact.Sector.chord_Z
#print axioms HeunSpectralTrees.LowContact.Sector.chord_Z

#check HeunSpectralTrees.LowContact.Sector.strict
#print HeunSpectralTrees.LowContact.Sector.strict
#print axioms HeunSpectralTrees.LowContact.Sector.strict

#check HeunSpectralTrees.LowContact.Sector.short
#print HeunSpectralTrees.LowContact.Sector.short
#print axioms HeunSpectralTrees.LowContact.Sector.short

#check HeunSpectralTrees.Geometry.HasEndChart
#print HeunSpectralTrees.Geometry.HasEndChart
#print axioms HeunSpectralTrees.Geometry.HasEndChart

#check HeunSpectralTrees.Geometry.end_chart
#print HeunSpectralTrees.Geometry.end_chart
#print axioms HeunSpectralTrees.Geometry.end_chart

#check HeunSpectralTrees.Geometry.HasEndChart.continuousAt
#print HeunSpectralTrees.Geometry.HasEndChart.continuousAt
#print axioms HeunSpectralTrees.Geometry.HasEndChart.continuousAt

#check HeunSpectralTrees.Geometry.HasEndChart.local_upper
#print HeunSpectralTrees.Geometry.HasEndChart.local_upper
#print axioms HeunSpectralTrees.Geometry.HasEndChart.local_upper

#check HeunSpectralTrees.Geometry.HasEndChart.local_ascent
#print HeunSpectralTrees.Geometry.HasEndChart.local_ascent
#print axioms HeunSpectralTrees.Geometry.HasEndChart.local_ascent

#check HeunSpectralTrees.Geometry.compact_high_levels
#print HeunSpectralTrees.Geometry.compact_high_levels
#print axioms HeunSpectralTrees.Geometry.compact_high_levels

#check HeunSpectralTrees.Geometry.compact_nearest
#print HeunSpectralTrees.Geometry.compact_nearest
#print axioms HeunSpectralTrees.Geometry.compact_nearest

#check HeunSpectralTrees.Geometry.high_level_segment
#print HeunSpectralTrees.Geometry.high_level_segment
#print axioms HeunSpectralTrees.Geometry.high_level_segment

#check HeunSpectralTrees.Periods.contour_series
#print HeunSpectralTrees.Periods.contour_series
#print axioms HeunSpectralTrees.Periods.contour_series

#check HeunSpectralTrees.Periods.contour_sum_coefficients
#print HeunSpectralTrees.Periods.contour_sum_coefficients
#print axioms HeunSpectralTrees.Periods.contour_sum_coefficients

#check HeunSpectralTrees.Periods.gap_bound
#print HeunSpectralTrees.Periods.gap_bound
#print axioms HeunSpectralTrees.Periods.gap_bound

#check HeunSpectralTrees.Periods.transportedPeriod
#print HeunSpectralTrees.Periods.transportedPeriod
#print axioms HeunSpectralTrees.Periods.transportedPeriod

#check HeunSpectralTrees.Periods.pf_two_ended
#print HeunSpectralTrees.Periods.pf_two_ended
#print axioms HeunSpectralTrees.Periods.pf_two_ended

#check HeunSpectralTrees.Operator.symbol_binomial
#print HeunSpectralTrees.Operator.symbol_binomial
#print axioms HeunSpectralTrees.Operator.symbol_binomial

#check HeunSpectralTrees.Operator.beta_expansion
#print HeunSpectralTrees.Operator.beta_expansion
#print axioms HeunSpectralTrees.Operator.beta_expansion

#check HeunSpectralTrees.Operator.branchSeries
#print HeunSpectralTrees.Operator.branchSeries
#print axioms HeunSpectralTrees.Operator.branchSeries

#check HeunSpectralTrees.Operator.reciprocal_zero
#print HeunSpectralTrees.Operator.reciprocal_zero
#print axioms HeunSpectralTrees.Operator.reciprocal_zero

#check HeunSpectralTrees.Operator.branchSeries_coeff
#print HeunSpectralTrees.Operator.branchSeries_coeff
#print axioms HeunSpectralTrees.Operator.branchSeries_coeff

#check HeunSpectralTrees.Operator.moment_formula_scaled
#print HeunSpectralTrees.Operator.moment_formula_scaled
#print axioms HeunSpectralTrees.Operator.moment_formula_scaled

#check HeunSpectralTrees.Operator.moment_formula
#print HeunSpectralTrees.Operator.moment_formula
#print axioms HeunSpectralTrees.Operator.moment_formula

#check HeunSpectralTrees.Selection.ae_kernel_subsequence
#print HeunSpectralTrees.Selection.ae_kernel_subsequence
#print axioms HeunSpectralTrees.Selection.ae_kernel_subsequence

#check HeunSpectralTrees.Selection.jet_concentration
#print HeunSpectralTrees.Selection.jet_concentration
#print axioms HeunSpectralTrees.Selection.jet_concentration

#check HeunSpectralTrees.Selection.concentration_of_convergence
#print HeunSpectralTrees.Selection.concentration_of_convergence
#print axioms HeunSpectralTrees.Selection.concentration_of_convergence

#check HeunSpectralTrees.Selection.pulledField
#print HeunSpectralTrees.Selection.pulledField
#print axioms HeunSpectralTrees.Selection.pulledField

#check HeunSpectralTrees.Selection.pulledPole
#print HeunSpectralTrees.Selection.pulledPole
#print axioms HeunSpectralTrees.Selection.pulledPole

#check HeunSpectralTrees.Selection.deriv_sub_pole
#print HeunSpectralTrees.Selection.deriv_sub_pole
#print axioms HeunSpectralTrees.Selection.deriv_sub_pole

#check HeunSpectralTrees.Selection.positive_pole
#print HeunSpectralTrees.Selection.positive_pole
#print axioms HeunSpectralTrees.Selection.positive_pole

#check HeunSpectralTrees.Selection.pulledField_fubini
#print HeunSpectralTrees.Selection.pulledField_fubini
#print axioms HeunSpectralTrees.Selection.pulledField_fubini

#check HeunSpectralTrees.Selection.pulledField_positive
#print HeunSpectralTrees.Selection.pulledField_positive
#print axioms HeunSpectralTrees.Selection.pulledField_positive

#check HeunSpectralTrees.Selection.integral_tendsto_on_compact
#print HeunSpectralTrees.Selection.integral_tendsto_on_compact
#print axioms HeunSpectralTrees.Selection.integral_tendsto_on_compact

#check HeunSpectralTrees.Selection.ChartDerivative.mono
#print HeunSpectralTrees.Selection.ChartDerivative.mono
#print axioms HeunSpectralTrees.Selection.ChartDerivative.mono

#check HeunSpectralTrees.Selection.PositiveBarOn.mono
#print HeunSpectralTrees.Selection.PositiveBarOn.mono
#print axioms HeunSpectralTrees.Selection.PositiveBarOn.mono

#check HeunSpectralTrees.Selection.affine_slope_increase
#print HeunSpectralTrees.Selection.affine_slope_increase
#print axioms HeunSpectralTrees.Selection.affine_slope_increase

#check HeunSpectralTrees.Selection.local_flat_envelope
#print HeunSpectralTrees.Selection.local_flat_envelope
#print axioms HeunSpectralTrees.Selection.local_flat_envelope

#check HeunSpectralTrees.Finite.Low.block_06
#print HeunSpectralTrees.Finite.Low.block_06
#print axioms HeunSpectralTrees.Finite.Low.block_06

#check HeunSpectralTrees.Finite.High.Datum.left
#print HeunSpectralTrees.Finite.High.Datum.left
#print axioms HeunSpectralTrees.Finite.High.Datum.left

#check HeunSpectralTrees.Finite.High.Datum.q
#print HeunSpectralTrees.Finite.High.Datum.q
#print axioms HeunSpectralTrees.Finite.High.Datum.q

#check HeunSpectralTrees.Finite.High.Datum.regular
#print HeunSpectralTrees.Finite.High.Datum.regular
#print axioms HeunSpectralTrees.Finite.High.Datum.regular

#check HeunSpectralTrees.Finite.High.Datum.extra
#print HeunSpectralTrees.Finite.High.Datum.extra
#print axioms HeunSpectralTrees.Finite.High.Datum.extra

#check HeunSpectralTrees.Finite.High.Datum.err
#print HeunSpectralTrees.Finite.High.Datum.err
#print axioms HeunSpectralTrees.Finite.High.Datum.err

#check HeunSpectralTrees.Finite.High.Datum.pos
#print HeunSpectralTrees.Finite.High.Datum.pos
#print axioms HeunSpectralTrees.Finite.High.Datum.pos

#check HeunSpectralTrees.Finite.High.Datum.q_nonneg
#print HeunSpectralTrees.Finite.High.Datum.q_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.q_nonneg

#check HeunSpectralTrees.Finite.High.Datum.extra_nonneg
#print HeunSpectralTrees.Finite.High.Datum.extra_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.extra_nonneg

#check HeunSpectralTrees.Finite.High.Datum.pos_nonneg
#print HeunSpectralTrees.Finite.High.Datum.pos_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.pos_nonneg

#check HeunSpectralTrees.Finite.High.Datum.decomposition
#print HeunSpectralTrees.Finite.High.Datum.decomposition
#print axioms HeunSpectralTrees.Finite.High.Datum.decomposition

#check HeunSpectralTrees.Finite.High.Datum.InBox.hw
#print HeunSpectralTrees.Finite.High.Datum.InBox.hw
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hw

#check HeunSpectralTrees.Finite.High.Datum.InBox.hleft
#print HeunSpectralTrees.Finite.High.Datum.InBox.hleft
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hleft

#check HeunSpectralTrees.Finite.High.Datum.InBox.hq
#print HeunSpectralTrees.Finite.High.Datum.InBox.hq
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hq

#check HeunSpectralTrees.Finite.High.Datum.InBox.hregular
#print HeunSpectralTrees.Finite.High.Datum.InBox.hregular
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hregular

#check HeunSpectralTrees.Finite.High.Datum.InBox.hextra
#print HeunSpectralTrees.Finite.High.Datum.InBox.hextra
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hextra

#check HeunSpectralTrees.Finite.High.Datum.InBox.herr
#print HeunSpectralTrees.Finite.High.Datum.InBox.herr
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.herr

#check HeunSpectralTrees.Finite.High.Datum.InBox.hpos
#print HeunSpectralTrees.Finite.High.Datum.InBox.hpos
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hpos

#check HeunSpectralTrees.Finite.High.Datum.InBox.polynomial_bound
#print HeunSpectralTrees.Finite.High.Datum.InBox.polynomial_bound
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.polynomial_bound

#check HeunSpectralTrees.Finite.High.Datum.Jg_pos
#print HeunSpectralTrees.Finite.High.Datum.Jg_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.Jg_pos

#check HeunSpectralTrees.Finite.High.Datum.JgR_le
#print HeunSpectralTrees.Finite.High.Datum.JgR_le
#print axioms HeunSpectralTrees.Finite.High.Datum.JgR_le

#check HeunSpectralTrees.Finite.High.Datum.sy_upper
#print HeunSpectralTrees.Finite.High.Datum.sy_upper
#print axioms HeunSpectralTrees.Finite.High.Datum.sy_upper

#check HeunSpectralTrees.Finite.High.Datum.ty_upper
#print HeunSpectralTrees.Finite.High.Datum.ty_upper
#print axioms HeunSpectralTrees.Finite.High.Datum.ty_upper

#check HeunSpectralTrees.Finite.High.Datum.InBox.hsy₀
#print HeunSpectralTrees.Finite.High.Datum.InBox.hsy₀
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hsy₀

#check HeunSpectralTrees.Finite.High.Datum.InBox.hsy₁
#print HeunSpectralTrees.Finite.High.Datum.InBox.hsy₁
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hsy₁

#check HeunSpectralTrees.Finite.High.Datum.InBox.hty₀
#print HeunSpectralTrees.Finite.High.Datum.InBox.hty₀
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hty₀

#check HeunSpectralTrees.Finite.High.Datum.InBox.hsy
#print HeunSpectralTrees.Finite.High.Datum.InBox.hsy
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hsy

#check HeunSpectralTrees.Finite.High.Datum.InBox.hty
#print HeunSpectralTrees.Finite.High.Datum.InBox.hty
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hty

#check HeunSpectralTrees.Finite.High.argument_small
#print HeunSpectralTrees.Finite.High.argument_small
#print axioms HeunSpectralTrees.Finite.High.argument_small

#check HeunSpectralTrees.Finite.High.sin_angle
#print HeunSpectralTrees.Finite.High.sin_angle
#print axioms HeunSpectralTrees.Finite.High.sin_angle

#check HeunSpectralTrees.Finite.High.nominal
#print HeunSpectralTrees.Finite.High.nominal
#print axioms HeunSpectralTrees.Finite.High.nominal

#check HeunSpectralTrees.Finite.High.radius_le
#print HeunSpectralTrees.Finite.High.radius_le
#print axioms HeunSpectralTrees.Finite.High.radius_le

#check HeunSpectralTrees.Finite.High.goal_eq
#print HeunSpectralTrees.Finite.High.goal_eq
#print axioms HeunSpectralTrees.Finite.High.goal_eq

#check HeunSpectralTrees.Finite.High.turn
#print HeunSpectralTrees.Finite.High.turn
#print axioms HeunSpectralTrees.Finite.High.turn

#check HeunSpectralTrees.Finite.High.axis_turn
#print HeunSpectralTrees.Finite.High.axis_turn
#print axioms HeunSpectralTrees.Finite.High.axis_turn

#check HeunSpectralTrees.Finite.Low.tip_jump
#print HeunSpectralTrees.Finite.Low.tip_jump
#print axioms HeunSpectralTrees.Finite.Low.tip_jump

#check HeunSpectralTrees.Finite.Low.flux_jump_point
#print HeunSpectralTrees.Finite.Low.flux_jump_point
#print axioms HeunSpectralTrees.Finite.Low.flux_jump_point

#check HeunSpectralTrees.Finite.Low.flux_jump
#print HeunSpectralTrees.Finite.Low.flux_jump
#print axioms HeunSpectralTrees.Finite.Low.flux_jump

#check HeunSpectralTrees.Finite.Low.lineAt
#print HeunSpectralTrees.Finite.Low.lineAt
#print axioms HeunSpectralTrees.Finite.Low.lineAt

#check HeunSpectralTrees.Finite.Low.EndsAtZero
#print HeunSpectralTrees.Finite.Low.EndsAtZero
#print axioms HeunSpectralTrees.Finite.Low.EndsAtZero

#check HeunSpectralTrees.Finite.Low.SectorData
#print HeunSpectralTrees.Finite.Low.SectorData
#print axioms HeunSpectralTrees.Finite.Low.SectorData

#check HeunSpectralTrees.Finite.Low.SectorData.continuous_integral
#print HeunSpectralTrees.Finite.Low.SectorData.continuous_integral
#print axioms HeunSpectralTrees.Finite.Low.SectorData.continuous_integral

#check HeunSpectralTrees.Finite.Low.SectorData.continuous_tip
#print HeunSpectralTrees.Finite.Low.SectorData.continuous_tip
#print axioms HeunSpectralTrees.Finite.Low.SectorData.continuous_tip

#check HeunSpectralTrees.Finite.Low.SectorData.bounded_primitive
#print HeunSpectralTrees.Finite.Low.SectorData.bounded_primitive
#print axioms HeunSpectralTrees.Finite.Low.SectorData.bounded_primitive

#check HeunSpectralTrees.Finite.Low.SectorData.continuous_flux
#print HeunSpectralTrees.Finite.Low.SectorData.continuous_flux
#print axioms HeunSpectralTrees.Finite.Low.SectorData.continuous_flux

#check HeunSpectralTrees.Finite.Low.EndsAtZero.vertical
#print HeunSpectralTrees.Finite.Low.EndsAtZero.vertical
#print axioms HeunSpectralTrees.Finite.Low.EndsAtZero.vertical

#check HeunSpectralTrees.Finite.Low.phase_power
#print HeunSpectralTrees.Finite.Low.phase_power
#print axioms HeunSpectralTrees.Finite.Low.phase_power

#check HeunSpectralTrees.Finite.Low.phase_count
#print HeunSpectralTrees.Finite.Low.phase_count
#print axioms HeunSpectralTrees.Finite.Low.phase_count

#check HeunSpectralTrees.Finite.Low.positive_trace
#print HeunSpectralTrees.Finite.Low.positive_trace
#print axioms HeunSpectralTrees.Finite.Low.positive_trace

#check HeunSpectralTrees.Finite.Low.negative_trace
#print HeunSpectralTrees.Finite.Low.negative_trace
#print axioms HeunSpectralTrees.Finite.Low.negative_trace

#check HeunSpectralTrees.Phase.slope
#print HeunSpectralTrees.Phase.slope
#print axioms HeunSpectralTrees.Phase.slope

#check HeunSpectralTrees.Phase.shift_response
#print HeunSpectralTrees.Phase.shift_response
#print axioms HeunSpectralTrees.Phase.shift_response

#check HeunSpectralTrees.Phase.move
#print HeunSpectralTrees.Phase.move
#print axioms HeunSpectralTrees.Phase.move

#check HeunSpectralTrees.Phase.shift_contrast
#print HeunSpectralTrees.Phase.shift_contrast
#print axioms HeunSpectralTrees.Phase.shift_contrast

#check HeunSpectralTrees.Phase.linear_error
#print HeunSpectralTrees.Phase.linear_error
#print axioms HeunSpectralTrees.Phase.linear_error

#check HeunSpectralTrees.Phase.interpolate
#print HeunSpectralTrees.Phase.interpolate
#print axioms HeunSpectralTrees.Phase.interpolate

#check HeunSpectralTrees.Phase.Grid.Q
#print HeunSpectralTrees.Phase.Grid.Q
#print axioms HeunSpectralTrees.Phase.Grid.Q

#check HeunSpectralTrees.Phase.Grid.arg
#print HeunSpectralTrees.Phase.Grid.arg
#print axioms HeunSpectralTrees.Phase.Grid.arg

#check HeunSpectralTrees.Phase.Grid.angle
#print HeunSpectralTrees.Phase.Grid.angle
#print axioms HeunSpectralTrees.Phase.Grid.angle

#check HeunSpectralTrees.Phase.Grid.frac
#print HeunSpectralTrees.Phase.Grid.frac
#print axioms HeunSpectralTrees.Phase.Grid.frac

#check HeunSpectralTrees.Phase.Grid.angle_range
#print HeunSpectralTrees.Phase.Grid.angle_range
#print axioms HeunSpectralTrees.Phase.Grid.angle_range

#check HeunSpectralTrees.Phase.Grid.den
#print HeunSpectralTrees.Phase.Grid.den
#print axioms HeunSpectralTrees.Phase.Grid.den

#check HeunSpectralTrees.Phase.Grid.num
#print HeunSpectralTrees.Phase.Grid.num
#print axioms HeunSpectralTrees.Phase.Grid.num

#check HeunSpectralTrees.Phase.Grid.embed
#print HeunSpectralTrees.Phase.Grid.embed
#print axioms HeunSpectralTrees.Phase.Grid.embed

#check HeunSpectralTrees.Phase.Grid.den_pos
#print HeunSpectralTrees.Phase.Grid.den_pos
#print axioms HeunSpectralTrees.Phase.Grid.den_pos

#check HeunSpectralTrees.Phase.Grid.eval_trunc
#print HeunSpectralTrees.Phase.Grid.eval_trunc
#print axioms HeunSpectralTrees.Phase.Grid.eval_trunc

#check HeunSpectralTrees.Phase.Grid.D
#print HeunSpectralTrees.Phase.Grid.D
#print axioms HeunSpectralTrees.Phase.Grid.D

#check HeunSpectralTrees.Phase.Grid.X
#print HeunSpectralTrees.Phase.Grid.X
#print axioms HeunSpectralTrees.Phase.Grid.X

#check HeunSpectralTrees.Phase.Grid.Y
#print HeunSpectralTrees.Phase.Grid.Y
#print axioms HeunSpectralTrees.Phase.Grid.Y

#check HeunSpectralTrees.Phase.Grid.D_pos
#print HeunSpectralTrees.Phase.Grid.D_pos
#print axioms HeunSpectralTrees.Phase.Grid.D_pos

#check HeunSpectralTrees.Phase.Grid.X_eq
#print HeunSpectralTrees.Phase.Grid.X_eq
#print axioms HeunSpectralTrees.Phase.Grid.X_eq

#check HeunSpectralTrees.Phase.Grid.Y_eq
#print HeunSpectralTrees.Phase.Grid.Y_eq
#print axioms HeunSpectralTrees.Phase.Grid.Y_eq

#check HeunSpectralTrees.Phase.Grid.error_small
#print HeunSpectralTrees.Phase.Grid.error_small
#print axioms HeunSpectralTrees.Phase.Grid.error_small

#check HeunSpectralTrees.Phase.Grid.X_le
#print HeunSpectralTrees.Phase.Grid.X_le
#print axioms HeunSpectralTrees.Phase.Grid.X_le

#check HeunSpectralTrees.Phase.Grid.Y_le
#print HeunSpectralTrees.Phase.Grid.Y_le
#print axioms HeunSpectralTrees.Phase.Grid.Y_le

#check HeunSpectralTrees.Phase.equal_norms
#print HeunSpectralTrees.Phase.equal_norms
#print axioms HeunSpectralTrees.Phase.equal_norms

#check HeunSpectralTrees.Phase.components
#print HeunSpectralTrees.Phase.components
#print axioms HeunSpectralTrees.Phase.components

#check HeunSpectralTrees.Phase.even_norm
#print HeunSpectralTrees.Phase.even_norm
#print axioms HeunSpectralTrees.Phase.even_norm

#check HeunSpectralTrees.Phase.odd_eq
#print HeunSpectralTrees.Phase.odd_eq
#print axioms HeunSpectralTrees.Phase.odd_eq

#check HeunSpectralTrees.Velocity.LogEnd
#print HeunSpectralTrees.Velocity.LogEnd
#print axioms HeunSpectralTrees.Velocity.LogEnd

#check HeunSpectralTrees.Velocity.end_seam
#print HeunSpectralTrees.Velocity.end_seam
#print axioms HeunSpectralTrees.Velocity.end_seam

#check HeunSpectralTrees.Velocity.end_mean
#print HeunSpectralTrees.Velocity.end_mean
#print axioms HeunSpectralTrees.Velocity.end_mean

#check HeunSpectralTrees.Velocity.end_area
#print HeunSpectralTrees.Velocity.end_area
#print axioms HeunSpectralTrees.Velocity.end_area

#check HeunSpectralTrees.Velocity.product_bound
#print HeunSpectralTrees.Velocity.product_bound
#print axioms HeunSpectralTrees.Velocity.product_bound

#check HeunSpectralTrees.Velocity.mixed
#print HeunSpectralTrees.Velocity.mixed
#print axioms HeunSpectralTrees.Velocity.mixed

#check HeunSpectralTrees.LowRadial.armField
#print HeunSpectralTrees.LowRadial.armField
#print axioms HeunSpectralTrees.LowRadial.armField

#check HeunSpectralTrees.LowRadial.arm_pair
#print HeunSpectralTrees.LowRadial.arm_pair
#print axioms HeunSpectralTrees.LowRadial.arm_pair

#check HeunSpectralTrees.LowRadial.arm_limit
#print HeunSpectralTrees.LowRadial.arm_limit
#print axioms HeunSpectralTrees.LowRadial.arm_limit

#check HeunSpectralTrees.LowRadial.normalProbe
#print HeunSpectralTrees.LowRadial.normalProbe
#print axioms HeunSpectralTrees.LowRadial.normalProbe

#check HeunSpectralTrees.LowRadial.field_limit
#print HeunSpectralTrees.LowRadial.field_limit
#print axioms HeunSpectralTrees.LowRadial.field_limit

#check HeunSpectralTrees.LowRadial.interpolate_modes
#print HeunSpectralTrees.LowRadial.interpolate_modes
#print axioms HeunSpectralTrees.LowRadial.interpolate_modes

#check HeunSpectralTrees.LowRadial.gauge
#print HeunSpectralTrees.LowRadial.gauge
#print axioms HeunSpectralTrees.LowRadial.gauge

#check HeunSpectralTrees.LowRadial.coordinates
#print HeunSpectralTrees.LowRadial.coordinates
#print axioms HeunSpectralTrees.LowRadial.coordinates

#check HeunSpectralTrees.LowRadial.period_zero
#print HeunSpectralTrees.LowRadial.period_zero
#print axioms HeunSpectralTrees.LowRadial.period_zero

#check HeunSpectralTrees.LowRadial.gauge_c1
#print HeunSpectralTrees.LowRadial.gauge_c1
#print axioms HeunSpectralTrees.LowRadial.gauge_c1

#check HeunSpectralTrees.LowRadial.coordinates_c1
#print HeunSpectralTrees.LowRadial.coordinates_c1
#print axioms HeunSpectralTrees.LowRadial.coordinates_c1

#check HeunSpectralTrees.LowRadial.coordinates_deriv
#print HeunSpectralTrees.LowRadial.coordinates_deriv
#print axioms HeunSpectralTrees.LowRadial.coordinates_deriv

#check HeunSpectralTrees.LowRadial.scale_stationary
#print HeunSpectralTrees.LowRadial.scale_stationary
#print axioms HeunSpectralTrees.LowRadial.scale_stationary

#check HeunSpectralTrees.LowRadial.gauge_scale
#print HeunSpectralTrees.LowRadial.gauge_scale
#print axioms HeunSpectralTrees.LowRadial.gauge_scale

#check HeunSpectralTrees.LowRadial.annihilate_periods
#print HeunSpectralTrees.LowRadial.annihilate_periods
#print axioms HeunSpectralTrees.LowRadial.annihilate_periods

#check HeunSpectralTrees.LowRadial.lengths
#print HeunSpectralTrees.LowRadial.lengths
#print axioms HeunSpectralTrees.LowRadial.lengths

#check HeunSpectralTrees.LowRadial.steps
#print HeunSpectralTrees.LowRadial.steps
#print axioms HeunSpectralTrees.LowRadial.steps

#check HeunSpectralTrees.LowRadial.trace
#print HeunSpectralTrees.LowRadial.trace
#print axioms HeunSpectralTrees.LowRadial.trace

#check HeunSpectralTrees.LowRadial.Increasing
#print HeunSpectralTrees.LowRadial.Increasing
#print axioms HeunSpectralTrees.LowRadial.Increasing

#check HeunSpectralTrees.LowRadial.Increasing.cons
#print HeunSpectralTrees.LowRadial.Increasing.cons
#print axioms HeunSpectralTrees.LowRadial.Increasing.cons

#check HeunSpectralTrees.LowRadial.Increasing.nodup
#print HeunSpectralTrees.LowRadial.Increasing.nodup
#print axioms HeunSpectralTrees.LowRadial.Increasing.nodup

#check HeunSpectralTrees.LowRadial.trace_before
#print HeunSpectralTrees.LowRadial.trace_before
#print axioms HeunSpectralTrees.LowRadial.trace_before

#check HeunSpectralTrees.LowRadial.trace_head
#print HeunSpectralTrees.LowRadial.trace_head
#print axioms HeunSpectralTrees.LowRadial.trace_head

#check HeunSpectralTrees.LowRadial.trace_after
#print HeunSpectralTrees.LowRadial.trace_after
#print axioms HeunSpectralTrees.LowRadial.trace_after

#check HeunSpectralTrees.LowRadial.trace_integrable
#print HeunSpectralTrees.LowRadial.trace_integrable
#print axioms HeunSpectralTrees.LowRadial.trace_integrable

#check HeunSpectralTrees.Spatial.antiD
#print HeunSpectralTrees.Spatial.antiD
#print axioms HeunSpectralTrees.Spatial.antiD

#check HeunSpectralTrees.Spatial.antiDD
#print HeunSpectralTrees.Spatial.antiDD
#print axioms HeunSpectralTrees.Spatial.antiDD

#check HeunSpectralTrees.Spatial.antiD_deriv
#print HeunSpectralTrees.Spatial.antiD_deriv
#print axioms HeunSpectralTrees.Spatial.antiD_deriv

#check HeunSpectralTrees.Spatial.antiDD_deriv
#print HeunSpectralTrees.Spatial.antiDD_deriv
#print axioms HeunSpectralTrees.Spatial.antiDD_deriv

#check HeunSpectralTrees.Spatial.poly1_int
#print HeunSpectralTrees.Spatial.poly1_int
#print axioms HeunSpectralTrees.Spatial.poly1_int

#check HeunSpectralTrees.Spatial.poly2_int
#print HeunSpectralTrees.Spatial.poly2_int
#print axioms HeunSpectralTrees.Spatial.poly2_int

#check HeunSpectralTrees.LowContact.Sector.factors
#print HeunSpectralTrees.LowContact.Sector.factors
#print axioms HeunSpectralTrees.LowContact.Sector.factors

#check HeunSpectralTrees.LowContact.Sector.chordForm
#print HeunSpectralTrees.LowContact.Sector.chordForm
#print axioms HeunSpectralTrees.LowContact.Sector.chordForm

#check HeunSpectralTrees.LowContact.Sector.chord_form_angle
#print HeunSpectralTrees.LowContact.Sector.chord_form_angle
#print axioms HeunSpectralTrees.LowContact.Sector.chord_form_angle

#check HeunSpectralTrees.LowContact.Sector.chord_form
#print HeunSpectralTrees.LowContact.Sector.chord_form
#print axioms HeunSpectralTrees.LowContact.Sector.chord_form

#check HeunSpectralTrees.LowContact.edgeForm
#print HeunSpectralTrees.LowContact.edgeForm
#print axioms HeunSpectralTrees.LowContact.edgeForm

#check HeunSpectralTrees.LowContact.primitive
#print HeunSpectralTrees.LowContact.primitive
#print axioms HeunSpectralTrees.LowContact.primitive

#check HeunSpectralTrees.LowContact.continuous_edge
#print HeunSpectralTrees.LowContact.continuous_edge
#print axioms HeunSpectralTrees.LowContact.continuous_edge

#check HeunSpectralTrees.LowContact.integral_edge
#print HeunSpectralTrees.LowContact.integral_edge
#print axioms HeunSpectralTrees.LowContact.integral_edge

#check HeunSpectralTrees.LowContact.Sector.onYminus
#print HeunSpectralTrees.LowContact.Sector.onYminus
#print axioms HeunSpectralTrees.LowContact.Sector.onYminus

#check HeunSpectralTrees.LowContact.Sector.chord_Yminus
#print HeunSpectralTrees.LowContact.Sector.chord_Yminus
#print axioms HeunSpectralTrees.LowContact.Sector.chord_Yminus

#check HeunSpectralTrees.LowContact.Sector.no_X_nearer
#print HeunSpectralTrees.LowContact.Sector.no_X_nearer
#print axioms HeunSpectralTrees.LowContact.Sector.no_X_nearer

#check HeunSpectralTrees.LowContact.Sector.B_inside
#print HeunSpectralTrees.LowContact.Sector.B_inside
#print axioms HeunSpectralTrees.LowContact.Sector.B_inside

#check HeunSpectralTrees.LowContact.Sector.no_B_nearer
#print HeunSpectralTrees.LowContact.Sector.no_B_nearer
#print axioms HeunSpectralTrees.LowContact.Sector.no_B_nearer

#check HeunSpectralTrees.LowContact.Band
#print HeunSpectralTrees.LowContact.Band
#print axioms HeunSpectralTrees.LowContact.Band

#check HeunSpectralTrees.LowContact.step_band
#print HeunSpectralTrees.LowContact.step_band
#print axioms HeunSpectralTrees.LowContact.step_band

#check HeunSpectralTrees.LowContact.radial_band
#print HeunSpectralTrees.LowContact.radial_band
#print axioms HeunSpectralTrees.LowContact.radial_band

#check HeunSpectralTrees.LowContact.sum_bands
#print HeunSpectralTrees.LowContact.sum_bands
#print axioms HeunSpectralTrees.LowContact.sum_bands

#check HeunSpectralTrees.LowContact.radial_width
#print HeunSpectralTrees.LowContact.radial_width
#print axioms HeunSpectralTrees.LowContact.radial_width

#check HeunSpectralTrees.Geometry.control_displacement
#print HeunSpectralTrees.Geometry.control_displacement
#print axioms HeunSpectralTrees.Geometry.control_displacement

#check HeunSpectralTrees.Geometry.height_le_cost_of_slope
#print HeunSpectralTrees.Geometry.height_le_cost_of_slope
#print axioms HeunSpectralTrees.Geometry.height_le_cost_of_slope

#check HeunSpectralTrees.Geometry.height_le_cost
#print HeunSpectralTrees.Geometry.height_le_cost
#print axioms HeunSpectralTrees.Geometry.height_le_cost

#check HeunSpectralTrees.Periods.contour_coefficient_bound
#print HeunSpectralTrees.Periods.contour_coefficient_bound
#print axioms HeunSpectralTrees.Periods.contour_coefficient_bound

#check HeunSpectralTrees.Periods.ratioBound
#print HeunSpectralTrees.Periods.ratioBound
#print axioms HeunSpectralTrees.Periods.ratioBound

#check HeunSpectralTrees.Periods.eventually_ratioBound
#print HeunSpectralTrees.Periods.eventually_ratioBound
#print axioms HeunSpectralTrees.Periods.eventually_ratioBound

#check HeunSpectralTrees.Periods.bandPole.hasSum
#print HeunSpectralTrees.Periods.bandPole.hasSum
#print axioms HeunSpectralTrees.Periods.bandPole.hasSum

#check HeunSpectralTrees.Periods.norm_parameter
#print HeunSpectralTrees.Periods.norm_parameter
#print axioms HeunSpectralTrees.Periods.norm_parameter

#check HeunSpectralTrees.Periods.moment_pole_integral
#print HeunSpectralTrees.Periods.moment_pole_integral
#print axioms HeunSpectralTrees.Periods.moment_pole_integral

#check HeunSpectralTrees.Periods.exterior_pole_formula
#print HeunSpectralTrees.Periods.exterior_pole_formula
#print axioms HeunSpectralTrees.Periods.exterior_pole_formula

#check HeunSpectralTrees.Periods.shiftFactor
#print HeunSpectralTrees.Periods.shiftFactor
#print axioms HeunSpectralTrees.Periods.shiftFactor

#check HeunSpectralTrees.Periods.shiftedLift
#print HeunSpectralTrees.Periods.shiftedLift
#print axioms HeunSpectralTrees.Periods.shiftedLift

#check HeunSpectralTrees.Periods.shift_gap
#print HeunSpectralTrees.Periods.shift_gap
#print axioms HeunSpectralTrees.Periods.shift_gap

#check HeunSpectralTrees.Periods.shifted_cover
#print HeunSpectralTrees.Periods.shifted_cover
#print axioms HeunSpectralTrees.Periods.shifted_cover

#check HeunSpectralTrees.Periods.shifted_end
#print HeunSpectralTrees.Periods.shifted_end
#print axioms HeunSpectralTrees.Periods.shifted_end

#check HeunSpectralTrees.Periods.shifted_term
#print HeunSpectralTrees.Periods.shifted_term
#print axioms HeunSpectralTrees.Periods.shifted_term

#check HeunSpectralTrees.Periods.shifted_integrable
#print HeunSpectralTrees.Periods.shifted_integrable
#print axioms HeunSpectralTrees.Periods.shifted_integrable

#check HeunSpectralTrees.Operator.binomial_power
#print HeunSpectralTrees.Operator.binomial_power
#print axioms HeunSpectralTrees.Operator.binomial_power

#check HeunSpectralTrees.Operator.normalized_root
#print HeunSpectralTrees.Operator.normalized_root
#print axioms HeunSpectralTrees.Operator.normalized_root

#check HeunSpectralTrees.Operator.branchSeries_power
#print HeunSpectralTrees.Operator.branchSeries_power
#print axioms HeunSpectralTrees.Operator.branchSeries_power

#check HeunSpectralTrees.Operator.branchSeries_constant
#print HeunSpectralTrees.Operator.branchSeries_constant
#print axioms HeunSpectralTrees.Operator.branchSeries_constant

#check HeunSpectralTrees.Operator.momentPolynomial
#print HeunSpectralTrees.Operator.momentPolynomial
#print axioms HeunSpectralTrees.Operator.momentPolynomial

#check HeunSpectralTrees.Operator.momentPolynomial_eq
#print HeunSpectralTrees.Operator.momentPolynomial_eq
#print axioms HeunSpectralTrees.Operator.momentPolynomial_eq

#check HeunSpectralTrees.Operator.inverse_truncation
#print HeunSpectralTrees.Operator.inverse_truncation
#print axioms HeunSpectralTrees.Operator.inverse_truncation

#check HeunSpectralTrees.Operator.recoverPolynomial
#print HeunSpectralTrees.Operator.recoverPolynomial
#print axioms HeunSpectralTrees.Operator.recoverPolynomial

#check HeunSpectralTrees.Operator.recoverPolynomial_moments
#print HeunSpectralTrees.Operator.recoverPolynomial_moments
#print axioms HeunSpectralTrees.Operator.recoverPolynomial_moments

#check HeunSpectralTrees.Operator.radialBeta
#print HeunSpectralTrees.Operator.radialBeta
#print axioms HeunSpectralTrees.Operator.radialBeta

#check HeunSpectralTrees.Operator.radialBeta_zero
#print HeunSpectralTrees.Operator.radialBeta_zero
#print axioms HeunSpectralTrees.Operator.radialBeta_zero

#check HeunSpectralTrees.Operator.radialBeta_derivative
#print HeunSpectralTrees.Operator.radialBeta_derivative
#print axioms HeunSpectralTrees.Operator.radialBeta_derivative

#check HeunSpectralTrees.Operator.radialBeta_continuous
#print HeunSpectralTrees.Operator.radialBeta_continuous
#print axioms HeunSpectralTrees.Operator.radialBeta_continuous

#check HeunSpectralTrees.Operator.radialBeta_step
#print HeunSpectralTrees.Operator.radialBeta_step
#print axioms HeunSpectralTrees.Operator.radialBeta_step

#check HeunSpectralTrees.Operator.radialBeta_scaled
#print HeunSpectralTrees.Operator.radialBeta_scaled
#print axioms HeunSpectralTrees.Operator.radialBeta_scaled

#check HeunSpectralTrees.Operator.radialBeta_moment
#print HeunSpectralTrees.Operator.radialBeta_moment
#print axioms HeunSpectralTrees.Operator.radialBeta_moment

#check HeunSpectralTrees.Selection.poleApprox_tendsto
#print HeunSpectralTrees.Selection.poleApprox_tendsto
#print axioms HeunSpectralTrees.Selection.poleApprox_tendsto

#check HeunSpectralTrees.Selection.pole_barTest
#print HeunSpectralTrees.Selection.pole_barTest
#print axioms HeunSpectralTrees.Selection.pole_barTest

#check HeunSpectralTrees.Selection.cauchy_barTest
#print HeunSpectralTrees.Selection.cauchy_barTest
#print axioms HeunSpectralTrees.Selection.cauchy_barTest

#check HeunSpectralTrees.Selection.derivative_pole
#print HeunSpectralTrees.Selection.derivative_pole
#print axioms HeunSpectralTrees.Selection.derivative_pole

#check HeunSpectralTrees.Selection.integrable_tested_pole
#print HeunSpectralTrees.Selection.integrable_tested_pole
#print axioms HeunSpectralTrees.Selection.integrable_tested_pole

#check HeunSpectralTrees.Selection.chartDerivative_pulledField
#print HeunSpectralTrees.Selection.chartDerivative_pulledField
#print axioms HeunSpectralTrees.Selection.chartDerivative_pulledField

#check HeunSpectralTrees.Selection.tendsto_re_diskPrimitive
#print HeunSpectralTrees.Selection.tendsto_re_diskPrimitive
#print axioms HeunSpectralTrees.Selection.tendsto_re_diskPrimitive

#check HeunSpectralTrees.Selection.diskPrimitive_eq_logKernel
#print HeunSpectralTrees.Selection.diskPrimitive_eq_logKernel
#print axioms HeunSpectralTrees.Selection.diskPrimitive_eq_logKernel

#check HeunSpectralTrees.Selection.reciprocal_concentration
#print HeunSpectralTrees.Selection.reciprocal_concentration
#print axioms HeunSpectralTrees.Selection.reciprocal_concentration

#check HeunSpectralTrees.Selection.reciprocal_re_diskPrimitive
#print HeunSpectralTrees.Selection.reciprocal_re_diskPrimitive
#print axioms HeunSpectralTrees.Selection.reciprocal_re_diskPrimitive

#check HeunSpectralTrees.Selection.identify_jet_limits
#print HeunSpectralTrees.Selection.identify_jet_limits
#print axioms HeunSpectralTrees.Selection.identify_jet_limits

#check HeunSpectralTrees.Selection.eigen_subsequence
#print HeunSpectralTrees.Selection.eigen_subsequence
#print axioms HeunSpectralTrees.Selection.eigen_subsequence

#check HeunSpectralTrees.Selection.auxiliary_of_spectral_sequence
#print HeunSpectralTrees.Selection.auxiliary_of_spectral_sequence
#print axioms HeunSpectralTrees.Selection.auxiliary_of_spectral_sequence

#check HeunSpectralTrees.Selection.tendsto_jet_of_auxiliary_unique
#print HeunSpectralTrees.Selection.tendsto_jet_of_auxiliary_unique
#print axioms HeunSpectralTrees.Selection.tendsto_jet_of_auxiliary_unique

#check HeunSpectralTrees.Selection.envelope_of_local_support
#print HeunSpectralTrees.Selection.envelope_of_local_support
#print axioms HeunSpectralTrees.Selection.envelope_of_local_support

#check HeunSpectralTrees.Selection.flat_envelope
#print HeunSpectralTrees.Selection.flat_envelope
#print axioms HeunSpectralTrees.Selection.flat_envelope

#check HeunSpectralTrees.Selection.ae_logKernel_eq_of_limit
#print HeunSpectralTrees.Selection.ae_logKernel_eq_of_limit
#print axioms HeunSpectralTrees.Selection.ae_logKernel_eq_of_limit

#check HeunSpectralTrees.Selection.weak_of_ae_logKernel_limit
#print HeunSpectralTrees.Selection.weak_of_ae_logKernel_limit
#print axioms HeunSpectralTrees.Selection.weak_of_ae_logKernel_limit

#check HeunSpectralTrees.Selection.spectralMeasure_eq_zeroMeasure
#print HeunSpectralTrees.Selection.spectralMeasure_eq_zeroMeasure
#print axioms HeunSpectralTrees.Selection.spectralMeasure_eq_zeroMeasure

#check HeunSpectralTrees.Selection.ae_log_spectralMeasure
#print HeunSpectralTrees.Selection.ae_log_spectralMeasure
#print axioms HeunSpectralTrees.Selection.ae_log_spectralMeasure

#check HeunSpectralTrees.Selection.spectral_weak_of_ae_determinant
#print HeunSpectralTrees.Selection.spectral_weak_of_ae_determinant
#print axioms HeunSpectralTrees.Selection.spectral_weak_of_ae_determinant

#check HeunSpectralTrees.Finite.Low.block_07
#print HeunSpectralTrees.Finite.Low.block_07
#print axioms HeunSpectralTrees.Finite.Low.block_07

#check HeunSpectralTrees.Finite.High.Datum.upperCost
#print HeunSpectralTrees.Finite.High.Datum.upperCost
#print axioms HeunSpectralTrees.Finite.High.Datum.upperCost

#check HeunSpectralTrees.Finite.High.Datum.W_pos
#print HeunSpectralTrees.Finite.High.Datum.W_pos
#print axioms HeunSpectralTrees.Finite.High.Datum.W_pos

#check HeunSpectralTrees.Finite.High.Datum.mixed_nonneg
#print HeunSpectralTrees.Finite.High.Datum.mixed_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.mixed_nonneg

#check HeunSpectralTrees.Finite.High.Datum.quad_nonneg
#print HeunSpectralTrees.Finite.High.Datum.quad_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.quad_nonneg

#check HeunSpectralTrees.Finite.High.Datum.InBox.cost_le
#print HeunSpectralTrees.Finite.High.Datum.InBox.cost_le
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.cost_le

#check HeunSpectralTrees.Finite.High.Datum.InBox.hmixed
#print HeunSpectralTrees.Finite.High.Datum.InBox.hmixed
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hmixed

#check HeunSpectralTrees.Finite.High.Datum.InBox.hquad
#print HeunSpectralTrees.Finite.High.Datum.InBox.hquad
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hquad

#check HeunSpectralTrees.Finite.High.Datum.InBox.hr₀
#print HeunSpectralTrees.Finite.High.Datum.InBox.hr₀
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hr₀

#check HeunSpectralTrees.Finite.High.Datum.InBox.hr₁
#print HeunSpectralTrees.Finite.High.Datum.InBox.hr₁
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hr₁

#check HeunSpectralTrees.Finite.High.Datum.InBox.hr₂
#print HeunSpectralTrees.Finite.High.Datum.InBox.hr₂
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hr₂

#check HeunSpectralTrees.Finite.High.Datum.InBox.hcost
#print HeunSpectralTrees.Finite.High.Datum.InBox.hcost
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hcost

#check HeunSpectralTrees.Finite.High.Datum.InBox.cost_bound
#print HeunSpectralTrees.Finite.High.Datum.InBox.cost_bound
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.cost_bound

#check HeunSpectralTrees.Finite.High.frameStep
#print HeunSpectralTrees.Finite.High.frameStep
#print axioms HeunSpectralTrees.Finite.High.frameStep

#check HeunSpectralTrees.Finite.High.nominal_minus
#print HeunSpectralTrees.Finite.High.nominal_minus
#print axioms HeunSpectralTrees.Finite.High.nominal_minus

#check HeunSpectralTrees.Finite.High.nominal_plus
#print HeunSpectralTrees.Finite.High.nominal_plus
#print axioms HeunSpectralTrees.Finite.High.nominal_plus

#check HeunSpectralTrees.Finite.High.nominal_ratio
#print HeunSpectralTrees.Finite.High.nominal_ratio
#print axioms HeunSpectralTrees.Finite.High.nominal_ratio

#check HeunSpectralTrees.Finite.High.nominal_rotate
#print HeunSpectralTrees.Finite.High.nominal_rotate
#print axioms HeunSpectralTrees.Finite.High.nominal_rotate

#check HeunSpectralTrees.Finite.High.regular_turn
#print HeunSpectralTrees.Finite.High.regular_turn
#print axioms HeunSpectralTrees.Finite.High.regular_turn

#check HeunSpectralTrees.Finite.High.reference
#print HeunSpectralTrees.Finite.High.reference
#print axioms HeunSpectralTrees.Finite.High.reference

#check HeunSpectralTrees.Finite.High.reference_minus
#print HeunSpectralTrees.Finite.High.reference_minus
#print axioms HeunSpectralTrees.Finite.High.reference_minus

#check HeunSpectralTrees.Finite.High.reference_plus
#print HeunSpectralTrees.Finite.High.reference_plus
#print axioms HeunSpectralTrees.Finite.High.reference_plus

#check HeunSpectralTrees.Finite.High.reference_total
#print HeunSpectralTrees.Finite.High.reference_total
#print axioms HeunSpectralTrees.Finite.High.reference_total

#check HeunSpectralTrees.Finite.High.interpolate
#print HeunSpectralTrees.Finite.High.interpolate
#print axioms HeunSpectralTrees.Finite.High.interpolate

#check HeunSpectralTrees.Finite.High.total_actual
#print HeunSpectralTrees.Finite.High.total_actual
#print axioms HeunSpectralTrees.Finite.High.total_actual

#check HeunSpectralTrees.Finite.Low.axis_rotation
#print HeunSpectralTrees.Finite.Low.axis_rotation
#print axioms HeunSpectralTrees.Finite.Low.axis_rotation

#check HeunSpectralTrees.Finite.Low.axis_identity
#print HeunSpectralTrees.Finite.Low.axis_identity
#print axioms HeunSpectralTrees.Finite.Low.axis_identity

#check HeunSpectralTrees.Finite.Low.axis_data
#print HeunSpectralTrees.Finite.Low.axis_data
#print axioms HeunSpectralTrees.Finite.Low.axis_data

#check HeunSpectralTrees.Finite.Low.sectorPrimitive
#print HeunSpectralTrees.Finite.Low.sectorPrimitive
#print axioms HeunSpectralTrees.Finite.Low.sectorPrimitive

#check HeunSpectralTrees.Finite.Low.between_interior
#print HeunSpectralTrees.Finite.Low.between_interior
#print axioms HeunSpectralTrees.Finite.Low.between_interior

#check HeunSpectralTrees.Finite.Low.SectorData.vertical
#print HeunSpectralTrees.Finite.Low.SectorData.vertical
#print axioms HeunSpectralTrees.Finite.Low.SectorData.vertical

#check HeunSpectralTrees.Finite.Low.SectorData.primitive_sub
#print HeunSpectralTrees.Finite.Low.SectorData.primitive_sub
#print axioms HeunSpectralTrees.Finite.Low.SectorData.primitive_sub

#check HeunSpectralTrees.Finite.Low.SectorData.primitive_deriv
#print HeunSpectralTrees.Finite.Low.SectorData.primitive_deriv
#print axioms HeunSpectralTrees.Finite.Low.SectorData.primitive_deriv

#check HeunSpectralTrees.Finite.Low.shore_path
#print HeunSpectralTrees.Finite.Low.shore_path
#print axioms HeunSpectralTrees.Finite.Low.shore_path

#check HeunSpectralTrees.Finite.Low.shore_cycle
#print HeunSpectralTrees.Finite.Low.shore_cycle
#print axioms HeunSpectralTrees.Finite.Low.shore_cycle

#check HeunSpectralTrees.Finite.Low.shore_flux_cycle
#print HeunSpectralTrees.Finite.Low.shore_flux_cycle
#print axioms HeunSpectralTrees.Finite.Low.shore_flux_cycle

#check HeunSpectralTrees.Phase.Grid.Form
#print HeunSpectralTrees.Phase.Grid.Form
#print axioms HeunSpectralTrees.Phase.Grid.Form

#check HeunSpectralTrees.Phase.Grid.Form.val
#print HeunSpectralTrees.Phase.Grid.Form.val
#print axioms HeunSpectralTrees.Phase.Grid.Form.val

#check HeunSpectralTrees.Phase.Grid.Form.delta
#print HeunSpectralTrees.Phase.Grid.Form.delta
#print axioms HeunSpectralTrees.Phase.Grid.Form.delta

#check HeunSpectralTrees.Phase.Grid.Form.num
#print HeunSpectralTrees.Phase.Grid.Form.num
#print axioms HeunSpectralTrees.Phase.Grid.Form.num

#check HeunSpectralTrees.Phase.Grid.Form.good
#print HeunSpectralTrees.Phase.Grid.Form.good
#print axioms HeunSpectralTrees.Phase.Grid.Form.good

#check HeunSpectralTrees.Phase.Grid.Form.bound
#print HeunSpectralTrees.Phase.Grid.Form.bound
#print axioms HeunSpectralTrees.Phase.Grid.Form.bound

#check HeunSpectralTrees.Phase.Grid.Form.horizontal
#print HeunSpectralTrees.Phase.Grid.Form.horizontal
#print axioms HeunSpectralTrees.Phase.Grid.Form.horizontal

#check HeunSpectralTrees.Phase.Grid.Form.vertical
#print HeunSpectralTrees.Phase.Grid.Form.vertical
#print axioms HeunSpectralTrees.Phase.Grid.Form.vertical

#check HeunSpectralTrees.Phase.Grid.Form.shift
#print HeunSpectralTrees.Phase.Grid.Form.shift
#print axioms HeunSpectralTrees.Phase.Grid.Form.shift

#check HeunSpectralTrees.Phase.Grid.Entry
#print HeunSpectralTrees.Phase.Grid.Entry
#print axioms HeunSpectralTrees.Phase.Grid.Entry

#check HeunSpectralTrees.Phase.Grid.Entry.good
#print HeunSpectralTrees.Phase.Grid.Entry.good
#print axioms HeunSpectralTrees.Phase.Grid.Entry.good

#check HeunSpectralTrees.Phase.Grid.Entry.value
#print HeunSpectralTrees.Phase.Grid.Entry.value
#print axioms HeunSpectralTrees.Phase.Grid.Entry.value

#check HeunSpectralTrees.Phase.Grid.Entry.shift
#print HeunSpectralTrees.Phase.Grid.Entry.shift
#print axioms HeunSpectralTrees.Phase.Grid.Entry.shift

#check HeunSpectralTrees.Phase.Grid.Entry.interpolate
#print HeunSpectralTrees.Phase.Grid.Entry.interpolate
#print axioms HeunSpectralTrees.Phase.Grid.Entry.interpolate

#check HeunSpectralTrees.Phase.Grid.tests
#print HeunSpectralTrees.Phase.Grid.tests
#print axioms HeunSpectralTrees.Phase.Grid.tests

#check HeunSpectralTrees.Phase.Grid.tests_good
#print HeunSpectralTrees.Phase.Grid.tests_good
#print axioms HeunSpectralTrees.Phase.Grid.tests_good

#check HeunSpectralTrees.Phase.odd_integral
#print HeunSpectralTrees.Phase.odd_integral
#print axioms HeunSpectralTrees.Phase.odd_integral

#check HeunSpectralTrees.Phase.odd_universal
#print HeunSpectralTrees.Phase.odd_universal
#print axioms HeunSpectralTrees.Phase.odd_universal

#check HeunSpectralTrees.Phase.midpoint
#print HeunSpectralTrees.Phase.midpoint
#print axioms HeunSpectralTrees.Phase.midpoint

#check HeunSpectralTrees.Phase.odd_small
#print HeunSpectralTrees.Phase.odd_small
#print axioms HeunSpectralTrees.Phase.odd_small

#check HeunSpectralTrees.Phase.Grid.scale
#print HeunSpectralTrees.Phase.Grid.scale
#print axioms HeunSpectralTrees.Phase.Grid.scale

#check HeunSpectralTrees.Phase.Grid.rounded
#print HeunSpectralTrees.Phase.Grid.rounded
#print axioms HeunSpectralTrees.Phase.Grid.rounded

#check HeunSpectralTrees.Phase.Grid.roundedPair
#print HeunSpectralTrees.Phase.Grid.roundedPair
#print axioms HeunSpectralTrees.Phase.Grid.roundedPair

#check HeunSpectralTrees.Phase.Grid.comp_le
#print HeunSpectralTrees.Phase.Grid.comp_le
#print axioms HeunSpectralTrees.Phase.Grid.comp_le

#check HeunSpectralTrees.Phase.Grid.rounded_le
#print HeunSpectralTrees.Phase.Grid.rounded_le
#print axioms HeunSpectralTrees.Phase.Grid.rounded_le

#check HeunSpectralTrees.Phase.Grid.rounded_X
#print HeunSpectralTrees.Phase.Grid.rounded_X
#print axioms HeunSpectralTrees.Phase.Grid.rounded_X

#check HeunSpectralTrees.Phase.Grid.rounded_Y
#print HeunSpectralTrees.Phase.Grid.rounded_Y
#print axioms HeunSpectralTrees.Phase.Grid.rounded_Y

#check HeunSpectralTrees.LowRadial.density_pos
#print HeunSpectralTrees.LowRadial.density_pos
#print axioms HeunSpectralTrees.LowRadial.density_pos

#check HeunSpectralTrees.LowRadial.density_ae
#print HeunSpectralTrees.LowRadial.density_ae
#print axioms HeunSpectralTrees.LowRadial.density_ae

#check HeunSpectralTrees.LowRadial.open_integral_pos
#print HeunSpectralTrees.LowRadial.open_integral_pos
#print axioms HeunSpectralTrees.LowRadial.open_integral_pos

#check HeunSpectralTrees.LowRadial.lengths_pos
#print HeunSpectralTrees.LowRadial.lengths_pos
#print axioms HeunSpectralTrees.LowRadial.lengths_pos

#check HeunSpectralTrees.LowRadial.integral_head
#print HeunSpectralTrees.LowRadial.integral_head
#print axioms HeunSpectralTrees.LowRadial.integral_head

#check HeunSpectralTrees.LowRadial.contour_segments
#print HeunSpectralTrees.LowRadial.contour_segments
#print axioms HeunSpectralTrees.LowRadial.contour_segments

#check HeunSpectralTrees.LowRadial.targetStep
#print HeunSpectralTrees.LowRadial.targetStep
#print axioms HeunSpectralTrees.LowRadial.targetStep

#check HeunSpectralTrees.LowRadial.target_segments
#print HeunSpectralTrees.LowRadial.target_segments
#print axioms HeunSpectralTrees.LowRadial.target_segments

#check HeunSpectralTrees.LowRadial.radial_segments
#print HeunSpectralTrees.LowRadial.radial_segments
#print axioms HeunSpectralTrees.LowRadial.radial_segments

#check HeunSpectralTrees.LowRadial.StarPath
#print HeunSpectralTrees.LowRadial.StarPath
#print axioms HeunSpectralTrees.LowRadial.StarPath

#check HeunSpectralTrees.LowRadial.StarPath.period_rank
#print HeunSpectralTrees.LowRadial.StarPath.period_rank
#print axioms HeunSpectralTrees.LowRadial.StarPath.period_rank

#check HeunSpectralTrees.LowRadial.StarPath.coordinate_rank
#print HeunSpectralTrees.LowRadial.StarPath.coordinate_rank
#print axioms HeunSpectralTrees.LowRadial.StarPath.coordinate_rank

#check HeunSpectralTrees.LowRadial.symmetric_trace
#print HeunSpectralTrees.LowRadial.symmetric_trace
#print axioms HeunSpectralTrees.LowRadial.symmetric_trace

#check HeunSpectralTrees.Spatial.monomial_integral
#print HeunSpectralTrees.Spatial.monomial_integral
#print axioms HeunSpectralTrees.Spatial.monomial_integral

#check HeunSpectralTrees.Spatial.weight_int
#print HeunSpectralTrees.Spatial.weight_int
#print axioms HeunSpectralTrees.Spatial.weight_int

#check HeunSpectralTrees.Spatial.integrand_error
#print HeunSpectralTrees.Spatial.integrand_error
#print axioms HeunSpectralTrees.Spatial.integrand_error

#check HeunSpectralTrees.Spatial.meanD_error
#print HeunSpectralTrees.Spatial.meanD_error
#print axioms HeunSpectralTrees.Spatial.meanD_error

#check HeunSpectralTrees.Spatial.meanDD_error
#print HeunSpectralTrees.Spatial.meanDD_error
#print axioms HeunSpectralTrees.Spatial.meanDD_error

#check HeunSpectralTrees.LowContact.Motion.unit
#print HeunSpectralTrees.LowContact.Motion.unit
#print axioms HeunSpectralTrees.LowContact.Motion.unit

#check HeunSpectralTrees.LowContact.Motion.core
#print HeunSpectralTrees.LowContact.Motion.core
#print axioms HeunSpectralTrees.LowContact.Motion.core

#check HeunSpectralTrees.LowContact.Motion.Arc
#print HeunSpectralTrees.LowContact.Motion.Arc
#print axioms HeunSpectralTrees.LowContact.Motion.Arc

#check HeunSpectralTrees.LowContact.Motion.Arc.density
#print HeunSpectralTrees.LowContact.Motion.Arc.density
#print axioms HeunSpectralTrees.LowContact.Motion.Arc.density

#check HeunSpectralTrees.LowContact.Motion.Arc.value
#print HeunSpectralTrees.LowContact.Motion.Arc.value
#print axioms HeunSpectralTrees.LowContact.Motion.Arc.value

#check HeunSpectralTrees.LowContact.Motion.Arc.prefix
#print HeunSpectralTrees.LowContact.Motion.Arc.prefix
#print axioms HeunSpectralTrees.LowContact.Motion.Arc.prefix

#check HeunSpectralTrees.LowContact.Motion.Admissible
#print HeunSpectralTrees.LowContact.Motion.Admissible
#print axioms HeunSpectralTrees.LowContact.Motion.Admissible

#check HeunSpectralTrees.LowContact.Motion.Admissible.integrable
#print HeunSpectralTrees.LowContact.Motion.Admissible.integrable
#print axioms HeunSpectralTrees.LowContact.Motion.Admissible.integrable

#check HeunSpectralTrees.LowContact.Motion.Arc.full
#print HeunSpectralTrees.LowContact.Motion.Arc.full
#print axioms HeunSpectralTrees.LowContact.Motion.Arc.full

#check HeunSpectralTrees.LowContact.Motion.Admissible.increment
#print HeunSpectralTrees.LowContact.Motion.Admissible.increment
#print axioms HeunSpectralTrees.LowContact.Motion.Admissible.increment

#check HeunSpectralTrees.LowContact.Motion.propagate
#print HeunSpectralTrees.LowContact.Motion.propagate
#print axioms HeunSpectralTrees.LowContact.Motion.propagate

#check HeunSpectralTrees.LowContact.Motion.segment_inside
#print HeunSpectralTrees.LowContact.Motion.segment_inside
#print axioms HeunSpectralTrees.LowContact.Motion.segment_inside

#check HeunSpectralTrees.LowContact.integral_enclosed
#print HeunSpectralTrees.LowContact.integral_enclosed
#print axioms HeunSpectralTrees.LowContact.integral_enclosed

#check HeunSpectralTrees.LowContact.liftError
#print HeunSpectralTrees.LowContact.liftError
#print axioms HeunSpectralTrees.LowContact.liftError

#check HeunSpectralTrees.LowContact.liftError_eq
#print HeunSpectralTrees.LowContact.liftError_eq
#print axioms HeunSpectralTrees.LowContact.liftError_eq

#check HeunSpectralTrees.LowContact.liftError_continuous
#print HeunSpectralTrees.LowContact.liftError_continuous
#print axioms HeunSpectralTrees.LowContact.liftError_continuous

#check HeunSpectralTrees.LowContact.Cut
#print HeunSpectralTrees.LowContact.Cut
#print axioms HeunSpectralTrees.LowContact.Cut

#check HeunSpectralTrees.LowContact.Sector.commonYX
#print HeunSpectralTrees.LowContact.Sector.commonYX
#print axioms HeunSpectralTrees.LowContact.Sector.commonYX

#check HeunSpectralTrees.LowContact.Sector.commonXB
#print HeunSpectralTrees.LowContact.Sector.commonXB
#print axioms HeunSpectralTrees.LowContact.Sector.commonXB

#check HeunSpectralTrees.LowContact.Sector.YX
#print HeunSpectralTrees.LowContact.Sector.YX
#print axioms HeunSpectralTrees.LowContact.Sector.YX

#check HeunSpectralTrees.LowContact.Sector.XB
#print HeunSpectralTrees.LowContact.Sector.XB
#print axioms HeunSpectralTrees.LowContact.Sector.XB

#check HeunSpectralTrees.LowContact.Sector.no_Y_nearer
#print HeunSpectralTrees.LowContact.Sector.no_Y_nearer
#print axioms HeunSpectralTrees.LowContact.Sector.no_Y_nearer

#check HeunSpectralTrees.LowContact.Sector.tailpoint
#print HeunSpectralTrees.LowContact.Sector.tailpoint
#print axioms HeunSpectralTrees.LowContact.Sector.tailpoint

#check HeunSpectralTrees.Geometry.IsFlatAt
#print HeunSpectralTrees.Geometry.IsFlatAt
#print axioms HeunSpectralTrees.Geometry.IsFlatAt

#check HeunSpectralTrees.Geometry.IsFlatAt.rotate
#print HeunSpectralTrees.Geometry.IsFlatAt.rotate
#print axioms HeunSpectralTrees.Geometry.IsFlatAt.rotate

#check HeunSpectralTrees.Geometry.IsFlatAt.continuousAt
#print HeunSpectralTrees.Geometry.IsFlatAt.continuousAt
#print axioms HeunSpectralTrees.Geometry.IsFlatAt.continuousAt

#check HeunSpectralTrees.Geometry.rotate_to_real
#print HeunSpectralTrees.Geometry.rotate_to_real
#print axioms HeunSpectralTrees.Geometry.rotate_to_real

#check HeunSpectralTrees.Geometry.flat_chord_le_cost
#print HeunSpectralTrees.Geometry.flat_chord_le_cost
#print axioms HeunSpectralTrees.Geometry.flat_chord_le_cost

#check HeunSpectralTrees.Geometry.distanceTo_prefix
#print HeunSpectralTrees.Geometry.distanceTo_prefix
#print axioms HeunSpectralTrees.Geometry.distanceTo_prefix

#check HeunSpectralTrees.Geometry.flat_chord_le_distance
#print HeunSpectralTrees.Geometry.flat_chord_le_distance
#print axioms HeunSpectralTrees.Geometry.flat_chord_le_distance

#check HeunSpectralTrees.Geometry.flat_lower
#print HeunSpectralTrees.Geometry.flat_lower
#print axioms HeunSpectralTrees.Geometry.flat_lower

#check HeunSpectralTrees.Geometry.IsHigh
#print HeunSpectralTrees.Geometry.IsHigh
#print axioms HeunSpectralTrees.Geometry.IsHigh

#check HeunSpectralTrees.Geometry.eventually_isHigh
#print HeunSpectralTrees.Geometry.eventually_isHigh
#print axioms HeunSpectralTrees.Geometry.eventually_isHigh

#check HeunSpectralTrees.Geometry.IsHigh.crossing
#print HeunSpectralTrees.Geometry.IsHigh.crossing
#print axioms HeunSpectralTrees.Geometry.IsHigh.crossing

#check HeunSpectralTrees.Geometry.distanceTo_le_point
#print HeunSpectralTrees.Geometry.distanceTo_le_point
#print axioms HeunSpectralTrees.Geometry.distanceTo_le_point

#check HeunSpectralTrees.Geometry.IsHigh.lower
#print HeunSpectralTrees.Geometry.IsHigh.lower
#print axioms HeunSpectralTrees.Geometry.IsHigh.lower

#check HeunSpectralTrees.Geometry.radial
#print HeunSpectralTrees.Geometry.radial
#print axioms HeunSpectralTrees.Geometry.radial

#check HeunSpectralTrees.Geometry.radial_continuous
#print HeunSpectralTrees.Geometry.radial_continuous
#print axioms HeunSpectralTrees.Geometry.radial_continuous

#check HeunSpectralTrees.Geometry.radial_deriv
#print HeunSpectralTrees.Geometry.radial_deriv
#print axioms HeunSpectralTrees.Geometry.radial_deriv

#check HeunSpectralTrees.Geometry.radial_slope
#print HeunSpectralTrees.Geometry.radial_slope
#print axioms HeunSpectralTrees.Geometry.radial_slope

#check HeunSpectralTrees.Geometry.radial_cost
#print HeunSpectralTrees.Geometry.radial_cost
#print axioms HeunSpectralTrees.Geometry.radial_cost

#check HeunSpectralTrees.Geometry.radial_lower
#print HeunSpectralTrees.Geometry.radial_lower
#print axioms HeunSpectralTrees.Geometry.radial_lower

#check HeunSpectralTrees.Periods.bandZ
#print HeunSpectralTrees.Periods.bandZ
#print axioms HeunSpectralTrees.Periods.bandZ

#check HeunSpectralTrees.Periods.bandY
#print HeunSpectralTrees.Periods.bandY
#print axioms HeunSpectralTrees.Periods.bandY

#check HeunSpectralTrees.Periods.etaDensity
#print HeunSpectralTrees.Periods.etaDensity
#print axioms HeunSpectralTrees.Periods.etaDensity

#check HeunSpectralTrees.Periods.bandResidue
#print HeunSpectralTrees.Periods.bandResidue
#print axioms HeunSpectralTrees.Periods.bandResidue

#check HeunSpectralTrees.Periods.onBand
#print HeunSpectralTrees.Periods.onBand
#print axioms HeunSpectralTrees.Periods.onBand

#check HeunSpectralTrees.Periods.norm_parameter_lt
#print HeunSpectralTrees.Periods.norm_parameter_lt
#print axioms HeunSpectralTrees.Periods.norm_parameter_lt

#check HeunSpectralTrees.Periods.onBand.nonzero
#print HeunSpectralTrees.Periods.onBand.nonzero
#print axioms HeunSpectralTrees.Periods.onBand.nonzero

#check HeunSpectralTrees.Periods.onBand.start
#print HeunSpectralTrees.Periods.onBand.start
#print axioms HeunSpectralTrees.Periods.onBand.start

#check HeunSpectralTrees.Periods.onBand.limit
#print HeunSpectralTrees.Periods.onBand.limit
#print axioms HeunSpectralTrees.Periods.onBand.limit

#check HeunSpectralTrees.Periods.onBand.pullback
#print HeunSpectralTrees.Periods.onBand.pullback
#print axioms HeunSpectralTrees.Periods.onBand.pullback

#check HeunSpectralTrees.Periods.onBand.residue_continuous
#print HeunSpectralTrees.Periods.onBand.residue_continuous
#print axioms HeunSpectralTrees.Periods.onBand.residue_continuous

#check HeunSpectralTrees.Periods.onBand.integrable
#print HeunSpectralTrees.Periods.onBand.integrable
#print axioms HeunSpectralTrees.Periods.onBand.integrable

#check HeunSpectralTrees.Periods.exterior_relative_period
#print HeunSpectralTrees.Periods.exterior_relative_period
#print axioms HeunSpectralTrees.Periods.exterior_relative_period

#check HeunSpectralTrees.Periods.pf_transported
#print HeunSpectralTrees.Periods.pf_transported
#print axioms HeunSpectralTrees.Periods.pf_transported

#check HeunSpectralTrees.potential
#print HeunSpectralTrees.potential
#print axioms HeunSpectralTrees.potential

#check HeunSpectralTrees.potential_at_atom
#print HeunSpectralTrees.potential_at_atom
#print axioms HeunSpectralTrees.potential_at_atom

#check HeunSpectralTrees.potential_of_integrable
#print HeunSpectralTrees.potential_of_integrable
#print axioms HeunSpectralTrees.potential_of_integrable

#check HeunSpectralTrees.log_integrable_ae
#print HeunSpectralTrees.log_integrable_ae
#print axioms HeunSpectralTrees.log_integrable_ae

#check HeunSpectralTrees.potential_ae
#print HeunSpectralTrees.potential_ae
#print axioms HeunSpectralTrees.potential_ae

#check HeunSpectralTrees.potential_gradient
#print HeunSpectralTrees.potential_gradient
#print axioms HeunSpectralTrees.potential_gradient

#check HeunSpectralTrees.Operator.rootFactor
#print HeunSpectralTrees.Operator.rootFactor
#print axioms HeunSpectralTrees.Operator.rootFactor

#check HeunSpectralTrees.Operator.rootFactor_constant
#print HeunSpectralTrees.Operator.rootFactor_constant
#print axioms HeunSpectralTrees.Operator.rootFactor_constant

#check HeunSpectralTrees.Operator.rootFactor_power
#print HeunSpectralTrees.Operator.rootFactor_power
#print axioms HeunSpectralTrees.Operator.rootFactor_power

#check HeunSpectralTrees.Operator.roots_power
#print HeunSpectralTrees.Operator.roots_power
#print axioms HeunSpectralTrees.Operator.roots_power

#check HeunSpectralTrees.Operator.normalized_root_unique
#print HeunSpectralTrees.Operator.normalized_root_unique
#print axioms HeunSpectralTrees.Operator.normalized_root_unique

#check HeunSpectralTrees.Operator.branchSeries_product
#print HeunSpectralTrees.Operator.branchSeries_product
#print axioms HeunSpectralTrees.Operator.branchSeries_product

#check HeunSpectralTrees.Operator.moment_product
#print HeunSpectralTrees.Operator.moment_product
#print axioms HeunSpectralTrees.Operator.moment_product

#check HeunSpectralTrees.Energy.holTest
#print HeunSpectralTrees.Energy.holTest
#print axioms HeunSpectralTrees.Energy.holTest

#check HeunSpectralTrees.Energy.direction_formula
#print HeunSpectralTrees.Energy.direction_formula
#print axioms HeunSpectralTrees.Energy.direction_formula

#check HeunSpectralTrees.Energy.pole_test_integrable
#print HeunSpectralTrees.Energy.pole_test_integrable
#print axioms HeunSpectralTrees.Energy.pole_test_integrable

#check HeunSpectralTrees.Energy.barDiff_re_im
#print HeunSpectralTrees.Energy.barDiff_re_im
#print axioms HeunSpectralTrees.Energy.barDiff_re_im

#check HeunSpectralTrees.Energy.complex_pole_test
#print HeunSpectralTrees.Energy.complex_pole_test
#print axioms HeunSpectralTrees.Energy.complex_pole_test

#check HeunSpectralTrees.Selection.ChartDerivative.congr
#print HeunSpectralTrees.Selection.ChartDerivative.congr
#print axioms HeunSpectralTrees.Selection.ChartDerivative.congr

#check HeunSpectralTrees.Selection.PositiveBarOn.congr
#print HeunSpectralTrees.Selection.PositiveBarOn.congr
#print axioms HeunSpectralTrees.Selection.PositiveBarOn.congr

#check HeunSpectralTrees.Selection.weak_flat_envelope
#print HeunSpectralTrees.Selection.weak_flat_envelope
#print axioms HeunSpectralTrees.Selection.weak_flat_envelope

#check HeunSpectralTrees.Selection.path_bound
#print HeunSpectralTrees.Selection.path_bound
#print axioms HeunSpectralTrees.Selection.path_bound

#check HeunSpectralTrees.Selection.path_bound_except
#print HeunSpectralTrees.Selection.path_bound_except
#print axioms HeunSpectralTrees.Selection.path_bound_except

#check HeunSpectralTrees.Selection.continue_log_polynomials
#print HeunSpectralTrees.Selection.continue_log_polynomials
#print axioms HeunSpectralTrees.Selection.continue_log_polynomials

#check HeunSpectralTrees.Selection.complexBar
#print HeunSpectralTrees.Selection.complexBar
#print axioms HeunSpectralTrees.Selection.complexBar

#check HeunSpectralTrees.Selection.complexBar_continuous
#print HeunSpectralTrees.Selection.complexBar_continuous
#print axioms HeunSpectralTrees.Selection.complexBar_continuous

#check HeunSpectralTrees.Selection.complexBar_compact
#print HeunSpectralTrees.Selection.complexBar_compact
#print axioms HeunSpectralTrees.Selection.complexBar_compact

#check HeunSpectralTrees.Selection.complexBar_holomorphic
#print HeunSpectralTrees.Selection.complexBar_holomorphic
#print axioms HeunSpectralTrees.Selection.complexBar_holomorphic

#check HeunSpectralTrees.Selection.complexBar_re_im
#print HeunSpectralTrees.Selection.complexBar_re_im
#print axioms HeunSpectralTrees.Selection.complexBar_re_im

#check HeunSpectralTrees.Selection.real_pole_integrable
#print HeunSpectralTrees.Selection.real_pole_integrable
#print axioms HeunSpectralTrees.Selection.real_pole_integrable

#check HeunSpectralTrees.Selection.complex_test_pole
#print HeunSpectralTrees.Selection.complex_test_pole
#print axioms HeunSpectralTrees.Selection.complex_test_pole

#check HeunSpectralTrees.Selection.auxiliary_equation_iff
#print HeunSpectralTrees.Selection.auxiliary_equation_iff
#print axioms HeunSpectralTrees.Selection.auxiliary_equation_iff

#check HeunSpectralTrees.Selection.auxiliary_at_root_iff
#print HeunSpectralTrees.Selection.auxiliary_at_root_iff
#print axioms HeunSpectralTrees.Selection.auxiliary_at_root_iff

#check HeunSpectralTrees.Selection.spectral_test
#print HeunSpectralTrees.Selection.spectral_test
#print axioms HeunSpectralTrees.Selection.spectral_test

#check HeunSpectralTrees.Finite.Low.block_08
#print HeunSpectralTrees.Finite.Low.block_08
#print axioms HeunSpectralTrees.Finite.Low.block_08

#check HeunSpectralTrees.Finite.High.Datum.accept_sound
#print HeunSpectralTrees.Finite.High.Datum.accept_sound
#print axioms HeunSpectralTrees.Finite.High.Datum.accept_sound

#check HeunSpectralTrees.Finite.High.Datum.check_sound
#print HeunSpectralTrees.Finite.High.Datum.check_sound
#print axioms HeunSpectralTrees.Finite.High.Datum.check_sound

#check HeunSpectralTrees.Finite.High.rootCheck
#print HeunSpectralTrees.Finite.High.rootCheck
#print axioms HeunSpectralTrees.Finite.High.rootCheck

#check HeunSpectralTrees.Finite.High.root_sound
#print HeunSpectralTrees.Finite.High.root_sound
#print axioms HeunSpectralTrees.Finite.High.root_sound

#check HeunSpectralTrees.Finite.High.pointwise_of_roots
#print HeunSpectralTrees.Finite.High.pointwise_of_roots
#print axioms HeunSpectralTrees.Finite.High.pointwise_of_roots

#check HeunSpectralTrees.Finite.High.frames
#print HeunSpectralTrees.Finite.High.frames
#print axioms HeunSpectralTrees.Finite.High.frames

#check HeunSpectralTrees.Finite.High.frame_order
#print HeunSpectralTrees.Finite.High.frame_order
#print axioms HeunSpectralTrees.Finite.High.frame_order

#check HeunSpectralTrees.Finite.High.frames_ne
#print HeunSpectralTrees.Finite.High.frames_ne
#print axioms HeunSpectralTrees.Finite.High.frames_ne

#check HeunSpectralTrees.Finite.High.frames_step
#print HeunSpectralTrees.Finite.High.frames_step
#print axioms HeunSpectralTrees.Finite.High.frames_step

#check HeunSpectralTrees.Finite.Low.primitive_bot
#print HeunSpectralTrees.Finite.Low.primitive_bot
#print axioms HeunSpectralTrees.Finite.Low.primitive_bot

#check HeunSpectralTrees.Finite.Low.SectorData.tip_interior
#print HeunSpectralTrees.Finite.Low.SectorData.tip_interior
#print axioms HeunSpectralTrees.Finite.Low.SectorData.tip_interior

#check HeunSpectralTrees.Finite.Low.sectorGap
#print HeunSpectralTrees.Finite.Low.sectorGap
#print axioms HeunSpectralTrees.Finite.Low.sectorGap

#check HeunSpectralTrees.Finite.Low.gap_zero
#print HeunSpectralTrees.Finite.Low.gap_zero
#print axioms HeunSpectralTrees.Finite.Low.gap_zero

#check HeunSpectralTrees.Finite.Low.gap_inside
#print HeunSpectralTrees.Finite.Low.gap_inside
#print axioms HeunSpectralTrees.Finite.Low.gap_inside

#check HeunSpectralTrees.Finite.Low.gap_limits
#print HeunSpectralTrees.Finite.Low.gap_limits
#print axioms HeunSpectralTrees.Finite.Low.gap_limits

#check HeunSpectralTrees.Finite.Low.SectorData.tip_equal
#print HeunSpectralTrees.Finite.Low.SectorData.tip_equal
#print axioms HeunSpectralTrees.Finite.Low.SectorData.tip_equal

#check HeunSpectralTrees.Finite.Low.pairs
#print HeunSpectralTrees.Finite.Low.pairs
#print axioms HeunSpectralTrees.Finite.Low.pairs

#check HeunSpectralTrees.Finite.Low.signedForm
#print HeunSpectralTrees.Finite.Low.signedForm
#print axioms HeunSpectralTrees.Finite.Low.signedForm

#check HeunSpectralTrees.Finite.Low.pairs_succ
#print HeunSpectralTrees.Finite.Low.pairs_succ
#print axioms HeunSpectralTrees.Finite.Low.pairs_succ

#check HeunSpectralTrees.Finite.Low.area_normalization
#print HeunSpectralTrees.Finite.Low.area_normalization
#print axioms HeunSpectralTrees.Finite.Low.area_normalization

#check HeunSpectralTrees.Finite.Low.fluxForm
#print HeunSpectralTrees.Finite.Low.fluxForm
#print axioms HeunSpectralTrees.Finite.Low.fluxForm

#check HeunSpectralTrees.Finite.Low.areaBar
#print HeunSpectralTrees.Finite.Low.areaBar
#print axioms HeunSpectralTrees.Finite.Low.areaBar

#check HeunSpectralTrees.Finite.Low.areaBar_mul
#print HeunSpectralTrees.Finite.Low.areaBar_mul
#print axioms HeunSpectralTrees.Finite.Low.areaBar_mul

#check HeunSpectralTrees.Finite.Low.areaBar_analytic
#print HeunSpectralTrees.Finite.Low.areaBar_analytic
#print axioms HeunSpectralTrees.Finite.Low.areaBar_analytic

#check HeunSpectralTrees.Finite.Low.areaBar_conj
#print HeunSpectralTrees.Finite.Low.areaBar_conj
#print axioms HeunSpectralTrees.Finite.Low.areaBar_conj

#check HeunSpectralTrees.Finite.Low.SectorData.flux_deriv
#print HeunSpectralTrees.Finite.Low.SectorData.flux_deriv
#print axioms HeunSpectralTrees.Finite.Low.SectorData.flux_deriv

#check HeunSpectralTrees.Finite.Low.SectorData.stokes
#print HeunSpectralTrees.Finite.Low.SectorData.stokes
#print axioms HeunSpectralTrees.Finite.Low.SectorData.stokes

#check HeunSpectralTrees.Phase.Grid.tests_cover
#print HeunSpectralTrees.Phase.Grid.tests_cover
#print axioms HeunSpectralTrees.Phase.Grid.tests_cover

#check HeunSpectralTrees.Phase.Grid.packed
#print HeunSpectralTrees.Phase.Grid.packed
#print axioms HeunSpectralTrees.Phase.Grid.packed

#check HeunSpectralTrees.Phase.Grid.comp
#print HeunSpectralTrees.Phase.Grid.comp
#print axioms HeunSpectralTrees.Phase.Grid.comp

#check HeunSpectralTrees.Phase.Grid.rx
#print HeunSpectralTrees.Phase.Grid.rx
#print axioms HeunSpectralTrees.Phase.Grid.rx

#check HeunSpectralTrees.Phase.Grid.ry
#print HeunSpectralTrees.Phase.Grid.ry
#print axioms HeunSpectralTrees.Phase.Grid.ry

#check HeunSpectralTrees.Phase.Grid.correct
#print HeunSpectralTrees.Phase.Grid.correct
#print axioms HeunSpectralTrees.Phase.Grid.correct

#check HeunSpectralTrees.Phase.Grid.block
#print HeunSpectralTrees.Phase.Grid.block
#print axioms HeunSpectralTrees.Phase.Grid.block

#check HeunSpectralTrees.Phase.Grid.correct_of_block
#print HeunSpectralTrees.Phase.Grid.correct_of_block
#print axioms HeunSpectralTrees.Phase.Grid.correct_of_block

#check HeunSpectralTrees.Phase.Single
#print HeunSpectralTrees.Phase.Single
#print axioms HeunSpectralTrees.Phase.Single

#check HeunSpectralTrees.Phase.even_poly
#print HeunSpectralTrees.Phase.even_poly
#print axioms HeunSpectralTrees.Phase.even_poly

#check HeunSpectralTrees.Phase.endpoint_pair
#print HeunSpectralTrees.Phase.endpoint_pair
#print axioms HeunSpectralTrees.Phase.endpoint_pair

#check HeunSpectralTrees.Phase.quadratic
#print HeunSpectralTrees.Phase.quadratic
#print axioms HeunSpectralTrees.Phase.quadratic

#check HeunSpectralTrees.Phase.single_of_pair
#print HeunSpectralTrees.Phase.single_of_pair
#print axioms HeunSpectralTrees.Phase.single_of_pair

#check HeunSpectralTrees.Phase.single_large
#print HeunSpectralTrees.Phase.single_large
#print axioms HeunSpectralTrees.Phase.single_large

#check HeunSpectralTrees.Phase.sincUpper
#print HeunSpectralTrees.Phase.sincUpper
#print axioms HeunSpectralTrees.Phase.sincUpper

#check HeunSpectralTrees.Phase.single_cell
#print HeunSpectralTrees.Phase.single_cell
#print axioms HeunSpectralTrees.Phase.single_cell

#check HeunSpectralTrees.LowRadial.AxisTraces
#print HeunSpectralTrees.LowRadial.AxisTraces
#print axioms HeunSpectralTrees.LowRadial.AxisTraces

#check HeunSpectralTrees.LowRadial.axes_subset
#print HeunSpectralTrees.LowRadial.axes_subset
#print axioms HeunSpectralTrees.LowRadial.axes_subset

#check HeunSpectralTrees.LowRadial.positive_tips_of_axes
#print HeunSpectralTrees.LowRadial.positive_tips_of_axes
#print axioms HeunSpectralTrees.LowRadial.positive_tips_of_axes

#check HeunSpectralTrees.LowRadial.blend
#print HeunSpectralTrees.LowRadial.blend
#print axioms HeunSpectralTrees.LowRadial.blend

#check HeunSpectralTrees.LowRadial.ratios
#print HeunSpectralTrees.LowRadial.ratios
#print axioms HeunSpectralTrees.LowRadial.ratios

#check HeunSpectralTrees.LowRadial.blend_ne
#print HeunSpectralTrees.LowRadial.blend_ne
#print axioms HeunSpectralTrees.LowRadial.blend_ne

#check HeunSpectralTrees.LowRadial.ratios_c1
#print HeunSpectralTrees.LowRadial.ratios_c1
#print axioms HeunSpectralTrees.LowRadial.ratios_c1

#check HeunSpectralTrees.LowRadial.StarPath.Lengths
#print HeunSpectralTrees.LowRadial.StarPath.Lengths
#print axioms HeunSpectralTrees.LowRadial.StarPath.Lengths

#check HeunSpectralTrees.LowRadial.StarPath.Lengths.zero_ne
#print HeunSpectralTrees.LowRadial.StarPath.Lengths.zero_ne
#print axioms HeunSpectralTrees.LowRadial.StarPath.Lengths.zero_ne

#check HeunSpectralTrees.LowRadial.StarPath.Lengths.point
#print HeunSpectralTrees.LowRadial.StarPath.Lengths.point
#print axioms HeunSpectralTrees.LowRadial.StarPath.Lengths.point

#check HeunSpectralTrees.LowRadial.StarPath.Lengths.germ
#print HeunSpectralTrees.LowRadial.StarPath.Lengths.germ
#print axioms HeunSpectralTrees.LowRadial.StarPath.Lengths.germ

#check HeunSpectralTrees.LowRadial.coordinates_scale
#print HeunSpectralTrees.LowRadial.coordinates_scale
#print axioms HeunSpectralTrees.LowRadial.coordinates_scale

#check HeunSpectralTrees.LowRadial.StarPath.only_scaling
#print HeunSpectralTrees.LowRadial.StarPath.only_scaling
#print axioms HeunSpectralTrees.LowRadial.StarPath.only_scaling

#check HeunSpectralTrees.LowRadial.StarPath.rigidity
#print HeunSpectralTrees.LowRadial.StarPath.rigidity
#print axioms HeunSpectralTrees.LowRadial.StarPath.rigidity

#check HeunSpectralTrees.LowRadial.StarPath.anchored
#print HeunSpectralTrees.LowRadial.StarPath.anchored
#print axioms HeunSpectralTrees.LowRadial.StarPath.anchored

#check HeunSpectralTrees.Spatial.distanceSq
#print HeunSpectralTrees.Spatial.distanceSq
#print axioms HeunSpectralTrees.Spatial.distanceSq

#check HeunSpectralTrees.Spatial.mean_minus_poly
#print HeunSpectralTrees.Spatial.mean_minus_poly
#print axioms HeunSpectralTrees.Spatial.mean_minus_poly

#check HeunSpectralTrees.Spatial.weighted_difference
#print HeunSpectralTrees.Spatial.weighted_difference
#print axioms HeunSpectralTrees.Spatial.weighted_difference

#check HeunSpectralTrees.Spatial.distance_bound
#print HeunSpectralTrees.Spatial.distance_bound
#print axioms HeunSpectralTrees.Spatial.distance_bound

#check HeunSpectralTrees.LowContact.Sector.inner_angle
#print HeunSpectralTrees.LowContact.Sector.inner_angle
#print axioms HeunSpectralTrees.LowContact.Sector.inner_angle

#check HeunSpectralTrees.LowContact.Sector.chord_lower
#print HeunSpectralTrees.LowContact.Sector.chord_lower
#print axioms HeunSpectralTrees.LowContact.Sector.chord_lower

#check HeunSpectralTrees.LowContact.Sector.chord_upper
#print HeunSpectralTrees.LowContact.Sector.chord_upper
#print axioms HeunSpectralTrees.LowContact.Sector.chord_upper

#check HeunSpectralTrees.LowContact.Sector.chord_mean
#print HeunSpectralTrees.LowContact.Sector.chord_mean
#print axioms HeunSpectralTrees.LowContact.Sector.chord_mean

#check HeunSpectralTrees.LowContact.Sector.onY
#print HeunSpectralTrees.LowContact.Sector.onY
#print axioms HeunSpectralTrees.LowContact.Sector.onY

#check HeunSpectralTrees.LowContact.Sector.Y_bound
#print HeunSpectralTrees.LowContact.Sector.Y_bound
#print axioms HeunSpectralTrees.LowContact.Sector.Y_bound

#check HeunSpectralTrees.LowContact.Sector.Z_bound
#print HeunSpectralTrees.LowContact.Sector.Z_bound
#print axioms HeunSpectralTrees.LowContact.Sector.Z_bound

#check HeunSpectralTrees.LowContact.Sector.no_X_before_B
#print HeunSpectralTrees.LowContact.Sector.no_X_before_B
#print axioms HeunSpectralTrees.LowContact.Sector.no_X_before_B

#check HeunSpectralTrees.LowContact.Motion.integral_split
#print HeunSpectralTrees.LowContact.Motion.integral_split
#print axioms HeunSpectralTrees.LowContact.Motion.integral_split

#check HeunSpectralTrees.LowContact.Motion.increment_split
#print HeunSpectralTrees.LowContact.Motion.increment_split
#print axioms HeunSpectralTrees.LowContact.Motion.increment_split

#check HeunSpectralTrees.LowContact.pair
#print HeunSpectralTrees.LowContact.pair
#print axioms HeunSpectralTrees.LowContact.pair

#check HeunSpectralTrees.LowContact.pair_increase
#print HeunSpectralTrees.LowContact.pair_increase
#print axioms HeunSpectralTrees.LowContact.pair_increase

#check HeunSpectralTrees.LowContact.pair_diff
#print HeunSpectralTrees.LowContact.pair_diff
#print axioms HeunSpectralTrees.LowContact.pair_diff

#check HeunSpectralTrees.LowContact.no_order_three
#print HeunSpectralTrees.LowContact.no_order_three
#print axioms HeunSpectralTrees.LowContact.no_order_three

#check HeunSpectralTrees.LowContact.entryValue
#print HeunSpectralTrees.LowContact.entryValue
#print axioms HeunSpectralTrees.LowContact.entryValue

#check HeunSpectralTrees.LowContact.entry
#print HeunSpectralTrees.LowContact.entry
#print axioms HeunSpectralTrees.LowContact.entry

#check HeunSpectralTrees.LowContact.opening
#print HeunSpectralTrees.LowContact.opening
#print axioms HeunSpectralTrees.LowContact.opening

#check HeunSpectralTrees.LowContact.second
#print HeunSpectralTrees.LowContact.second
#print axioms HeunSpectralTrees.LowContact.second

#check HeunSpectralTrees.LowContact.prefixW
#print HeunSpectralTrees.LowContact.prefixW
#print axioms HeunSpectralTrees.LowContact.prefixW

#check HeunSpectralTrees.LowContact.tailW
#print HeunSpectralTrees.LowContact.tailW
#print axioms HeunSpectralTrees.LowContact.tailW

#check HeunSpectralTrees.LowContact.OnRay
#print HeunSpectralTrees.LowContact.OnRay
#print axioms HeunSpectralTrees.LowContact.OnRay

#check HeunSpectralTrees.LowContact.OnRay.mul
#print HeunSpectralTrees.LowContact.OnRay.mul
#print axioms HeunSpectralTrees.LowContact.OnRay.mul

#check HeunSpectralTrees.LowContact.onRay_kernel
#print HeunSpectralTrees.LowContact.onRay_kernel
#print axioms HeunSpectralTrees.LowContact.onRay_kernel

#check HeunSpectralTrees.LowContact.open_range
#print HeunSpectralTrees.LowContact.open_range
#print axioms HeunSpectralTrees.LowContact.open_range

#check HeunSpectralTrees.LowContact.second_range
#print HeunSpectralTrees.LowContact.second_range
#print axioms HeunSpectralTrees.LowContact.second_range

#check HeunSpectralTrees.LowContact.opening_integrable
#print HeunSpectralTrees.LowContact.opening_integrable
#print axioms HeunSpectralTrees.LowContact.opening_integrable

#check HeunSpectralTrees.LowContact.second_integrable
#print HeunSpectralTrees.LowContact.second_integrable
#print axioms HeunSpectralTrees.LowContact.second_integrable

#check HeunSpectralTrees.LowContact.phase_pos_real
#print HeunSpectralTrees.LowContact.phase_pos_real
#print axioms HeunSpectralTrees.LowContact.phase_pos_real

#check HeunSpectralTrees.LowContact.opening_phase
#print HeunSpectralTrees.LowContact.opening_phase
#print axioms HeunSpectralTrees.LowContact.opening_phase

#check HeunSpectralTrees.LowContact.second_phase
#print HeunSpectralTrees.LowContact.second_phase
#print axioms HeunSpectralTrees.LowContact.second_phase

#check HeunSpectralTrees.LowContact.errors
#print HeunSpectralTrees.LowContact.errors
#print axioms HeunSpectralTrees.LowContact.errors

#check HeunSpectralTrees.LowContact.radial_phase_full
#print HeunSpectralTrees.LowContact.radial_phase_full
#print axioms HeunSpectralTrees.LowContact.radial_phase_full

#check HeunSpectralTrees.LowContact.radial_lift
#print HeunSpectralTrees.LowContact.radial_lift
#print axioms HeunSpectralTrees.LowContact.radial_lift

#check HeunSpectralTrees.LowContact.Motion.Patch
#print HeunSpectralTrees.LowContact.Motion.Patch
#print axioms HeunSpectralTrees.LowContact.Motion.Patch

#check HeunSpectralTrees.LowContact.Motion.Patch.coord
#print HeunSpectralTrees.LowContact.Motion.Patch.coord
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.coord

#check HeunSpectralTrees.LowContact.Motion.Patch.continuous_coord
#print HeunSpectralTrees.LowContact.Motion.Patch.continuous_coord
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.continuous_coord

#check HeunSpectralTrees.LowContact.Motion.Patch.coeff
#print HeunSpectralTrees.LowContact.Motion.Patch.coeff
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.coeff

#check HeunSpectralTrees.LowContact.Motion.Patch.has_primitive
#print HeunSpectralTrees.LowContact.Motion.Patch.has_primitive
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.has_primitive

#check HeunSpectralTrees.LowContact.Motion.Patch.pullback
#print HeunSpectralTrees.LowContact.Motion.Patch.pullback
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.pullback

#check HeunSpectralTrees.Geometry.HasEndChart.ascent
#print HeunSpectralTrees.Geometry.HasEndChart.ascent
#print axioms HeunSpectralTrees.Geometry.HasEndChart.ascent

#check HeunSpectralTrees.Geometry.IsHigh.ascent
#print HeunSpectralTrees.Geometry.IsHigh.ascent
#print axioms HeunSpectralTrees.Geometry.IsHigh.ascent

#check HeunSpectralTrees.Geometry.IsHigh.lift
#print HeunSpectralTrees.Geometry.IsHigh.lift
#print axioms HeunSpectralTrees.Geometry.IsHigh.lift

#check HeunSpectralTrees.Geometry.path_of_deriv
#print HeunSpectralTrees.Geometry.path_of_deriv
#print axioms HeunSpectralTrees.Geometry.path_of_deriv

#check HeunSpectralTrees.Geometry.flat_inverse
#print HeunSpectralTrees.Geometry.flat_inverse
#print axioms HeunSpectralTrees.Geometry.flat_inverse

#check HeunSpectralTrees.Geometry.flat_inverse_chord
#print HeunSpectralTrees.Geometry.flat_inverse_chord
#print axioms HeunSpectralTrees.Geometry.flat_inverse_chord

#check HeunSpectralTrees.Geometry.flat_upper
#print HeunSpectralTrees.Geometry.flat_upper
#print axioms HeunSpectralTrees.Geometry.flat_upper

#check HeunSpectralTrees.Geometry.flat_distance
#print HeunSpectralTrees.Geometry.flat_distance
#print axioms HeunSpectralTrees.Geometry.flat_distance

#check HeunSpectralTrees.Geometry.density_compare
#print HeunSpectralTrees.Geometry.density_compare
#print axioms HeunSpectralTrees.Geometry.density_compare

#check HeunSpectralTrees.Geometry.compare_cost
#print HeunSpectralTrees.Geometry.compare_cost
#print axioms HeunSpectralTrees.Geometry.compare_cost

#check HeunSpectralTrees.Geometry.local_metric_compare
#print HeunSpectralTrees.Geometry.local_metric_compare
#print axioms HeunSpectralTrees.Geometry.local_metric_compare

#check HeunSpectralTrees.Geometry.metric_compare_near
#print HeunSpectralTrees.Geometry.metric_compare_near
#print axioms HeunSpectralTrees.Geometry.metric_compare_near

#check HeunSpectralTrees.Geometry.bypass_cost
#print HeunSpectralTrees.Geometry.bypass_cost
#print axioms HeunSpectralTrees.Geometry.bypass_cost

#check HeunSpectralTrees.Geometry.shortcut
#print HeunSpectralTrees.Geometry.shortcut
#print axioms HeunSpectralTrees.Geometry.shortcut

#check HeunSpectralTrees.Geometry.switch_cost
#print HeunSpectralTrees.Geometry.switch_cost
#print axioms HeunSpectralTrees.Geometry.switch_cost

#check HeunSpectralTrees.Geometry.switch_metric_compare
#print HeunSpectralTrees.Geometry.switch_metric_compare
#print axioms HeunSpectralTrees.Geometry.switch_metric_compare

#check HeunSpectralTrees.Geometry.switch_metric_near
#print HeunSpectralTrees.Geometry.switch_metric_near
#print axioms HeunSpectralTrees.Geometry.switch_metric_near

#check HeunSpectralTrees.Periods.barDiff_vanish
#print HeunSpectralTrees.Periods.barDiff_vanish
#print axioms HeunSpectralTrees.Periods.barDiff_vanish

#check HeunSpectralTrees.Periods.analytic_barTest
#print HeunSpectralTrees.Periods.analytic_barTest
#print axioms HeunSpectralTrees.Periods.analytic_barTest

#check HeunSpectralTrees.Periods.real_direction
#print HeunSpectralTrees.Periods.real_direction
#print axioms HeunSpectralTrees.Periods.real_direction

#check HeunSpectralTrees.Periods.barTest_comp
#print HeunSpectralTrees.Periods.barTest_comp
#print axioms HeunSpectralTrees.Periods.barTest_comp

#check HeunSpectralTrees.Periods.rootFactor
#print HeunSpectralTrees.Periods.rootFactor
#print axioms HeunSpectralTrees.Periods.rootFactor

#check HeunSpectralTrees.Periods.rootRegion
#print HeunSpectralTrees.Periods.rootRegion
#print axioms HeunSpectralTrees.Periods.rootRegion

#check HeunSpectralTrees.Periods.rootFactor_pow
#print HeunSpectralTrees.Periods.rootFactor_pow
#print axioms HeunSpectralTrees.Periods.rootFactor_pow

#check HeunSpectralTrees.Periods.rootFactor_analytic
#print HeunSpectralTrees.Periods.rootFactor_analytic
#print axioms HeunSpectralTrees.Periods.rootFactor_analytic

#check HeunSpectralTrees.Periods.rootRegion.nonzero
#print HeunSpectralTrees.Periods.rootRegion.nonzero
#print axioms HeunSpectralTrees.Periods.rootRegion.nonzero

#check HeunSpectralTrees.Periods.rootRegion_near_zero
#print HeunSpectralTrees.Periods.rootRegion_near_zero
#print axioms HeunSpectralTrees.Periods.rootRegion_near_zero

#check HeunSpectralTrees.Periods.eventually_rootRegion
#print HeunSpectralTrees.Periods.eventually_rootRegion
#print axioms HeunSpectralTrees.Periods.eventually_rootRegion

#check HeunSpectralTrees.Periods.eventually_band_region
#print HeunSpectralTrees.Periods.eventually_band_region
#print axioms HeunSpectralTrees.Periods.eventually_band_region

#check HeunSpectralTrees.Periods.radialDensity
#print HeunSpectralTrees.Periods.radialDensity
#print axioms HeunSpectralTrees.Periods.radialDensity

#check HeunSpectralTrees.Periods.radialDensity_exact
#print HeunSpectralTrees.Periods.radialDensity_exact
#print axioms HeunSpectralTrees.Periods.radialDensity_exact

#check HeunSpectralTrees.Operator.spectral_hit_sequence
#print HeunSpectralTrees.Operator.spectral_hit_sequence
#print axioms HeunSpectralTrees.Operator.spectral_hit_sequence

#check HeunSpectralTrees.Operator.CoefficientsTendsto.admissible_limit
#print HeunSpectralTrees.Operator.CoefficientsTendsto.admissible_limit
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.admissible_limit

#check HeunSpectralTrees.Operator.CoefficientsTendsto.spectral_concentration
#print HeunSpectralTrees.Operator.CoefficientsTendsto.spectral_concentration
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.spectral_concentration

#check HeunSpectralTrees.Operator.CoefficientsTendsto.admissible_subsequence
#print HeunSpectralTrees.Operator.CoefficientsTendsto.admissible_subsequence
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.admissible_subsequence

#check HeunSpectralTrees.Operator.branch_mul
#print HeunSpectralTrees.Operator.branch_mul
#print axioms HeunSpectralTrees.Operator.branch_mul

#check HeunSpectralTrees.Operator.rootFactor_series
#print HeunSpectralTrees.Operator.rootFactor_series
#print axioms HeunSpectralTrees.Operator.rootFactor_series

#check HeunSpectralTrees.Operator.product_series
#print HeunSpectralTrees.Operator.product_series
#print axioms HeunSpectralTrees.Operator.product_series

#check HeunSpectralTrees.Operator.branchValue
#print HeunSpectralTrees.Operator.branchValue
#print axioms HeunSpectralTrees.Operator.branchValue

#check HeunSpectralTrees.Operator.branch_series
#print HeunSpectralTrees.Operator.branch_series
#print axioms HeunSpectralTrees.Operator.branch_series

#check HeunSpectralTrees.locally_integrable_potential
#print HeunSpectralTrees.locally_integrable_potential
#print axioms HeunSpectralTrees.locally_integrable_potential

#check HeunSpectralTrees.locally_integrable_transform
#print HeunSpectralTrees.locally_integrable_transform
#print axioms HeunSpectralTrees.locally_integrable_transform

#check HeunSpectralTrees.partialTest
#print HeunSpectralTrees.partialTest
#print axioms HeunSpectralTrees.partialTest

#check HeunSpectralTrees.testLaplacian
#print HeunSpectralTrees.testLaplacian
#print axioms HeunSpectralTrees.testLaplacian

#check HeunSpectralTrees.partialTest_continuous
#print HeunSpectralTrees.partialTest_continuous
#print axioms HeunSpectralTrees.partialTest_continuous

#check HeunSpectralTrees.partialTest_smooth
#print HeunSpectralTrees.partialTest_smooth
#print axioms HeunSpectralTrees.partialTest_smooth

#check HeunSpectralTrees.partialTest_pair
#print HeunSpectralTrees.partialTest_pair
#print axioms HeunSpectralTrees.partialTest_pair

#check HeunSpectralTrees.constant_partialTest
#print HeunSpectralTrees.constant_partialTest
#print axioms HeunSpectralTrees.constant_partialTest

#check HeunSpectralTrees.potential_shift_gradient
#print HeunSpectralTrees.potential_shift_gradient
#print axioms HeunSpectralTrees.potential_shift_gradient

#check HeunSpectralTrees.laplacian_of_gradient
#print HeunSpectralTrees.laplacian_of_gradient
#print axioms HeunSpectralTrees.laplacian_of_gradient

#check HeunSpectralTrees.potential_laplacian
#print HeunSpectralTrees.potential_laplacian
#print axioms HeunSpectralTrees.potential_laplacian

#check HeunSpectralTrees.Energy.poleMoment
#print HeunSpectralTrees.Energy.poleMoment
#print axioms HeunSpectralTrees.Energy.poleMoment

#check HeunSpectralTrees.Energy.poleMoment_conv
#print HeunSpectralTrees.Energy.poleMoment_conv
#print axioms HeunSpectralTrees.Energy.poleMoment_conv

#check HeunSpectralTrees.Energy.poleMoment_diff
#print HeunSpectralTrees.Energy.poleMoment_diff
#print axioms HeunSpectralTrees.Energy.poleMoment_diff

#check HeunSpectralTrees.Energy.poleMoment_derivative
#print HeunSpectralTrees.Energy.poleMoment_derivative
#print axioms HeunSpectralTrees.Energy.poleMoment_derivative

#check HeunSpectralTrees.Energy.poleMoment_identity
#print HeunSpectralTrees.Energy.poleMoment_identity
#print axioms HeunSpectralTrees.Energy.poleMoment_identity

#check HeunSpectralTrees.Planar.barTest_smooth
#print HeunSpectralTrees.Planar.barTest_smooth
#print axioms HeunSpectralTrees.Planar.barTest_smooth

#check HeunSpectralTrees.Planar.barTest_derivative
#print HeunSpectralTrees.Planar.barTest_derivative
#print axioms HeunSpectralTrees.Planar.barTest_derivative

#check HeunSpectralTrees.Planar.derivative_test
#print HeunSpectralTrees.Planar.derivative_test
#print axioms HeunSpectralTrees.Planar.derivative_test

#check HeunSpectralTrees.Planar.tsupport_barTest
#print HeunSpectralTrees.Planar.tsupport_barTest
#print axioms HeunSpectralTrees.Planar.tsupport_barTest

#check HeunSpectralTrees.Planar.test_annihilated
#print HeunSpectralTrees.Planar.test_annihilated
#print axioms HeunSpectralTrees.Planar.test_annihilated

#check HeunSpectralTrees.Planar.primitive_obstruction
#print HeunSpectralTrees.Planar.primitive_obstruction
#print axioms HeunSpectralTrees.Planar.primitive_obstruction

#check HeunSpectralTrees.Selection.pulledField_measurable
#print HeunSpectralTrees.Selection.pulledField_measurable
#print axioms HeunSpectralTrees.Selection.pulledField_measurable

#check HeunSpectralTrees.Selection.pulledField_pow
#print HeunSpectralTrees.Selection.pulledField_pow
#print axioms HeunSpectralTrees.Selection.pulledField_pow

#check HeunSpectralTrees.Selection.auxiliary_envelope_compact
#print HeunSpectralTrees.Selection.auxiliary_envelope_compact
#print axioms HeunSpectralTrees.Selection.auxiliary_envelope_compact

#check HeunSpectralTrees.Selection.punctured_bridge
#print HeunSpectralTrees.Selection.punctured_bridge
#print axioms HeunSpectralTrees.Selection.punctured_bridge

#check HeunSpectralTrees.Selection.punctured_limit
#print HeunSpectralTrees.Selection.punctured_limit
#print axioms HeunSpectralTrees.Selection.punctured_limit

#check HeunSpectralTrees.Selection.joint_exclusion
#print HeunSpectralTrees.Selection.joint_exclusion
#print axioms HeunSpectralTrees.Selection.joint_exclusion

#check HeunSpectralTrees.Selection.compact_cutoff
#print HeunSpectralTrees.Selection.compact_cutoff
#print axioms HeunSpectralTrees.Selection.compact_cutoff

#check HeunSpectralTrees.Selection.compact_extension
#print HeunSpectralTrees.Selection.compact_extension
#print axioms HeunSpectralTrees.Selection.compact_extension

#check HeunSpectralTrees.Selection.arcLine
#print HeunSpectralTrees.Selection.arcLine
#print axioms HeunSpectralTrees.Selection.arcLine

#check HeunSpectralTrees.Selection.segmentStep
#print HeunSpectralTrees.Selection.segmentStep
#print axioms HeunSpectralTrees.Selection.segmentStep

#check HeunSpectralTrees.Selection.segmentPole
#print HeunSpectralTrees.Selection.segmentPole
#print axioms HeunSpectralTrees.Selection.segmentPole

#check HeunSpectralTrees.Selection.arcLine_compact
#print HeunSpectralTrees.Selection.arcLine_compact
#print axioms HeunSpectralTrees.Selection.arcLine_compact

#check HeunSpectralTrees.Selection.arcLine_continuous
#print HeunSpectralTrees.Selection.arcLine_continuous
#print axioms HeunSpectralTrees.Selection.arcLine_continuous

#check HeunSpectralTrees.Selection.arcLine_zero
#print HeunSpectralTrees.Selection.arcLine_zero
#print axioms HeunSpectralTrees.Selection.arcLine_zero

#check HeunSpectralTrees.Selection.arcLine_one
#print HeunSpectralTrees.Selection.arcLine_one
#print axioms HeunSpectralTrees.Selection.arcLine_one

#check HeunSpectralTrees.Selection.arcLine_mem
#print HeunSpectralTrees.Selection.arcLine_mem
#print axioms HeunSpectralTrees.Selection.arcLine_mem

#check HeunSpectralTrees.Selection.arcLine_fundamental
#print HeunSpectralTrees.Selection.arcLine_fundamental
#print axioms HeunSpectralTrees.Selection.arcLine_fundamental

#check HeunSpectralTrees.Selection.jointDet
#print HeunSpectralTrees.Selection.jointDet
#print axioms HeunSpectralTrees.Selection.jointDet

#check HeunSpectralTrees.Selection.normalizedDet
#print HeunSpectralTrees.Selection.normalizedDet
#print axioms HeunSpectralTrees.Selection.normalizedDet

#check HeunSpectralTrees.Selection.line_polynomial
#print HeunSpectralTrees.Selection.line_polynomial
#print axioms HeunSpectralTrees.Selection.line_polynomial

#check HeunSpectralTrees.Selection.line_estimate
#print HeunSpectralTrees.Selection.line_estimate
#print axioms HeunSpectralTrees.Selection.line_estimate

#check HeunSpectralTrees.Selection.continue_normalizedDet
#print HeunSpectralTrees.Selection.continue_normalizedDet
#print axioms HeunSpectralTrees.Selection.continue_normalizedDet

#check HeunSpectralTrees.Finite.Low.block_09
#print HeunSpectralTrees.Finite.Low.block_09
#print axioms HeunSpectralTrees.Finite.Low.block_09

#check HeunSpectralTrees.Finite.High.Plan.axis
#print HeunSpectralTrees.Finite.High.Plan.axis
#print axioms HeunSpectralTrees.Finite.High.Plan.axis

#check HeunSpectralTrees.Finite.High.Plan.read
#print HeunSpectralTrees.Finite.High.Plan.read
#print axioms HeunSpectralTrees.Finite.High.Plan.read

#check HeunSpectralTrees.Finite.High.Plan.read_sound
#print HeunSpectralTrees.Finite.High.Plan.read_sound
#print axioms HeunSpectralTrees.Finite.High.Plan.read_sound

#check HeunSpectralTrees.Finite.High.Verified
#print HeunSpectralTrees.Finite.High.Verified
#print axioms HeunSpectralTrees.Finite.High.Verified

#check HeunSpectralTrees.Finite.High.Verified.packed
#print HeunSpectralTrees.Finite.High.Verified.packed
#print axioms HeunSpectralTrees.Finite.High.Verified.packed

#check HeunSpectralTrees.Finite.High.Verified.join
#print HeunSpectralTrees.Finite.High.Verified.join
#print axioms HeunSpectralTrees.Finite.High.Verified.join

#check HeunSpectralTrees.Finite.High.Verified.initial
#print HeunSpectralTrees.Finite.High.Verified.initial
#print axioms HeunSpectralTrees.Finite.High.Verified.initial

#check HeunSpectralTrees.Finite.Low.flux_line
#print HeunSpectralTrees.Finite.Low.flux_line
#print axioms HeunSpectralTrees.Finite.Low.flux_line

#check HeunSpectralTrees.Finite.Low.SectorData.flux_small
#print HeunSpectralTrees.Finite.Low.SectorData.flux_small
#print axioms HeunSpectralTrees.Finite.Low.SectorData.flux_small

#check HeunSpectralTrees.Finite.Low.EndsAtZero.moving
#print HeunSpectralTrees.Finite.Low.EndsAtZero.moving
#print axioms HeunSpectralTrees.Finite.Low.EndsAtZero.moving

#check HeunSpectralTrees.Finite.Low.SectorData.flux_limit
#print HeunSpectralTrees.Finite.Low.SectorData.flux_limit
#print axioms HeunSpectralTrees.Finite.Low.SectorData.flux_limit

#check HeunSpectralTrees.Finite.Low.sectorStrip
#print HeunSpectralTrees.Finite.Low.sectorStrip
#print axioms HeunSpectralTrees.Finite.Low.sectorStrip

#check HeunSpectralTrees.Finite.Low.sectorWindow
#print HeunSpectralTrees.Finite.Low.sectorWindow
#print axioms HeunSpectralTrees.Finite.Low.sectorWindow

#check HeunSpectralTrees.Finite.Low.sectorSquare
#print HeunSpectralTrees.Finite.Low.sectorSquare
#print axioms HeunSpectralTrees.Finite.Low.sectorSquare

#check HeunSpectralTrees.Finite.Low.sectorArea
#print HeunSpectralTrees.Finite.Low.sectorArea
#print axioms HeunSpectralTrees.Finite.Low.sectorArea

#check HeunSpectralTrees.Finite.Low.window_cover
#print HeunSpectralTrees.Finite.Low.window_cover
#print axioms HeunSpectralTrees.Finite.Low.window_cover

#check HeunSpectralTrees.Finite.Low.window_subset
#print HeunSpectralTrees.Finite.Low.window_subset
#print axioms HeunSpectralTrees.Finite.Low.window_subset

#check HeunSpectralTrees.Finite.Low.SectorData.window_integrable
#print HeunSpectralTrees.Finite.Low.SectorData.window_integrable
#print axioms HeunSpectralTrees.Finite.Low.SectorData.window_integrable

#check HeunSpectralTrees.Finite.Low.SectorData.window_value
#print HeunSpectralTrees.Finite.Low.SectorData.window_value
#print axioms HeunSpectralTrees.Finite.Low.SectorData.window_value

#check HeunSpectralTrees.Finite.Low.SectorData.area_pos
#print HeunSpectralTrees.Finite.Low.SectorData.area_pos
#print axioms HeunSpectralTrees.Finite.Low.SectorData.area_pos

#check HeunSpectralTrees.Phase.Grid.block0
#print HeunSpectralTrees.Phase.Grid.block0
#print axioms HeunSpectralTrees.Phase.Grid.block0

#check HeunSpectralTrees.Phase.Grid.block25
#print HeunSpectralTrees.Phase.Grid.block25
#print axioms HeunSpectralTrees.Phase.Grid.block25

#check HeunSpectralTrees.Phase.Grid.block50
#print HeunSpectralTrees.Phase.Grid.block50
#print axioms HeunSpectralTrees.Phase.Grid.block50

#check HeunSpectralTrees.Phase.Grid.block75
#print HeunSpectralTrees.Phase.Grid.block75
#print axioms HeunSpectralTrees.Phase.Grid.block75

#check HeunSpectralTrees.Phase.Grid.block100
#print HeunSpectralTrees.Phase.Grid.block100
#print axioms HeunSpectralTrees.Phase.Grid.block100

#check HeunSpectralTrees.Phase.Grid.block125
#print HeunSpectralTrees.Phase.Grid.block125
#print axioms HeunSpectralTrees.Phase.Grid.block125

#check HeunSpectralTrees.Phase.Grid.range0
#print HeunSpectralTrees.Phase.Grid.range0
#print axioms HeunSpectralTrees.Phase.Grid.range0

#check HeunSpectralTrees.Phase.Grid.block150
#print HeunSpectralTrees.Phase.Grid.block150
#print axioms HeunSpectralTrees.Phase.Grid.block150

#check HeunSpectralTrees.Phase.Grid.block175
#print HeunSpectralTrees.Phase.Grid.block175
#print axioms HeunSpectralTrees.Phase.Grid.block175

#check HeunSpectralTrees.Phase.Grid.block200
#print HeunSpectralTrees.Phase.Grid.block200
#print axioms HeunSpectralTrees.Phase.Grid.block200

#check HeunSpectralTrees.Phase.Grid.block225
#print HeunSpectralTrees.Phase.Grid.block225
#print axioms HeunSpectralTrees.Phase.Grid.block225

#check HeunSpectralTrees.Phase.Grid.block250
#print HeunSpectralTrees.Phase.Grid.block250
#print axioms HeunSpectralTrees.Phase.Grid.block250

#check HeunSpectralTrees.Phase.Grid.block275
#print HeunSpectralTrees.Phase.Grid.block275
#print axioms HeunSpectralTrees.Phase.Grid.block275

#check HeunSpectralTrees.Phase.Grid.range1
#print HeunSpectralTrees.Phase.Grid.range1
#print axioms HeunSpectralTrees.Phase.Grid.range1

#check HeunSpectralTrees.Phase.Grid.block300
#print HeunSpectralTrees.Phase.Grid.block300
#print axioms HeunSpectralTrees.Phase.Grid.block300

#check HeunSpectralTrees.Phase.Grid.block325
#print HeunSpectralTrees.Phase.Grid.block325
#print axioms HeunSpectralTrees.Phase.Grid.block325

#check HeunSpectralTrees.Phase.Grid.block350
#print HeunSpectralTrees.Phase.Grid.block350
#print axioms HeunSpectralTrees.Phase.Grid.block350

#check HeunSpectralTrees.Phase.Grid.block375
#print HeunSpectralTrees.Phase.Grid.block375
#print axioms HeunSpectralTrees.Phase.Grid.block375

#check HeunSpectralTrees.Phase.Grid.block400
#print HeunSpectralTrees.Phase.Grid.block400
#print axioms HeunSpectralTrees.Phase.Grid.block400

#check HeunSpectralTrees.Phase.Grid.block425
#print HeunSpectralTrees.Phase.Grid.block425
#print axioms HeunSpectralTrees.Phase.Grid.block425

#check HeunSpectralTrees.Phase.Grid.range2
#print HeunSpectralTrees.Phase.Grid.range2
#print axioms HeunSpectralTrees.Phase.Grid.range2

#check HeunSpectralTrees.Phase.Grid.block450
#print HeunSpectralTrees.Phase.Grid.block450
#print axioms HeunSpectralTrees.Phase.Grid.block450

#check HeunSpectralTrees.Phase.Grid.block475
#print HeunSpectralTrees.Phase.Grid.block475
#print axioms HeunSpectralTrees.Phase.Grid.block475

#check HeunSpectralTrees.Phase.Grid.block500
#print HeunSpectralTrees.Phase.Grid.block500
#print axioms HeunSpectralTrees.Phase.Grid.block500

#check HeunSpectralTrees.Phase.Grid.block525
#print HeunSpectralTrees.Phase.Grid.block525
#print axioms HeunSpectralTrees.Phase.Grid.block525

#check HeunSpectralTrees.Phase.Grid.block550
#print HeunSpectralTrees.Phase.Grid.block550
#print axioms HeunSpectralTrees.Phase.Grid.block550

#check HeunSpectralTrees.Phase.Grid.block575
#print HeunSpectralTrees.Phase.Grid.block575
#print axioms HeunSpectralTrees.Phase.Grid.block575

#check HeunSpectralTrees.Phase.Grid.range3
#print HeunSpectralTrees.Phase.Grid.range3
#print axioms HeunSpectralTrees.Phase.Grid.range3

#check HeunSpectralTrees.LowRadial.StarPath.Lengths.extension
#print HeunSpectralTrees.LowRadial.StarPath.Lengths.extension
#print axioms HeunSpectralTrees.LowRadial.StarPath.Lengths.extension

#check HeunSpectralTrees.LowRadial.StarPath.Lengths.finite
#print HeunSpectralTrees.LowRadial.StarPath.Lengths.finite
#print axioms HeunSpectralTrees.LowRadial.StarPath.Lengths.finite

#check HeunSpectralTrees.LowRadial.StarPath.lengths
#print HeunSpectralTrees.LowRadial.StarPath.lengths
#print axioms HeunSpectralTrees.LowRadial.StarPath.lengths

#check HeunSpectralTrees.LowRadial.StarPath.contacts
#print HeunSpectralTrees.LowRadial.StarPath.contacts
#print axioms HeunSpectralTrees.LowRadial.StarPath.contacts

#check HeunSpectralTrees.LowRadial.projective
#print HeunSpectralTrees.LowRadial.projective
#print axioms HeunSpectralTrees.LowRadial.projective

#check HeunSpectralTrees.LowRadial.projective_slope
#print HeunSpectralTrees.LowRadial.projective_slope
#print axioms HeunSpectralTrees.LowRadial.projective_slope

#check HeunSpectralTrees.LowRadial.StarPath.kernel
#print HeunSpectralTrees.LowRadial.StarPath.kernel
#print axioms HeunSpectralTrees.LowRadial.StarPath.kernel

#check HeunSpectralTrees.LowContact.Motion.Patch.covers
#print HeunSpectralTrees.LowContact.Motion.Patch.covers
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.covers

#check HeunSpectralTrees.LowContact.Motion.Patch.eval
#print HeunSpectralTrees.LowContact.Motion.Patch.eval
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.eval

#check HeunSpectralTrees.LowContact.Motion.Patch.increment
#print HeunSpectralTrees.LowContact.Motion.Patch.increment
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.increment

#check HeunSpectralTrees.LowContact.Motion.Patch.matches
#print HeunSpectralTrees.LowContact.Motion.Patch.matches
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.matches

#check HeunSpectralTrees.LowContact.Motion.Patch.same
#print HeunSpectralTrees.LowContact.Motion.Patch.same
#print axioms HeunSpectralTrees.LowContact.Motion.Patch.same

#check HeunSpectralTrees.LowContact.Motion.compare_arcs
#print HeunSpectralTrees.LowContact.Motion.compare_arcs
#print axioms HeunSpectralTrees.LowContact.Motion.compare_arcs

#check HeunSpectralTrees.LowContact.Separate
#print HeunSpectralTrees.LowContact.Separate
#print axioms HeunSpectralTrees.LowContact.Separate

#check HeunSpectralTrees.LowContact.Phase.separate
#print HeunSpectralTrees.LowContact.Phase.separate
#print axioms HeunSpectralTrees.LowContact.Phase.separate

#check HeunSpectralTrees.LowContact.Separate.factor
#print HeunSpectralTrees.LowContact.Separate.factor
#print axioms HeunSpectralTrees.LowContact.Separate.factor

#check HeunSpectralTrees.LowContact.fourValue
#print HeunSpectralTrees.LowContact.fourValue
#print axioms HeunSpectralTrees.LowContact.fourValue

#check HeunSpectralTrees.LowContact.fourDensity
#print HeunSpectralTrees.LowContact.fourDensity
#print axioms HeunSpectralTrees.LowContact.fourDensity

#check HeunSpectralTrees.LowContact.four_phase
#print HeunSpectralTrees.LowContact.four_phase
#print axioms HeunSpectralTrees.LowContact.four_phase

#check HeunSpectralTrees.LowContact.fourMean
#print HeunSpectralTrees.LowContact.fourMean
#print axioms HeunSpectralTrees.LowContact.fourMean

#check HeunSpectralTrees.LowContact.separate_ne
#print HeunSpectralTrees.LowContact.separate_ne
#print axioms HeunSpectralTrees.LowContact.separate_ne

#check HeunSpectralTrees.LowContact.four_mean
#print HeunSpectralTrees.LowContact.four_mean
#print axioms HeunSpectralTrees.LowContact.four_mean

#check HeunSpectralTrees.LowContact.beta_eq
#print HeunSpectralTrees.LowContact.beta_eq
#print axioms HeunSpectralTrees.LowContact.beta_eq

#check HeunSpectralTrees.LowContact.opening_eq
#print HeunSpectralTrees.LowContact.opening_eq
#print axioms HeunSpectralTrees.LowContact.opening_eq

#check HeunSpectralTrees.LowContact.second_eq
#print HeunSpectralTrees.LowContact.second_eq
#print axioms HeunSpectralTrees.LowContact.second_eq

#check HeunSpectralTrees.LowContact.change_sheet
#print HeunSpectralTrees.LowContact.change_sheet
#print axioms HeunSpectralTrees.LowContact.change_sheet

#check HeunSpectralTrees.LowContact.turn_quarter
#print HeunSpectralTrees.LowContact.turn_quarter
#print axioms HeunSpectralTrees.LowContact.turn_quarter

#check HeunSpectralTrees.LowContact.bypass_four
#print HeunSpectralTrees.LowContact.bypass_four
#print axioms HeunSpectralTrees.LowContact.bypass_four

#check HeunSpectralTrees.LowContact.Aligned
#print HeunSpectralTrees.LowContact.Aligned
#print axioms HeunSpectralTrees.LowContact.Aligned

#check HeunSpectralTrees.LowContact.triple_interval
#print HeunSpectralTrees.LowContact.triple_interval
#print axioms HeunSpectralTrees.LowContact.triple_interval

#check HeunSpectralTrees.LowContact.positive_projection
#print HeunSpectralTrees.LowContact.positive_projection
#print axioms HeunSpectralTrees.LowContact.positive_projection

#check HeunSpectralTrees.LowContact.no_opposite
#print HeunSpectralTrees.LowContact.no_opposite
#print axioms HeunSpectralTrees.LowContact.no_opposite

#check HeunSpectralTrees.LowContact.no_exchanged_triple
#print HeunSpectralTrees.LowContact.no_exchanged_triple
#print axioms HeunSpectralTrees.LowContact.no_exchanged_triple

#check HeunSpectralTrees.Geometry.affine_cost
#print HeunSpectralTrees.Geometry.affine_cost
#print axioms HeunSpectralTrees.Geometry.affine_cost

#check HeunSpectralTrees.Geometry.affine_source
#print HeunSpectralTrees.Geometry.affine_source
#print axioms HeunSpectralTrees.Geometry.affine_source

#check HeunSpectralTrees.Geometry.stop_before_level
#print HeunSpectralTrees.Geometry.stop_before_level
#print axioms HeunSpectralTrees.Geometry.stop_before_level

#check HeunSpectralTrees.Geometry.affine_composed_continuous
#print HeunSpectralTrees.Geometry.affine_composed_continuous
#print axioms HeunSpectralTrees.Geometry.affine_composed_continuous

#check HeunSpectralTrees.Geometry.affine_prefix
#print HeunSpectralTrees.Geometry.affine_prefix
#print axioms HeunSpectralTrees.Geometry.affine_prefix

#check HeunSpectralTrees.Geometry.affine_target_path
#print HeunSpectralTrees.Geometry.affine_target_path
#print axioms HeunSpectralTrees.Geometry.affine_target_path

#check HeunSpectralTrees.Geometry.affine_target
#print HeunSpectralTrees.Geometry.affine_target
#print axioms HeunSpectralTrees.Geometry.affine_target

#check HeunSpectralTrees.Geometry.norm_sub_triangle
#print HeunSpectralTrees.Geometry.norm_sub_triangle
#print axioms HeunSpectralTrees.Geometry.norm_sub_triangle

#check HeunSpectralTrees.Geometry.uniform_disk
#print HeunSpectralTrees.Geometry.uniform_disk
#print axioms HeunSpectralTrees.Geometry.uniform_disk

#check HeunSpectralTrees.Geometry.uniform_disk_diameter
#print HeunSpectralTrees.Geometry.uniform_disk_diameter
#print axioms HeunSpectralTrees.Geometry.uniform_disk_diameter

#check HeunSpectralTrees.Geometry.disk_profile
#print HeunSpectralTrees.Geometry.disk_profile
#print axioms HeunSpectralTrees.Geometry.disk_profile

#check HeunSpectralTrees.Geometry.root_shortcut
#print HeunSpectralTrees.Geometry.root_shortcut
#print axioms HeunSpectralTrees.Geometry.root_shortcut

#check HeunSpectralTrees.Geometry.IsShortestRay.regular
#print HeunSpectralTrees.Geometry.IsShortestRay.regular
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.regular

#check HeunSpectralTrees.Geometry.IsGeodesicRay
#print HeunSpectralTrees.Geometry.IsGeodesicRay
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay

#check HeunSpectralTrees.Geometry.IsGeodesicRay.injOn
#print HeunSpectralTrees.Geometry.IsGeodesicRay.injOn
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.injOn

#check HeunSpectralTrees.Geometry.plane_radial_lower
#print HeunSpectralTrees.Geometry.plane_radial_lower
#print axioms HeunSpectralTrees.Geometry.plane_radial_lower

#check HeunSpectralTrees.Geometry.plane_shortcut
#print HeunSpectralTrees.Geometry.plane_shortcut
#print axioms HeunSpectralTrees.Geometry.plane_shortcut

#check HeunSpectralTrees.Geometry.plane_root_shortcut
#print HeunSpectralTrees.Geometry.plane_root_shortcut
#print axioms HeunSpectralTrees.Geometry.plane_root_shortcut

#check HeunSpectralTrees.Geometry.IsGeodesicRay.regular
#print HeunSpectralTrees.Geometry.IsGeodesicRay.regular
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.regular

#check HeunSpectralTrees.Geometry.distance_profile
#print HeunSpectralTrees.Geometry.distance_profile
#print axioms HeunSpectralTrees.Geometry.distance_profile

#check HeunSpectralTrees.Geometry.flat_inverse_segment
#print HeunSpectralTrees.Geometry.flat_inverse_segment
#print axioms HeunSpectralTrees.Geometry.flat_inverse_segment

#check HeunSpectralTrees.Geometry.levelCost
#print HeunSpectralTrees.Geometry.levelCost
#print axioms HeunSpectralTrees.Geometry.levelCost

#check HeunSpectralTrees.Geometry.levelCost_nonneg
#print HeunSpectralTrees.Geometry.levelCost_nonneg
#print axioms HeunSpectralTrees.Geometry.levelCost_nonneg

#check HeunSpectralTrees.Geometry.RegularLevel
#print HeunSpectralTrees.Geometry.RegularLevel
#print axioms HeunSpectralTrees.Geometry.RegularLevel

#check HeunSpectralTrees.Geometry.eventually_regularLevel
#print HeunSpectralTrees.Geometry.eventually_regularLevel
#print axioms HeunSpectralTrees.Geometry.eventually_regularLevel

#check HeunSpectralTrees.Geometry.RegularLevel.cost
#print HeunSpectralTrees.Geometry.RegularLevel.cost
#print axioms HeunSpectralTrees.Geometry.RegularLevel.cost

#check HeunSpectralTrees.Geometry.RegularLevel.height
#print HeunSpectralTrees.Geometry.RegularLevel.height
#print axioms HeunSpectralTrees.Geometry.RegularLevel.height

#check HeunSpectralTrees.Geometry.levelCost_tendsto
#print HeunSpectralTrees.Geometry.levelCost_tendsto
#print axioms HeunSpectralTrees.Geometry.levelCost_tendsto

#check HeunSpectralTrees.Geometry.RegularLevel.segment
#print HeunSpectralTrees.Geometry.RegularLevel.segment
#print axioms HeunSpectralTrees.Geometry.RegularLevel.segment

#check HeunSpectralTrees.Periods.single_factor_scaled
#print HeunSpectralTrees.Periods.single_factor_scaled
#print axioms HeunSpectralTrees.Periods.single_factor_scaled

#check HeunSpectralTrees.Periods.hasMomentProduct
#print HeunSpectralTrees.Periods.hasMomentProduct
#print axioms HeunSpectralTrees.Periods.hasMomentProduct

#check HeunSpectralTrees.Periods.dirac_moment_product
#print HeunSpectralTrees.Periods.dirac_moment_product
#print axioms HeunSpectralTrees.Periods.dirac_moment_product

#check HeunSpectralTrees.Periods.blend_moment_integral
#print HeunSpectralTrees.Periods.blend_moment_integral
#print axioms HeunSpectralTrees.Periods.blend_moment_integral

#check HeunSpectralTrees.Periods.blend_moment_product
#print HeunSpectralTrees.Periods.blend_moment_product
#print axioms HeunSpectralTrees.Periods.blend_moment_product

#check HeunSpectralTrees.Periods.chord
#print HeunSpectralTrees.Periods.chord
#print axioms HeunSpectralTrees.Periods.chord

#check HeunSpectralTrees.Periods.chord_choice
#print HeunSpectralTrees.Periods.chord_choice
#print axioms HeunSpectralTrees.Periods.chord_choice

#check HeunSpectralTrees.Periods.chord_zero
#print HeunSpectralTrees.Periods.chord_zero
#print axioms HeunSpectralTrees.Periods.chord_zero

#check HeunSpectralTrees.Periods.chord_one
#print HeunSpectralTrees.Periods.chord_one
#print axioms HeunSpectralTrees.Periods.chord_one

#check HeunSpectralTrees.Periods.chord_analytic
#print HeunSpectralTrees.Periods.chord_analytic
#print axioms HeunSpectralTrees.Periods.chord_analytic

#check HeunSpectralTrees.Periods.chord_norm_lt
#print HeunSpectralTrees.Periods.chord_norm_lt
#print axioms HeunSpectralTrees.Periods.chord_norm_lt

#check HeunSpectralTrees.Periods.chord_ne_zero
#print HeunSpectralTrees.Periods.chord_ne_zero
#print axioms HeunSpectralTrees.Periods.chord_ne_zero

#check HeunSpectralTrees.Periods.chord_norm_le
#print HeunSpectralTrees.Periods.chord_norm_le
#print axioms HeunSpectralTrees.Periods.chord_norm_le

#check HeunSpectralTrees.Periods.bandS
#print HeunSpectralTrees.Periods.bandS
#print axioms HeunSpectralTrees.Periods.bandS

#check HeunSpectralTrees.Periods.bandPole.radial
#print HeunSpectralTrees.Periods.bandPole.radial
#print axioms HeunSpectralTrees.Periods.bandPole.radial

#check HeunSpectralTrees.Periods.rootFactor_derivative
#print HeunSpectralTrees.Periods.rootFactor_derivative
#print axioms HeunSpectralTrees.Periods.rootFactor_derivative

#check HeunSpectralTrees.Periods.onBand.root_derivative
#print HeunSpectralTrees.Periods.onBand.root_derivative
#print axioms HeunSpectralTrees.Periods.onBand.root_derivative

#check HeunSpectralTrees.Periods.onBand.primitive
#print HeunSpectralTrees.Periods.onBand.primitive
#print axioms HeunSpectralTrees.Periods.onBand.primitive

#check HeunSpectralTrees.Periods.onBand.radial_integral
#print HeunSpectralTrees.Periods.onBand.radial_integral
#print axioms HeunSpectralTrees.Periods.onBand.radial_integral

#check HeunSpectralTrees.Periods.exterior_radial_formula
#print HeunSpectralTrees.Periods.exterior_radial_formula
#print axioms HeunSpectralTrees.Periods.exterior_radial_formula

#check HeunSpectralTrees.Periods.pull_barTest
#print HeunSpectralTrees.Periods.pull_barTest
#print axioms HeunSpectralTrees.Periods.pull_barTest

#check HeunSpectralTrees.Periods.extend_test
#print HeunSpectralTrees.Periods.extend_test
#print axioms HeunSpectralTrees.Periods.extend_test

#check HeunSpectralTrees.Periods.star_reverse
#print HeunSpectralTrees.Periods.star_reverse
#print axioms HeunSpectralTrees.Periods.star_reverse

#check HeunSpectralTrees.Periods.star_factor
#print HeunSpectralTrees.Periods.star_factor
#print axioms HeunSpectralTrees.Periods.star_factor

#check HeunSpectralTrees.Periods.star_moment_zero
#print HeunSpectralTrees.Periods.star_moment_zero
#print axioms HeunSpectralTrees.Periods.star_moment_zero

#check HeunSpectralTrees.Periods.star_moment
#print HeunSpectralTrees.Periods.star_moment
#print axioms HeunSpectralTrees.Periods.star_moment

#check HeunSpectralTrees.Periods.beta_power
#print HeunSpectralTrees.Periods.beta_power
#print axioms HeunSpectralTrees.Periods.beta_power

#check HeunSpectralTrees.Periods.star_beta_product
#print HeunSpectralTrees.Periods.star_beta_product
#print axioms HeunSpectralTrees.Periods.star_beta_product

#check HeunSpectralTrees.Operator.radialRemainder
#print HeunSpectralTrees.Operator.radialRemainder
#print axioms HeunSpectralTrees.Operator.radialRemainder

#check HeunSpectralTrees.Operator.radialTerm
#print HeunSpectralTrees.Operator.radialTerm
#print axioms HeunSpectralTrees.Operator.radialTerm

#check HeunSpectralTrees.Operator.radialTerm_integral
#print HeunSpectralTrees.Operator.radialTerm_integral
#print axioms HeunSpectralTrees.Operator.radialTerm_integral

#check HeunSpectralTrees.Operator.radialTerm_bound
#print HeunSpectralTrees.Operator.radialTerm_bound
#print axioms HeunSpectralTrees.Operator.radialTerm_bound

#check HeunSpectralTrees.Operator.radialTerm_sum
#print HeunSpectralTrees.Operator.radialTerm_sum
#print axioms HeunSpectralTrees.Operator.radialTerm_sum

#check HeunSpectralTrees.Operator.radialRemainder_integral
#print HeunSpectralTrees.Operator.radialRemainder_integral
#print axioms HeunSpectralTrees.Operator.radialRemainder_integral

#check HeunSpectralTrees.Planar.cutoff_for_boundary
#print HeunSpectralTrees.Planar.cutoff_for_boundary
#print axioms HeunSpectralTrees.Planar.cutoff_for_boundary

#check HeunSpectralTrees.Planar.component_unbounded
#print HeunSpectralTrees.Planar.component_unbounded
#print axioms HeunSpectralTrees.Planar.component_unbounded

#check HeunSpectralTrees.Planar.complement_of_primitives
#print HeunSpectralTrees.Planar.complement_of_primitives
#print axioms HeunSpectralTrees.Planar.complement_of_primitives

#check HeunSpectralTrees.Operator.bounded_power_extension
#print HeunSpectralTrees.Operator.bounded_power_extension
#print axioms HeunSpectralTrees.Operator.bounded_power_extension

#check HeunSpectralTrees.Operator.weak_moment
#print HeunSpectralTrees.Operator.weak_moment
#print axioms HeunSpectralTrees.Operator.weak_moment

#check HeunSpectralTrees.Operator.CoefficientsTendsto.limit_moments
#print HeunSpectralTrees.Operator.CoefficientsTendsto.limit_moments
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.limit_moments

#check HeunSpectralTrees.Operator.limit_recovery
#print HeunSpectralTrees.Operator.limit_recovery
#print axioms HeunSpectralTrees.Operator.limit_recovery

#check HeunSpectralTrees.Selection.auxiliary_support
#print HeunSpectralTrees.Selection.auxiliary_support
#print axioms HeunSpectralTrees.Selection.auxiliary_support

#check HeunSpectralTrees.Selection.auxiliary_envelope
#print HeunSpectralTrees.Selection.auxiliary_envelope
#print axioms HeunSpectralTrees.Selection.auxiliary_envelope

#check HeunSpectralTrees.Selection.chord_bound
#print HeunSpectralTrees.Selection.chord_bound
#print axioms HeunSpectralTrees.Selection.chord_bound

#check HeunSpectralTrees.Selection.holder_at_mark
#print HeunSpectralTrees.Selection.holder_at_mark
#print axioms HeunSpectralTrees.Selection.holder_at_mark

#check HeunSpectralTrees.Selection.NoHoles
#print HeunSpectralTrees.Selection.NoHoles
#print axioms HeunSpectralTrees.Selection.NoHoles

#check HeunSpectralTrees.Selection.exterior_zero
#print HeunSpectralTrees.Selection.exterior_zero
#print axioms HeunSpectralTrees.Selection.exterior_zero

#check HeunSpectralTrees.Selection.far_component
#print HeunSpectralTrees.Selection.far_component
#print axioms HeunSpectralTrees.Selection.far_component

#check HeunSpectralTrees.Selection.noHoles_of_unbounded
#print HeunSpectralTrees.Selection.noHoles_of_unbounded
#print axioms HeunSpectralTrees.Selection.noHoles_of_unbounded

#check HeunSpectralTrees.Selection.NoHoles.preimage
#print HeunSpectralTrees.Selection.NoHoles.preimage
#print axioms HeunSpectralTrees.Selection.NoHoles.preimage

#check HeunSpectralTrees.Selection.contour_support
#print HeunSpectralTrees.Selection.contour_support
#print axioms HeunSpectralTrees.Selection.contour_support

#check HeunSpectralTrees.Selection.segmentPole_tendsto
#print HeunSpectralTrees.Selection.segmentPole_tendsto
#print axioms HeunSpectralTrees.Selection.segmentPole_tendsto

#check HeunSpectralTrees.Selection.segmentPole_derivative
#print HeunSpectralTrees.Selection.segmentPole_derivative
#print axioms HeunSpectralTrees.Selection.segmentPole_derivative

#check HeunSpectralTrees.Selection.joint_segment_ball
#print HeunSpectralTrees.Selection.joint_segment_ball
#print axioms HeunSpectralTrees.Selection.joint_segment_ball

#check HeunSpectralTrees.Selection.analyticAlongLines
#print HeunSpectralTrees.Selection.analyticAlongLines
#print axioms HeunSpectralTrees.Selection.analyticAlongLines

#check HeunSpectralTrees.Selection.analyticAlongLines.mono
#print HeunSpectralTrees.Selection.analyticAlongLines.mono
#print axioms HeunSpectralTrees.Selection.analyticAlongLines.mono

#check HeunSpectralTrees.Selection.joint_propagation_ball
#print HeunSpectralTrees.Selection.joint_propagation_ball
#print axioms HeunSpectralTrees.Selection.joint_propagation_ball

#check HeunSpectralTrees.Selection.propagate_determinant
#print HeunSpectralTrees.Selection.propagate_determinant
#print axioms HeunSpectralTrees.Selection.propagate_determinant

#check HeunSpectralTrees.Selection.tendsto_joint_determinant
#print HeunSpectralTrees.Selection.tendsto_joint_determinant
#print axioms HeunSpectralTrees.Selection.tendsto_joint_determinant

#check HeunSpectralTrees.Finite.Low.block_10
#print HeunSpectralTrees.Finite.Low.block_10
#print axioms HeunSpectralTrees.Finite.Low.block_10

#check HeunSpectralTrees.Finite.High.Profile
#print HeunSpectralTrees.Finite.High.Profile
#print axioms HeunSpectralTrees.Finite.High.Profile

#check HeunSpectralTrees.Finite.High.Profile.ρ
#print HeunSpectralTrees.Finite.High.Profile.ρ
#print axioms HeunSpectralTrees.Finite.High.Profile.ρ

#check HeunSpectralTrees.Finite.High.Profile.D
#print HeunSpectralTrees.Finite.High.Profile.D
#print axioms HeunSpectralTrees.Finite.High.Profile.D

#check HeunSpectralTrees.Finite.High.Profile.u
#print HeunSpectralTrees.Finite.High.Profile.u
#print axioms HeunSpectralTrees.Finite.High.Profile.u

#check HeunSpectralTrees.Finite.High.Profile.F
#print HeunSpectralTrees.Finite.High.Profile.F
#print axioms HeunSpectralTrees.Finite.High.Profile.F

#check HeunSpectralTrees.Finite.High.Profile.G
#print HeunSpectralTrees.Finite.High.Profile.G
#print axioms HeunSpectralTrees.Finite.High.Profile.G

#check HeunSpectralTrees.Finite.High.Profile.z
#print HeunSpectralTrees.Finite.High.Profile.z
#print axioms HeunSpectralTrees.Finite.High.Profile.z

#check HeunSpectralTrees.Finite.High.Profile.v
#print HeunSpectralTrees.Finite.High.Profile.v
#print axioms HeunSpectralTrees.Finite.High.Profile.v

#check HeunSpectralTrees.Finite.High.Profile.hp
#print HeunSpectralTrees.Finite.High.Profile.hp
#print axioms HeunSpectralTrees.Finite.High.Profile.hp

#check HeunSpectralTrees.Finite.High.Profile.hρ
#print HeunSpectralTrees.Finite.High.Profile.hρ
#print axioms HeunSpectralTrees.Finite.High.Profile.hρ

#check HeunSpectralTrees.Finite.High.Profile.hu
#print HeunSpectralTrees.Finite.High.Profile.hu
#print axioms HeunSpectralTrees.Finite.High.Profile.hu

#check HeunSpectralTrees.Finite.High.Profile.hF
#print HeunSpectralTrees.Finite.High.Profile.hF
#print axioms HeunSpectralTrees.Finite.High.Profile.hF

#check HeunSpectralTrees.Finite.High.Profile.G_identity
#print HeunSpectralTrees.Finite.High.Profile.G_identity
#print axioms HeunSpectralTrees.Finite.High.Profile.G_identity

#check HeunSpectralTrees.Finite.High.Profile.F_le_G
#print HeunSpectralTrees.Finite.High.Profile.F_le_G
#print axioms HeunSpectralTrees.Finite.High.Profile.F_le_G

#check HeunSpectralTrees.Finite.High.Profile.hG
#print HeunSpectralTrees.Finite.High.Profile.hG
#print axioms HeunSpectralTrees.Finite.High.Profile.hG

#check HeunSpectralTrees.Finite.High.Profile.G_le_R
#print HeunSpectralTrees.Finite.High.Profile.G_le_R
#print axioms HeunSpectralTrees.Finite.High.Profile.G_le_R

#check HeunSpectralTrees.Finite.High.Profile.G_le_D
#print HeunSpectralTrees.Finite.High.Profile.G_le_D
#print axioms HeunSpectralTrees.Finite.High.Profile.G_le_D

#check HeunSpectralTrees.Finite.High.Profile.ρ_identity
#print HeunSpectralTrees.Finite.High.Profile.ρ_identity
#print axioms HeunSpectralTrees.Finite.High.Profile.ρ_identity

#check HeunSpectralTrees.Finite.High.Profile.u_identity
#print HeunSpectralTrees.Finite.High.Profile.u_identity
#print axioms HeunSpectralTrees.Finite.High.Profile.u_identity

#check HeunSpectralTrees.Finite.High.Profile.domain
#print HeunSpectralTrees.Finite.High.Profile.domain
#print axioms HeunSpectralTrees.Finite.High.Profile.domain

#check HeunSpectralTrees.Finite.High.Profile.datum
#print HeunSpectralTrees.Finite.High.Profile.datum
#print axioms HeunSpectralTrees.Finite.High.Profile.datum

#check HeunSpectralTrees.Finite.High.Profile.datum_ρ
#print HeunSpectralTrees.Finite.High.Profile.datum_ρ
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_ρ

#check HeunSpectralTrees.Finite.High.Profile.datum_u
#print HeunSpectralTrees.Finite.High.Profile.datum_u
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_u

#check HeunSpectralTrees.Finite.High.Profile.datum_R
#print HeunSpectralTrees.Finite.High.Profile.datum_R
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_R

#check HeunSpectralTrees.Finite.High.Profile.datum_H
#print HeunSpectralTrees.Finite.High.Profile.datum_H
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_H

#check HeunSpectralTrees.Finite.High.Profile.datum_G
#print HeunSpectralTrees.Finite.High.Profile.datum_G
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_G

#check HeunSpectralTrees.Finite.High.Profile.datum_F
#print HeunSpectralTrees.Finite.High.Profile.datum_F
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_F

#check HeunSpectralTrees.Finite.High.Profile.datum_b
#print HeunSpectralTrees.Finite.High.Profile.datum_b
#print axioms HeunSpectralTrees.Finite.High.Profile.datum_b

#check HeunSpectralTrees.Finite.High.Profile.pb_eq
#print HeunSpectralTrees.Finite.High.Profile.pb_eq
#print axioms HeunSpectralTrees.Finite.High.Profile.pb_eq

#check HeunSpectralTrees.Finite.High.Profile.bound_of_verified
#print HeunSpectralTrees.Finite.High.Profile.bound_of_verified
#print axioms HeunSpectralTrees.Finite.High.Profile.bound_of_verified

#check HeunSpectralTrees.Finite.High.gProfile
#print HeunSpectralTrees.Finite.High.gProfile
#print axioms HeunSpectralTrees.Finite.High.gProfile

#check HeunSpectralTrees.Finite.High.gProfile_derivative
#print HeunSpectralTrees.Finite.High.gProfile_derivative
#print axioms HeunSpectralTrees.Finite.High.gProfile_derivative

#check HeunSpectralTrees.Finite.Low.SectorData.area_limit
#print HeunSpectralTrees.Finite.Low.SectorData.area_limit
#print axioms HeunSpectralTrees.Finite.Low.SectorData.area_limit

#check HeunSpectralTrees.Finite.Low.SectorData.sector_area
#print HeunSpectralTrees.Finite.Low.SectorData.sector_area
#print axioms HeunSpectralTrees.Finite.Low.SectorData.sector_area

#check HeunSpectralTrees.Finite.Low.SectorData.area_eq
#print HeunSpectralTrees.Finite.Low.SectorData.area_eq
#print axioms HeunSpectralTrees.Finite.Low.SectorData.area_eq

#check HeunSpectralTrees.Finite.Low.SectorData.area_nonneg
#print HeunSpectralTrees.Finite.Low.SectorData.area_nonneg
#print axioms HeunSpectralTrees.Finite.Low.SectorData.area_nonneg

#check HeunSpectralTrees.Finite.High.Generated.row0_UUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UUULUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row2_UULUUULLUUUULU
