module

import HeunSpectralTrees
import all HeunSpectralTrees.Band.Average
import all HeunSpectralTrees.Band.Beta
import all HeunSpectralTrees.Band.Enclosure
import all HeunSpectralTrees.Band.Entries
import all HeunSpectralTrees.Band.Laurent
import all HeunSpectralTrees.Band.Limits
import all HeunSpectralTrees.Band.Moments
import all HeunSpectralTrees.Band.Rate
import all HeunSpectralTrees.Band.Scaling
import all HeunSpectralTrees.Band.Symbol
import all HeunSpectralTrees.Band.Trace
import all HeunSpectralTrees.Band.Uniform
import all HeunSpectralTrees.Finite.Block00
import all HeunSpectralTrees.Finite.Block01
import all HeunSpectralTrees.Finite.Block02
import all HeunSpectralTrees.Finite.Block03
import all HeunSpectralTrees.Finite.Block04
import all HeunSpectralTrees.Finite.BoxCalculation
import all HeunSpectralTrees.Finite.BoxInputs
import all HeunSpectralTrees.Finite.BoxOps
import all HeunSpectralTrees.Finite.BoxOrder
import all HeunSpectralTrees.Finite.BoxPoint
import all HeunSpectralTrees.Finite.BoxProof
import all HeunSpectralTrees.Finite.BoxStages
import all HeunSpectralTrees.Finite.Boxes
import all HeunSpectralTrees.Finite.HighAcross
import all HeunSpectralTrees.Finite.HighAlgebra
import all HeunSpectralTrees.Finite.HighDecay
import all HeunSpectralTrees.Finite.HighDerivative
import all HeunSpectralTrees.Finite.HighDirection
import all HeunSpectralTrees.Finite.HighDomain
import all HeunSpectralTrees.Finite.HighHalf
import all HeunSpectralTrees.Finite.HighOscillation
import all HeunSpectralTrees.Finite.HighPatch
import all HeunSpectralTrees.Finite.HighReduce
import all HeunSpectralTrees.Finite.HighSinc
import all HeunSpectralTrees.Finite.HighSplice
import all HeunSpectralTrees.Finite.HighTangent
import all HeunSpectralTrees.Finite.HighTarget
import all HeunSpectralTrees.Finite.Low
import all HeunSpectralTrees.Finite.LowArea
import all HeunSpectralTrees.Finite.LowBypass
import all HeunSpectralTrees.Finite.LowContacts
import all HeunSpectralTrees.Finite.LowContinuation
import all HeunSpectralTrees.Finite.LowContour
import all HeunSpectralTrees.Finite.LowCounting
import all HeunSpectralTrees.Finite.LowDecay
import all HeunSpectralTrees.Finite.LowEdge
import all HeunSpectralTrees.Finite.LowEnumeration
import all HeunSpectralTrees.Finite.LowExchange
import all HeunSpectralTrees.Finite.LowFlip
import all HeunSpectralTrees.Finite.LowForm
import all HeunSpectralTrees.Finite.LowLogChange
import all HeunSpectralTrees.Finite.LowLogPath
import all HeunSpectralTrees.Finite.LowRays
import all HeunSpectralTrees.Finite.LowRectangle
import all HeunSpectralTrees.Finite.LowShore
import all HeunSpectralTrees.Finite.LowSigns
import all HeunSpectralTrees.Finite.LowSingular
import all HeunSpectralTrees.Finite.LowSwap
import all HeunSpectralTrees.Finite.LowThree
import all HeunSpectralTrees.Finite.ModelAngles
import all HeunSpectralTrees.Finite.Orientation
import all HeunSpectralTrees.Finite.Polygon
import all HeunSpectralTrees.Finite.Side
import all HeunSpectralTrees.Finite.Turns
import all HeunSpectralTrees.Finite.Winding
import all HeunSpectralTrees.Geometry.Arclength
import all HeunSpectralTrees.Geometry.Average
import all HeunSpectralTrees.Geometry.Bypass
import all HeunSpectralTrees.Geometry.Chord
import all HeunSpectralTrees.Geometry.Cluster
import all HeunSpectralTrees.Geometry.Concatenation
import all HeunSpectralTrees.Geometry.Cone
import all HeunSpectralTrees.Geometry.Crossing
import all HeunSpectralTrees.Geometry.DerivativeScale
import all HeunSpectralTrees.Geometry.Directions
import all HeunSpectralTrees.Geometry.Exterior
import all HeunSpectralTrees.Geometry.FiniteDistance
import all HeunSpectralTrees.Geometry.Gap
import all HeunSpectralTrees.Geometry.Geodesic
import all HeunSpectralTrees.Geometry.HighLevel
import all HeunSpectralTrees.Geometry.Incidence
import all HeunSpectralTrees.Geometry.Labelled
import all HeunSpectralTrees.Geometry.Legs
import all HeunSpectralTrees.Geometry.LevelBounds
import all HeunSpectralTrees.Geometry.Metric
import all HeunSpectralTrees.Geometry.OrbitShift
import all HeunSpectralTrees.Geometry.Orientation
import all HeunSpectralTrees.Geometry.Outward
import all HeunSpectralTrees.Geometry.PlaneDistance
import all HeunSpectralTrees.Geometry.Positive
import all HeunSpectralTrees.Geometry.PowerMean
import all HeunSpectralTrees.Geometry.Primitive
import all HeunSpectralTrees.Geometry.Proper
import all HeunSpectralTrees.Geometry.Reversal
import all HeunSpectralTrees.Geometry.Rise
import all HeunSpectralTrees.Geometry.Separation
import all HeunSpectralTrees.Geometry.Sides
import all HeunSpectralTrees.Geometry.StarPrimitive
import all HeunSpectralTrees.Geometry.Subarc
import all HeunSpectralTrees.Geometry.SupportTree
import all HeunSpectralTrees.Geometry.Topology
import all HeunSpectralTrees.Geometry.Vertical
import all HeunSpectralTrees.Geometry.Winding
import all HeunSpectralTrees.LowContact.Argument
import all HeunSpectralTrees.LowContact.Bounds
import all HeunSpectralTrees.LowContact.Distances
import all HeunSpectralTrees.LowContact.Exchange
import all HeunSpectralTrees.LowContact.Forms
import all HeunSpectralTrees.LowContact.Inset
import all HeunSpectralTrees.LowContact.Integrals
import all HeunSpectralTrees.LowContact.Joint
import all HeunSpectralTrees.LowContact.Jump
import all HeunSpectralTrees.LowContact.LocalRoot
import all HeunSpectralTrees.LowContact.Mean
import all HeunSpectralTrees.LowContact.MovingDisk
import all HeunSpectralTrees.LowContact.Phase
import all HeunSpectralTrees.LowContact.PoleRemoval
import all HeunSpectralTrees.LowContact.Rays
import all HeunSpectralTrees.LowContact.Reciprocal
import all HeunSpectralTrees.LowContact.Rotate
import all HeunSpectralTrees.LowContact.SectorChart
import all HeunSpectralTrees.LowContact.Segment
import all HeunSpectralTrees.LowContact.Wedge
import all HeunSpectralTrees.LowRadial.Approximation
import all HeunSpectralTrees.LowRadial.ArmTaylor
import all HeunSpectralTrees.LowRadial.ArmVariation
import all HeunSpectralTrees.LowRadial.Axis
import all HeunSpectralTrees.LowRadial.AxisField
import all HeunSpectralTrees.LowRadial.Bending
import all HeunSpectralTrees.LowRadial.ChartCompact
import all HeunSpectralTrees.LowRadial.ChartControl
import all HeunSpectralTrees.LowRadial.ChartJoint
import all HeunSpectralTrees.LowRadial.ChartPower
import all HeunSpectralTrees.LowRadial.ChartRegion
import all HeunSpectralTrees.LowRadial.ChartUnique
import all HeunSpectralTrees.LowRadial.Compact
import all HeunSpectralTrees.LowRadial.CrossingNormal
import all HeunSpectralTrees.LowRadial.Directions
import all HeunSpectralTrees.LowRadial.Disk
import all HeunSpectralTrees.LowRadial.Face
import all HeunSpectralTrees.LowRadial.Gap
import all HeunSpectralTrees.LowRadial.Growth
import all HeunSpectralTrees.LowRadial.HullProjection
import all HeunSpectralTrees.LowRadial.Induction
import all HeunSpectralTrees.LowRadial.InitialRank
import all HeunSpectralTrees.LowRadial.Intervals
import all HeunSpectralTrees.LowRadial.JointChartPower
import all HeunSpectralTrees.LowRadial.KernelLimit
import all HeunSpectralTrees.LowRadial.LocalAnalytic
import all HeunSpectralTrees.LowRadial.MomentChart
import all HeunSpectralTrees.LowRadial.Monomial
import all HeunSpectralTrees.LowRadial.Motion
import all HeunSpectralTrees.LowRadial.Order
import all HeunSpectralTrees.LowRadial.Paired
import all HeunSpectralTrees.LowRadial.Parameter
import all HeunSpectralTrees.LowRadial.Pole
import all HeunSpectralTrees.LowRadial.Positive
import all HeunSpectralTrees.LowRadial.PowerKernel
import all HeunSpectralTrees.LowRadial.Propagate
import all HeunSpectralTrees.LowRadial.Quadratic
import all HeunSpectralTrees.LowRadial.RealProbe
import all HeunSpectralTrees.LowRadial.Reindex
import all HeunSpectralTrees.LowRadial.Safety
import all HeunSpectralTrees.LowRadial.Separation
import all HeunSpectralTrees.LowRadial.Strip
import all HeunSpectralTrees.LowRadial.Tangent
import all HeunSpectralTrees.LowRadial.TipGap
import all HeunSpectralTrees.LowRadial.Tube
import all HeunSpectralTrees.LowRadial.Vandermonde
import all HeunSpectralTrees.LowRadial.VariableBound
import all HeunSpectralTrees.LowRadial.Vertex
import all HeunSpectralTrees.LowRadial.WedgeTrace
import all HeunSpectralTrees.Main.CancelMetric
import all HeunSpectralTrees.Main.Frozen
import all HeunSpectralTrees.Main.MarkPath
import all HeunSpectralTrees.Main.Selection
import all HeunSpectralTrees.Main.Translation
import all HeunSpectralTrees.Main.TreeCochain
import all HeunSpectralTrees.Periods.AlongPath
import all HeunSpectralTrees.Periods.BetaLaw
import all HeunSpectralTrees.Periods.Blend
import all HeunSpectralTrees.Periods.BlendNull
import all HeunSpectralTrees.Periods.Cauchy
import all HeunSpectralTrees.Periods.Differentiate
import all HeunSpectralTrees.Periods.Ends
import all HeunSpectralTrees.Periods.Germ
import all HeunSpectralTrees.Periods.Growth
import all HeunSpectralTrees.Periods.Indicial
import all HeunSpectralTrees.Periods.Jump
import all HeunSpectralTrees.Periods.Kernel
import all HeunSpectralTrees.Periods.Laurent
import all HeunSpectralTrees.Periods.Line
import all HeunSpectralTrees.Periods.LogExterior
import all HeunSpectralTrees.Periods.Mass
import all HeunSpectralTrees.Periods.OpenSide
import all HeunSpectralTrees.Periods.Operator
import all HeunSpectralTrees.Periods.PFSystem
import all HeunSpectralTrees.Periods.PathOperator
import all HeunSpectralTrees.Periods.PicardDisk
import all HeunSpectralTrees.Periods.PicardStep
import all HeunSpectralTrees.Periods.PicardUnique
import all HeunSpectralTrees.Periods.Potential
import all HeunSpectralTrees.Periods.Projection
import all HeunSpectralTrees.Periods.Ray
import all HeunSpectralTrees.Periods.Residue
import all HeunSpectralTrees.Periods.Rotation
import all HeunSpectralTrees.Periods.RotationTrials
import all HeunSpectralTrees.Periods.SmallRoot
import all HeunSpectralTrees.Periods.Support
import all HeunSpectralTrees.Periods.TestMeasure
import all HeunSpectralTrees.Periods.Transport
import all HeunSpectralTrees.Periods.Triangle
import all HeunSpectralTrees.Periods.Unicity
import all HeunSpectralTrees.Periods.UniformRoot
import all HeunSpectralTrees.Periods.UniformRoots
import all HeunSpectralTrees.Phase.Arc
import all HeunSpectralTrees.Phase.DiskPolynomial
import all HeunSpectralTrees.Phase.Faces
import all HeunSpectralTrees.Phase.Masses
import all HeunSpectralTrees.Phase.Means
import all HeunSpectralTrees.Phase.Polytope
import all HeunSpectralTrees.Phase.Response
import all HeunSpectralTrees.Phase.Velocity
import all HeunSpectralTrees.Phase.Vertices
import all HeunSpectralTrees.Phase.WaveFormula
import all HeunSpectralTrees.Selection.Active
import all HeunSpectralTrees.Selection.ApproximateIdentity
import all HeunSpectralTrees.Selection.Balance
import all HeunSpectralTrees.Selection.BarrierFibre
import all HeunSpectralTrees.Selection.BarrierSection
import all HeunSpectralTrees.Selection.ChartAverage
import all HeunSpectralTrees.Selection.ChartBounds
import all HeunSpectralTrees.Selection.ChartCalibrate
import all HeunSpectralTrees.Selection.ChartCircle
import all HeunSpectralTrees.Selection.ChartDecay
import all HeunSpectralTrees.Selection.ChartDominated
import all HeunSpectralTrees.Selection.ChartFubini
import all HeunSpectralTrees.Selection.ChartImage
import all HeunSpectralTrees.Selection.ChartIntegral
import all HeunSpectralTrees.Selection.ChartKernel
import all HeunSpectralTrees.Selection.ChartLift
import all HeunSpectralTrees.Selection.ChartLimit
import all HeunSpectralTrees.Selection.ChartLipschitz
import all HeunSpectralTrees.Selection.ChartNull
import all HeunSpectralTrees.Selection.ChartPrimitive
import all HeunSpectralTrees.Selection.ChartPullback
import all HeunSpectralTrees.Selection.ChartRadial
import all HeunSpectralTrees.Selection.ChartSmooth
import all HeunSpectralTrees.Selection.ChartTest
import all HeunSpectralTrees.Selection.CircularLog
import all HeunSpectralTrees.Selection.ConeGeometry
import all HeunSpectralTrees.Selection.Convolution
import all HeunSpectralTrees.Selection.Counting
import all HeunSpectralTrees.Selection.DetBounds
import all HeunSpectralTrees.Selection.Diagonal
import all HeunSpectralTrees.Selection.Discriminant
import all HeunSpectralTrees.Selection.DiskControl
import all HeunSpectralTrees.Selection.DiskPrimitive
import all HeunSpectralTrees.Selection.DiskSeparation
import all HeunSpectralTrees.Selection.EigenSequence
import all HeunSpectralTrees.Selection.Extremal
import all HeunSpectralTrees.Selection.GlueAffine
import all HeunSpectralTrees.Selection.GlueLevel
import all HeunSpectralTrees.Selection.GlueLower
import all HeunSpectralTrees.Selection.GluePass
import all HeunSpectralTrees.Selection.GlueZero
import all HeunSpectralTrees.Selection.Hausdorff
import all HeunSpectralTrees.Selection.KernelBounds
import all HeunSpectralTrees.Selection.KernelConvergence
import all HeunSpectralTrees.Selection.LimitRoots
import all HeunSpectralTrees.Selection.LocalSupport
import all HeunSpectralTrees.Selection.Localization
import all HeunSpectralTrees.Selection.LogUniqueness
import all HeunSpectralTrees.Selection.MovingDomain
import all HeunSpectralTrees.Selection.Multiplicity
import all HeunSpectralTrees.Selection.Outside
import all HeunSpectralTrees.Selection.Parameters
import all HeunSpectralTrees.Selection.Pencil
import all HeunSpectralTrees.Selection.Pointwise
import all HeunSpectralTrees.Selection.Potentials
import all HeunSpectralTrees.Selection.RankAlgebra
import all HeunSpectralTrees.Selection.Ratios
import all HeunSpectralTrees.Selection.RealTest
import all HeunSpectralTrees.Selection.Reciprocal
import all HeunSpectralTrees.Selection.RegularPotential
import all HeunSpectralTrees.Selection.RootParameters
import all HeunSpectralTrees.Selection.ScaledRoots
import all HeunSpectralTrees.Selection.SlopeCone
import all HeunSpectralTrees.Selection.SlopeIndicator
import all HeunSpectralTrees.Selection.SlopeLog
import all HeunSpectralTrees.Selection.SlopePass
import all HeunSpectralTrees.Selection.SlopeRegion
import all HeunSpectralTrees.Selection.SlopeTest
import all HeunSpectralTrees.Selection.SlopeTransport
import all HeunSpectralTrees.Selection.SmoothSlope
import all HeunSpectralTrees.Selection.ZeroMeasures
import all HeunSpectralTrees.Setup.Eigen
import all HeunSpectralTrees.Setup.Measure
import all HeunSpectralTrees.Setup.Operator
import all HeunSpectralTrees.Setup.Separation
import all HeunSpectralTrees.Setup.Spectrum
import all HeunSpectralTrees.Spatial.AngularChecks
import all HeunSpectralTrees.Spatial.Approx
import all HeunSpectralTrees.Spatial.Averages
import all HeunSpectralTrees.Spatial.Bernstein
import all HeunSpectralTrees.Spatial.Certificate
import all HeunSpectralTrees.Spatial.Check
import all HeunSpectralTrees.Spatial.CheckRow
import all HeunSpectralTrees.Spatial.Circle
import all HeunSpectralTrees.Spatial.CircleExpansion
import all HeunSpectralTrees.Spatial.CircleLaws
import all HeunSpectralTrees.Spatial.CircleParseval
import all HeunSpectralTrees.Spatial.CirclePieces
import all HeunSpectralTrees.Spatial.CircleProduct
import all HeunSpectralTrees.Spatial.CircleRegular
import all HeunSpectralTrees.Spatial.Coefficients
import all HeunSpectralTrees.Spatial.Curve
import all HeunSpectralTrees.Spatial.CutEnergy
import all HeunSpectralTrees.Spatial.Derivatives
import all HeunSpectralTrees.Spatial.Horner
import all HeunSpectralTrees.Spatial.Integrate
import all HeunSpectralTrees.Spatial.Kernel
import all HeunSpectralTrees.Spatial.LogShift
import all HeunSpectralTrees.Spatial.Loss
import all HeunSpectralTrees.Spatial.Mixture
import all HeunSpectralTrees.Spatial.Pair
import all HeunSpectralTrees.Spatial.PairedData
import all HeunSpectralTrees.Spatial.Prefix
import all HeunSpectralTrees.Spatial.Price
import all HeunSpectralTrees.Spatial.Row0
import all HeunSpectralTrees.Spatial.Row1
import all HeunSpectralTrees.Spatial.Row2
import all HeunSpectralTrees.Spatial.Row3
import all HeunSpectralTrees.Spatial.Row4
import all HeunSpectralTrees.Spatial.Separation
import all HeunSpectralTrees.Spatial.Series
import all HeunSpectralTrees.Spatial.Slope
import all HeunSpectralTrees.Spatial.Taylor
import all HeunSpectralTrees.Spatial.Waves
import all HeunSpectralTrees.Velocity.Affine
import all HeunSpectralTrees.Velocity.Cuts
import all HeunSpectralTrees.Velocity.Difference
import all HeunSpectralTrees.Velocity.Dominated
import all HeunSpectralTrees.Velocity.Edges
import all HeunSpectralTrees.Velocity.Jacobian
import all HeunSpectralTrees.Velocity.Periodic
import all HeunSpectralTrees.Velocity.Piecewise
import all HeunSpectralTrees.Velocity.Product
import all HeunSpectralTrees.Velocity.Range
import all HeunSpectralTrees.Velocity.Regular
import all HeunSpectralTrees.Velocity.Variance

#check HeunSpectralTrees.Operator
#print HeunSpectralTrees.Operator
#print axioms HeunSpectralTrees.Operator

#check HeunSpectralTrees.Operator.lambda
#print HeunSpectralTrees.Operator.lambda
#print axioms HeunSpectralTrees.Operator.lambda

#check HeunSpectralTrees.Operator.differential
#print HeunSpectralTrees.Operator.differential
#print axioms HeunSpectralTrees.Operator.differential

#check HeunSpectralTrees.Operator.action
#print HeunSpectralTrees.Operator.action
#print axioms HeunSpectralTrees.Operator.action

#check HeunSpectralTrees.Operator.matrix
#print HeunSpectralTrees.Operator.matrix
#print axioms HeunSpectralTrees.Operator.matrix

#check HeunSpectralTrees.Operator.top_coeff
#print HeunSpectralTrees.Operator.top_coeff
#print axioms HeunSpectralTrees.Operator.top_coeff

#check HeunSpectralTrees.Operator.differential_natDegree_le
#print HeunSpectralTrees.Operator.differential_natDegree_le
#print axioms HeunSpectralTrees.Operator.differential_natDegree_le

#check HeunSpectralTrees.Operator.differential_coeff_succ
#print HeunSpectralTrees.Operator.differential_coeff_succ
#print axioms HeunSpectralTrees.Operator.differential_coeff_succ

#check HeunSpectralTrees.Operator.action_natDegree_le
#print HeunSpectralTrees.Operator.action_natDegree_le
#print axioms HeunSpectralTrees.Operator.action_natDegree_le

#check HeunSpectralTrees.Operator.action_eq_iff
#print HeunSpectralTrees.Operator.action_eq_iff
#print axioms HeunSpectralTrees.Operator.action_eq_iff

#check HeunSpectralTrees.meshPoint
#print HeunSpectralTrees.meshPoint
#print axioms HeunSpectralTrees.meshPoint

#check HeunSpectralTrees.mesh_gap
#print HeunSpectralTrees.mesh_gap
#print axioms HeunSpectralTrees.mesh_gap

#check HeunSpectralTrees.mesh_le
#print HeunSpectralTrees.mesh_le
#print axioms HeunSpectralTrees.mesh_le

#check HeunSpectralTrees.sample_location
#print HeunSpectralTrees.sample_location
#print axioms HeunSpectralTrees.sample_location

#check HeunSpectralTrees.mesh_sum
#print HeunSpectralTrees.mesh_sum
#print axioms HeunSpectralTrees.mesh_sum

#check HeunSpectralTrees.mesh_error
#print HeunSpectralTrees.mesh_error
#print axioms HeunSpectralTrees.mesh_error

#check HeunSpectralTrees.moving_average
#print HeunSpectralTrees.moving_average
#print axioms HeunSpectralTrees.moving_average

#check HeunSpectralTrees.Operator.betaWeight
#print HeunSpectralTrees.Operator.betaWeight
#print axioms HeunSpectralTrees.Operator.betaWeight

#check HeunSpectralTrees.Operator.beta_zero
#print HeunSpectralTrees.Operator.beta_zero
#print axioms HeunSpectralTrees.Operator.beta_zero

#check HeunSpectralTrees.Operator.beta_derivative
#print HeunSpectralTrees.Operator.beta_derivative
#print axioms HeunSpectralTrees.Operator.beta_derivative

#check HeunSpectralTrees.Operator.beta_step
#print HeunSpectralTrees.Operator.beta_step
#print axioms HeunSpectralTrees.Operator.beta_step

#check HeunSpectralTrees.Operator.beta_scaled
#print HeunSpectralTrees.Operator.beta_scaled
#print axioms HeunSpectralTrees.Operator.beta_scaled

#check HeunSpectralTrees.Operator.choose_neg_factorial
#print HeunSpectralTrees.Operator.choose_neg_factorial
#print axioms HeunSpectralTrees.Operator.choose_neg_factorial

#check HeunSpectralTrees.Operator.beta_choose
#print HeunSpectralTrees.Operator.beta_choose
#print axioms HeunSpectralTrees.Operator.beta_choose

#check HeunSpectralTrees.Subsequence.Admissible
#print HeunSpectralTrees.Subsequence.Admissible
#print axioms HeunSpectralTrees.Subsequence.Admissible

#check HeunSpectralTrees.Subsequence.measurable_frequent
#print HeunSpectralTrees.Subsequence.measurable_frequent
#print axioms HeunSpectralTrees.Subsequence.measurable_frequent

#check HeunSpectralTrees.Subsequence.refine_family
#print HeunSpectralTrees.Subsequence.refine_family
#print axioms HeunSpectralTrees.Subsequence.refine_family

#check HeunSpectralTrees.Subsequence.measurable_cluster
#print HeunSpectralTrees.Subsequence.measurable_cluster
#print axioms HeunSpectralTrees.Subsequence.measurable_cluster

#check HeunSpectralTrees.Selection.FiniteEnvelopeAt
#print HeunSpectralTrees.Selection.FiniteEnvelopeAt
#print axioms HeunSpectralTrees.Selection.FiniteEnvelopeAt

#check HeunSpectralTrees.Selection.DistinctActiveAt
#print HeunSpectralTrees.Selection.DistinctActiveAt
#print axioms HeunSpectralTrees.Selection.DistinctActiveAt

#check HeunSpectralTrees.Selection.active_fderiv_eq
#print HeunSpectralTrees.Selection.active_fderiv_eq
#print axioms HeunSpectralTrees.Selection.active_fderiv_eq

#check HeunSpectralTrees.Selection.DistinctActiveAt.not_differentiable
#print HeunSpectralTrees.Selection.DistinctActiveAt.not_differentiable
#print axioms HeunSpectralTrees.Selection.DistinctActiveAt.not_differentiable

#check HeunSpectralTrees.Selection.FiniteEnvelopeAt.local_lipschitz
#print HeunSpectralTrees.Selection.FiniteEnvelopeAt.local_lipschitz
#print axioms HeunSpectralTrees.Selection.FiniteEnvelopeAt.local_lipschitz

#check HeunSpectralTrees.Selection.FiniteEnvelopeAt.continuousAt
#print HeunSpectralTrees.Selection.FiniteEnvelopeAt.continuousAt
#print axioms HeunSpectralTrees.Selection.FiniteEnvelopeAt.continuousAt

#check HeunSpectralTrees.Selection.ae_differentiable_envelopes
#print HeunSpectralTrees.Selection.ae_differentiable_envelopes
#print axioms HeunSpectralTrees.Selection.ae_differentiable_envelopes

#check HeunSpectralTrees.Selection.ae_no_distinct_active
#print HeunSpectralTrees.Selection.ae_no_distinct_active
#print axioms HeunSpectralTrees.Selection.ae_no_distinct_active

#check HeunSpectralTrees.Selection.holomorphic_jacobian
#print HeunSpectralTrees.Selection.holomorphic_jacobian
#print axioms HeunSpectralTrees.Selection.holomorphic_jacobian

#check HeunSpectralTrees.Selection.integrableOn_pullback
#print HeunSpectralTrees.Selection.integrableOn_pullback
#print axioms HeunSpectralTrees.Selection.integrableOn_pullback

#check HeunSpectralTrees.Selection.generic_axis
#print HeunSpectralTrees.Selection.generic_axis
#print axioms HeunSpectralTrees.Selection.generic_axis

#check HeunSpectralTrees.Selection.slitDisk
#print HeunSpectralTrees.Selection.slitDisk
#print axioms HeunSpectralTrees.Selection.slitDisk

#check HeunSpectralTrees.Selection.rootLift
#print HeunSpectralTrees.Selection.rootLift
#print axioms HeunSpectralTrees.Selection.rootLift

#check HeunSpectralTrees.Selection.slitDisk_open
#print HeunSpectralTrees.Selection.slitDisk_open
#print axioms HeunSpectralTrees.Selection.slitDisk_open

#check HeunSpectralTrees.Selection.rootLift_pow
#print HeunSpectralTrees.Selection.rootLift_pow
#print axioms HeunSpectralTrees.Selection.rootLift_pow

#check HeunSpectralTrees.Selection.rootLift_analytic
#print HeunSpectralTrees.Selection.rootLift_analytic
#print axioms HeunSpectralTrees.Selection.rootLift_analytic

#check HeunSpectralTrees.Selection.rootLift_mem
#print HeunSpectralTrees.Selection.rootLift_mem
#print axioms HeunSpectralTrees.Selection.rootLift_mem

#check HeunSpectralTrees.Selection.slitDisk_avoid
#print HeunSpectralTrees.Selection.slitDisk_avoid
#print axioms HeunSpectralTrees.Selection.slitDisk_avoid

#check HeunSpectralTrees.Selection.slitDisk_segment
#print HeunSpectralTrees.Selection.slitDisk_segment
#print axioms HeunSpectralTrees.Selection.slitDisk_segment

#check HeunSpectralTrees.Selection.average
#print HeunSpectralTrees.Selection.average
#print axioms HeunSpectralTrees.Selection.average

#check HeunSpectralTrees.Selection.measurable_average
#print HeunSpectralTrees.Selection.measurable_average
#print axioms HeunSpectralTrees.Selection.measurable_average

#check HeunSpectralTrees.Selection.lintegral_translated
#print HeunSpectralTrees.Selection.lintegral_translated
#print axioms HeunSpectralTrees.Selection.lintegral_translated

#check HeunSpectralTrees.Selection.integrable_translated
#print HeunSpectralTrees.Selection.integrable_translated
#print axioms HeunSpectralTrees.Selection.integrable_translated

#check HeunSpectralTrees.Selection.eLpNorm_average_sub_le
#print HeunSpectralTrees.Selection.eLpNorm_average_sub_le
#print axioms HeunSpectralTrees.Selection.eLpNorm_average_sub_le

#check HeunSpectralTrees.Selection.bounded_average
#print HeunSpectralTrees.Selection.bounded_average
#print axioms HeunSpectralTrees.Selection.bounded_average

#check HeunSpectralTrees.Selection.tendsto_average_bounded
#print HeunSpectralTrees.Selection.tendsto_average_bounded
#print axioms HeunSpectralTrees.Selection.tendsto_average_bounded

#check HeunSpectralTrees.Selection.tendsto_eLpNorm_average_bounded
#print HeunSpectralTrees.Selection.tendsto_eLpNorm_average_bounded
#print axioms HeunSpectralTrees.Selection.tendsto_eLpNorm_average_bounded

#check HeunSpectralTrees.Selection.joint_ae_subsequence
#print HeunSpectralTrees.Selection.joint_ae_subsequence
#print axioms HeunSpectralTrees.Selection.joint_ae_subsequence

#check HeunSpectralTrees.Selection.separating_disk
#print HeunSpectralTrees.Selection.separating_disk
#print axioms HeunSpectralTrees.Selection.separating_disk

#check HeunSpectralTrees.Selection.mem_convexHull_of_mem_disks
#print HeunSpectralTrees.Selection.mem_convexHull_of_mem_disks
#print axioms HeunSpectralTrees.Selection.mem_convexHull_of_mem_disks

#check HeunSpectralTrees.Selection.entire_linear
#print HeunSpectralTrees.Selection.entire_linear
#print axioms HeunSpectralTrees.Selection.entire_linear

#check HeunSpectralTrees.Selection.OneLowerSide
#print HeunSpectralTrees.Selection.OneLowerSide
#print axioms HeunSpectralTrees.Selection.OneLowerSide

#check HeunSpectralTrees.Selection.OneLowerSide.of_mem
#print HeunSpectralTrees.Selection.OneLowerSide.of_mem
#print axioms HeunSpectralTrees.Selection.OneLowerSide.of_mem

#check HeunSpectralTrees.Selection.OneLowerSide.separate
#print HeunSpectralTrees.Selection.OneLowerSide.separate
#print axioms HeunSpectralTrees.Selection.OneLowerSide.separate

#check HeunSpectralTrees.Selection.lowerLevel
#print HeunSpectralTrees.Selection.lowerLevel
#print axioms HeunSpectralTrees.Selection.lowerLevel

#check HeunSpectralTrees.Selection.closedLevel
#print HeunSpectralTrees.Selection.closedLevel
#print axioms HeunSpectralTrees.Selection.closedLevel

#check HeunSpectralTrees.Selection.lowerLevel_open
#print HeunSpectralTrees.Selection.lowerLevel_open
#print axioms HeunSpectralTrees.Selection.lowerLevel_open

#check HeunSpectralTrees.Selection.closure_lowerLevel_subset
#print HeunSpectralTrees.Selection.closure_lowerLevel_subset
#print axioms HeunSpectralTrees.Selection.closure_lowerLevel_subset

#check HeunSpectralTrees.Selection.locallyIntegrable_invNorm
#print HeunSpectralTrees.Selection.locallyIntegrable_invNorm
#print axioms HeunSpectralTrees.Selection.locallyIntegrable_invNorm

#check HeunSpectralTrees.Selection.locallyIntegrable_cauchyKernel
#print HeunSpectralTrees.Selection.locallyIntegrable_cauchyKernel
#print axioms HeunSpectralTrees.Selection.locallyIntegrable_cauchyKernel

#check HeunSpectralTrees.Selection.log_norm_bound
#print HeunSpectralTrees.Selection.log_norm_bound
#print axioms HeunSpectralTrees.Selection.log_norm_bound

#check HeunSpectralTrees.Selection.locallyIntegrable_logKernel
#print HeunSpectralTrees.Selection.locallyIntegrable_logKernel
#print axioms HeunSpectralTrees.Selection.locallyIntegrable_logKernel

#check HeunSpectralTrees.Selection.support_segment
#print HeunSpectralTrees.Selection.support_segment
#print axioms HeunSpectralTrees.Selection.support_segment

#check HeunSpectralTrees.Selection.global_support
#print HeunSpectralTrees.Selection.global_support
#print axioms HeunSpectralTrees.Selection.global_support

#check HeunSpectralTrees.Selection.commonInterior
#print HeunSpectralTrees.Selection.commonInterior
#print axioms HeunSpectralTrees.Selection.commonInterior

#check HeunSpectralTrees.Selection.commonInterior_mono
#print HeunSpectralTrees.Selection.commonInterior_mono
#print axioms HeunSpectralTrees.Selection.commonInterior_mono

#check HeunSpectralTrees.Selection.commonInterior_subset
#print HeunSpectralTrees.Selection.commonInterior_subset
#print axioms HeunSpectralTrees.Selection.commonInterior_subset

#check HeunSpectralTrees.Selection.interior_subset_commonInterior
#print HeunSpectralTrees.Selection.interior_subset_commonInterior
#print axioms HeunSpectralTrees.Selection.interior_subset_commonInterior

#check HeunSpectralTrees.Selection.liminf_moving_domain
#print HeunSpectralTrees.Selection.liminf_moving_domain
#print axioms HeunSpectralTrees.Selection.liminf_moving_domain

#check HeunSpectralTrees.Selection.limsup_moving_domain
#print HeunSpectralTrees.Selection.limsup_moving_domain
#print axioms HeunSpectralTrees.Selection.limsup_moving_domain

#check HeunSpectralTrees.Selection.tendsto_moving_domain
#print HeunSpectralTrees.Selection.tendsto_moving_domain
#print axioms HeunSpectralTrees.Selection.tendsto_moving_domain

#check HeunSpectralTrees.Selection.jet
#print HeunSpectralTrees.Selection.jet
#print axioms HeunSpectralTrees.Selection.jet

#check HeunSpectralTrees.Selection.jet_zero
#print HeunSpectralTrees.Selection.jet_zero
#print axioms HeunSpectralTrees.Selection.jet_zero

#check HeunSpectralTrees.Selection.jet_succ
#print HeunSpectralTrees.Selection.jet_succ
#print axioms HeunSpectralTrees.Selection.jet_succ

#check HeunSpectralTrees.Selection.natDegree_jet
#print HeunSpectralTrees.Selection.natDegree_jet
#print axioms HeunSpectralTrees.Selection.natDegree_jet

#check HeunSpectralTrees.Selection.card_roots_jet
#print HeunSpectralTrees.Selection.card_roots_jet
#print axioms HeunSpectralTrees.Selection.card_roots_jet

#check HeunSpectralTrees.Selection.jet_ne_zero
#print HeunSpectralTrees.Selection.jet_ne_zero
#print axioms HeunSpectralTrees.Selection.jet_ne_zero

#check HeunSpectralTrees.Selection.zeroTransform
#print HeunSpectralTrees.Selection.zeroTransform
#print axioms HeunSpectralTrees.Selection.zeroTransform

#check HeunSpectralTrees.Selection.zeroTransform_jet
#print HeunSpectralTrees.Selection.zeroTransform_jet
#print axioms HeunSpectralTrees.Selection.zeroTransform_jet

#check HeunSpectralTrees.Selection.factor
#print HeunSpectralTrees.Selection.factor
#print axioms HeunSpectralTrees.Selection.factor

#check HeunSpectralTrees.Selection.factor_eq
#print HeunSpectralTrees.Selection.factor_eq
#print axioms HeunSpectralTrees.Selection.factor_eq

#check HeunSpectralTrees.Selection.prod_factor
#print HeunSpectralTrees.Selection.prod_factor
#print axioms HeunSpectralTrees.Selection.prod_factor

#check HeunSpectralTrees.Selection.tendsto_degree_factor
#print HeunSpectralTrees.Selection.tendsto_degree_factor
#print axioms HeunSpectralTrees.Selection.tendsto_degree_factor

#check HeunSpectralTrees.Selection.tendsto_prod_factor
#print HeunSpectralTrees.Selection.tendsto_prod_factor
#print axioms HeunSpectralTrees.Selection.tendsto_prod_factor

#check HeunSpectralTrees.Selection.slopeEps
#print HeunSpectralTrees.Selection.slopeEps
#print axioms HeunSpectralTrees.Selection.slopeEps

#check HeunSpectralTrees.Selection.slopeLog
#print HeunSpectralTrees.Selection.slopeLog
#print axioms HeunSpectralTrees.Selection.slopeLog

#check HeunSpectralTrees.Selection.slopeEps_pos
#print HeunSpectralTrees.Selection.slopeEps_pos
#print axioms HeunSpectralTrees.Selection.slopeEps_pos

#check HeunSpectralTrees.Selection.slopeLog_zero
#print HeunSpectralTrees.Selection.slopeLog_zero
#print axioms HeunSpectralTrees.Selection.slopeLog_zero

#check HeunSpectralTrees.Selection.tendsto_slopeEps
#print HeunSpectralTrees.Selection.tendsto_slopeEps
#print axioms HeunSpectralTrees.Selection.tendsto_slopeEps

#check HeunSpectralTrees.Selection.slopeLog_slit
#print HeunSpectralTrees.Selection.slopeLog_slit
#print axioms HeunSpectralTrees.Selection.slopeLog_slit

#check HeunSpectralTrees.Selection.tendsto_slopeLog
#print HeunSpectralTrees.Selection.tendsto_slopeLog
#print axioms HeunSpectralTrees.Selection.tendsto_slopeLog

#check HeunSpectralTrees.Selection.barDiff
#print HeunSpectralTrees.Selection.barDiff
#print axioms HeunSpectralTrees.Selection.barDiff

#check HeunSpectralTrees.Selection.barDiff_direction
#print HeunSpectralTrees.Selection.barDiff_direction
#print axioms HeunSpectralTrees.Selection.barDiff_direction

#check HeunSpectralTrees.Selection.slopeLog_barDiff
#print HeunSpectralTrees.Selection.slopeLog_barDiff
#print axioms HeunSpectralTrees.Selection.slopeLog_barDiff

#check HeunSpectralTrees.Selection.slopeLog_barDiff_nonneg
#print HeunSpectralTrees.Selection.slopeLog_barDiff_nonneg
#print axioms HeunSpectralTrees.Selection.slopeLog_barDiff_nonneg

#check HeunSpectralTrees.Selection.IncreasingIn
#print HeunSpectralTrees.Selection.IncreasingIn
#print axioms HeunSpectralTrees.Selection.IncreasingIn

#check HeunSpectralTrees.Selection.smoothAverage
#print HeunSpectralTrees.Selection.smoothAverage
#print axioms HeunSpectralTrees.Selection.smoothAverage

#check HeunSpectralTrees.Selection.smoothAverage_derivative
#print HeunSpectralTrees.Selection.smoothAverage_derivative
#print axioms HeunSpectralTrees.Selection.smoothAverage_derivative

#check HeunSpectralTrees.Selection.smoothAverage_nonneg_direction
#print HeunSpectralTrees.Selection.smoothAverage_nonneg_direction
#print axioms HeunSpectralTrees.Selection.smoothAverage_nonneg_direction

#check HeunSpectralTrees.Finite.High.scale
#print HeunSpectralTrees.Finite.High.scale
#print axioms HeunSpectralTrees.Finite.High.scale

#check HeunSpectralTrees.Finite.High.Interval
#print HeunSpectralTrees.Finite.High.Interval
#print axioms HeunSpectralTrees.Finite.High.Interval

#check HeunSpectralTrees.Finite.High.Interval.point
#print HeunSpectralTrees.Finite.High.Interval.point
#print axioms HeunSpectralTrees.Finite.High.Interval.point

#check HeunSpectralTrees.Finite.High.Interval.ceilDiv
#print HeunSpectralTrees.Finite.High.Interval.ceilDiv
#print axioms HeunSpectralTrees.Finite.High.Interval.ceilDiv

#check HeunSpectralTrees.Finite.High.Interval.rational
#print HeunSpectralTrees.Finite.High.Interval.rational
#print axioms HeunSpectralTrees.Finite.High.Interval.rational

#check HeunSpectralTrees.Finite.High.Interval.add
#print HeunSpectralTrees.Finite.High.Interval.add
#print axioms HeunSpectralTrees.Finite.High.Interval.add

#check HeunSpectralTrees.Finite.High.Interval.sub
#print HeunSpectralTrees.Finite.High.Interval.sub
#print axioms HeunSpectralTrees.Finite.High.Interval.sub

#check HeunSpectralTrees.Finite.High.Interval.mul
#print HeunSpectralTrees.Finite.High.Interval.mul
#print axioms HeunSpectralTrees.Finite.High.Interval.mul

#check HeunSpectralTrees.Finite.High.Interval.quot
#print HeunSpectralTrees.Finite.High.Interval.quot
#print axioms HeunSpectralTrees.Finite.High.Interval.quot

#check HeunSpectralTrees.Finite.High.Interval.square
#print HeunSpectralTrees.Finite.High.Interval.square
#print axioms HeunSpectralTrees.Finite.High.Interval.square

#check HeunSpectralTrees.Finite.High.Interval.top
#print HeunSpectralTrees.Finite.High.Interval.top
#print axioms HeunSpectralTrees.Finite.High.Interval.top

#check HeunSpectralTrees.Finite.High.Interval.bot
#print HeunSpectralTrees.Finite.High.Interval.bot
#print axioms HeunSpectralTrees.Finite.High.Interval.bot

#check HeunSpectralTrees.Finite.High.Interval.meet
#print HeunSpectralTrees.Finite.High.Interval.meet
#print axioms HeunSpectralTrees.Finite.High.Interval.meet

#check HeunSpectralTrees.Finite.High.Interval.unit
#print HeunSpectralTrees.Finite.High.Interval.unit
#print axioms HeunSpectralTrees.Finite.High.Interval.unit

#check HeunSpectralTrees.Finite.High.Interval.mid
#print HeunSpectralTrees.Finite.High.Interval.mid
#print axioms HeunSpectralTrees.Finite.High.Interval.mid

#check HeunSpectralTrees.Finite.High.Interval.width
#print HeunSpectralTrees.Finite.High.Interval.width
#print axioms HeunSpectralTrees.Finite.High.Interval.width

#check HeunSpectralTrees.Finite.High.Interval.lower
#print HeunSpectralTrees.Finite.High.Interval.lower
#print axioms HeunSpectralTrees.Finite.High.Interval.lower

#check HeunSpectralTrees.Finite.High.Interval.upper
#print HeunSpectralTrees.Finite.High.Interval.upper
#print axioms HeunSpectralTrees.Finite.High.Interval.upper

#check HeunSpectralTrees.Finite.High.Box
#print HeunSpectralTrees.Finite.High.Box
#print axioms HeunSpectralTrees.Finite.High.Box

#check HeunSpectralTrees.Finite.High.Box.direction
#print HeunSpectralTrees.Finite.High.Box.direction
#print axioms HeunSpectralTrees.Finite.High.Box.direction

#check HeunSpectralTrees.Finite.High.Box.modify
#print HeunSpectralTrees.Finite.High.Box.modify
#print axioms HeunSpectralTrees.Finite.High.Box.modify

#check HeunSpectralTrees.Finite.High.Box.check
#print HeunSpectralTrees.Finite.High.Box.check
#print axioms HeunSpectralTrees.Finite.High.Box.check

#check HeunSpectralTrees.Finite.High.Strip.boundarySum
#print HeunSpectralTrees.Finite.High.Strip.boundarySum
#print axioms HeunSpectralTrees.Finite.High.Strip.boundarySum

#check HeunSpectralTrees.Finite.High.Strip.one_side
#print HeunSpectralTrees.Finite.High.Strip.one_side
#print axioms HeunSpectralTrees.Finite.High.Strip.one_side

#check HeunSpectralTrees.Finite.High.Strip.split_boundary
#print HeunSpectralTrees.Finite.High.Strip.split_boundary
#print axioms HeunSpectralTrees.Finite.High.Strip.split_boundary

#check HeunSpectralTrees.Finite.High.Strip.across
#print HeunSpectralTrees.Finite.High.Strip.across
#print axioms HeunSpectralTrees.Finite.High.Strip.across

#check HeunSpectralTrees.Finite.High.B
#print HeunSpectralTrees.Finite.High.B
#print axioms HeunSpectralTrees.Finite.High.B

#check HeunSpectralTrees.Finite.High.J
#print HeunSpectralTrees.Finite.High.J
#print axioms HeunSpectralTrees.Finite.High.J

#check HeunSpectralTrees.Finite.High.C
#print HeunSpectralTrees.Finite.High.C
#print axioms HeunSpectralTrees.Finite.High.C

#check HeunSpectralTrees.Finite.High.denom
#print HeunSpectralTrees.Finite.High.denom
#print axioms HeunSpectralTrees.Finite.High.denom

#check HeunSpectralTrees.Finite.High.quad
#print HeunSpectralTrees.Finite.High.quad
#print axioms HeunSpectralTrees.Finite.High.quad

#check HeunSpectralTrees.Finite.High.r₂
#print HeunSpectralTrees.Finite.High.r₂
#print axioms HeunSpectralTrees.Finite.High.r₂

#check HeunSpectralTrees.Finite.High.denom_lower
#print HeunSpectralTrees.Finite.High.denom_lower
#print axioms HeunSpectralTrees.Finite.High.denom_lower

#check HeunSpectralTrees.Finite.High.denom_pos
#print HeunSpectralTrees.Finite.High.denom_pos
#print axioms HeunSpectralTrees.Finite.High.denom_pos

#check HeunSpectralTrees.Finite.High.ratio_bound
#print HeunSpectralTrees.Finite.High.ratio_bound
#print axioms HeunSpectralTrees.Finite.High.ratio_bound

#check HeunSpectralTrees.Finite.High.r₂_strict
#print HeunSpectralTrees.Finite.High.r₂_strict
#print axioms HeunSpectralTrees.Finite.High.r₂_strict

#check HeunSpectralTrees.Finite.High.upper_square
#print HeunSpectralTrees.Finite.High.upper_square
#print axioms HeunSpectralTrees.Finite.High.upper_square

#check HeunSpectralTrees.Finite.High.loss_identity
#print HeunSpectralTrees.Finite.High.loss_identity
#print axioms HeunSpectralTrees.Finite.High.loss_identity

#check HeunSpectralTrees.Finite.High.loss_nonneg
#print HeunSpectralTrees.Finite.High.loss_nonneg
#print axioms HeunSpectralTrees.Finite.High.loss_nonneg

#check HeunSpectralTrees.Finite.High.derivative_ratios
#print HeunSpectralTrees.Finite.High.derivative_ratios
#print axioms HeunSpectralTrees.Finite.High.derivative_ratios

#check HeunSpectralTrees.Finite.High.polynomial
#print HeunSpectralTrees.Finite.High.polynomial
#print axioms HeunSpectralTrees.Finite.High.polynomial

#check HeunSpectralTrees.Finite.High.phiDerivative
#print HeunSpectralTrees.Finite.High.phiDerivative
#print axioms HeunSpectralTrees.Finite.High.phiDerivative

#check HeunSpectralTrees.Finite.High.phi_derivative_ratio
#print HeunSpectralTrees.Finite.High.phi_derivative_ratio
#print axioms HeunSpectralTrees.Finite.High.phi_derivative_ratio

#check HeunSpectralTrees.Finite.High.decay_right
#print HeunSpectralTrees.Finite.High.decay_right
#print axioms HeunSpectralTrees.Finite.High.decay_right

#check HeunSpectralTrees.Finite.High.decay_both
#print HeunSpectralTrees.Finite.High.decay_both
#print axioms HeunSpectralTrees.Finite.High.decay_both

#check HeunSpectralTrees.Finite.High.Strip.H
#print HeunSpectralTrees.Finite.High.Strip.H
#print axioms HeunSpectralTrees.Finite.High.Strip.H

#check HeunSpectralTrees.Finite.High.Strip.slit
#print HeunSpectralTrees.Finite.High.Strip.slit
#print axioms HeunSpectralTrees.Finite.High.Strip.slit

#check HeunSpectralTrees.Finite.High.Strip.enclosed
#print HeunSpectralTrees.Finite.High.Strip.enclosed
#print axioms HeunSpectralTrees.Finite.High.Strip.enclosed

#check HeunSpectralTrees.Finite.High.Strip.open_H
#print HeunSpectralTrees.Finite.High.Strip.open_H
#print axioms HeunSpectralTrees.Finite.High.Strip.open_H

#check HeunSpectralTrees.Finite.High.Strip.open_slit
#print HeunSpectralTrees.Finite.High.Strip.open_slit
#print axioms HeunSpectralTrees.Finite.High.Strip.open_slit

#check HeunSpectralTrees.Finite.High.Strip.slit_subset
#print HeunSpectralTrees.Finite.High.Strip.slit_subset
#print axioms HeunSpectralTrees.Finite.High.Strip.slit_subset

#check HeunSpectralTrees.Finite.High.arc_change
#print HeunSpectralTrees.Finite.High.arc_change
#print axioms HeunSpectralTrees.Finite.High.arc_change

#check HeunSpectralTrees.Finite.High.arc_except
#print HeunSpectralTrees.Finite.High.arc_except
#print axioms HeunSpectralTrees.Finite.High.arc_except

#check HeunSpectralTrees.Finite.High.arc_from_zero
#print HeunSpectralTrees.Finite.High.arc_from_zero
#print axioms HeunSpectralTrees.Finite.High.arc_from_zero

#check HeunSpectralTrees.Finite.High.relative_arc
#print HeunSpectralTrees.Finite.High.relative_arc
#print axioms HeunSpectralTrees.Finite.High.relative_arc

#check HeunSpectralTrees.Finite.High.arc_limit
#print HeunSpectralTrees.Finite.High.arc_limit
#print axioms HeunSpectralTrees.Finite.High.arc_limit

#check HeunSpectralTrees.Finite.High.lipschitz_patch
#print HeunSpectralTrees.Finite.High.lipschitz_patch
#print axioms HeunSpectralTrees.Finite.High.lipschitz_patch

#check HeunSpectralTrees.Finite.High.cos_lower2
#print HeunSpectralTrees.Finite.High.cos_lower2
#print axioms HeunSpectralTrees.Finite.High.cos_lower2

#check HeunSpectralTrees.Finite.High.sin_lower3
#print HeunSpectralTrees.Finite.High.sin_lower3
#print axioms HeunSpectralTrees.Finite.High.sin_lower3

#check HeunSpectralTrees.Finite.High.cos_upper4
#print HeunSpectralTrees.Finite.High.cos_upper4
#print axioms HeunSpectralTrees.Finite.High.cos_upper4

#check HeunSpectralTrees.Finite.High.sin_upper5
#print HeunSpectralTrees.Finite.High.sin_upper5
#print axioms HeunSpectralTrees.Finite.High.sin_upper5

#check HeunSpectralTrees.Finite.High.cos_lower6
#print HeunSpectralTrees.Finite.High.cos_lower6
#print axioms HeunSpectralTrees.Finite.High.cos_lower6

#check HeunSpectralTrees.Finite.High.sin_lower7
#print HeunSpectralTrees.Finite.High.sin_lower7
#print axioms HeunSpectralTrees.Finite.High.sin_lower7

#check HeunSpectralTrees.Finite.High.sincLower
#print HeunSpectralTrees.Finite.High.sincLower
#print axioms HeunSpectralTrees.Finite.High.sincLower

#check HeunSpectralTrees.Finite.High.sinc_lower
#print HeunSpectralTrees.Finite.High.sinc_lower
#print axioms HeunSpectralTrees.Finite.High.sinc_lower

#check HeunSpectralTrees.Finite.Low.Order
#print HeunSpectralTrees.Finite.Low.Order
#print axioms HeunSpectralTrees.Finite.Low.Order

#check HeunSpectralTrees.Finite.Low.Order.Legal
#print HeunSpectralTrees.Finite.Low.Order.Legal
#print axioms HeunSpectralTrees.Finite.Low.Order.Legal

#check HeunSpectralTrees.Finite.Low.orders
#print HeunSpectralTrees.Finite.Low.orders
#print axioms HeunSpectralTrees.Finite.Low.orders

#check HeunSpectralTrees.Finite.Low.mem_orders
#print HeunSpectralTrees.Finite.Low.mem_orders
#print axioms HeunSpectralTrees.Finite.Low.mem_orders

#check HeunSpectralTrees.Finite.Low.Move
#print HeunSpectralTrees.Finite.Low.Move
#print axioms HeunSpectralTrees.Finite.Low.Move

#check HeunSpectralTrees.Finite.Low.moves
#print HeunSpectralTrees.Finite.Low.moves
#print axioms HeunSpectralTrees.Finite.Low.moves

#check HeunSpectralTrees.Finite.Low.Move.Legal
#print HeunSpectralTrees.Finite.Low.Move.Legal
#print axioms HeunSpectralTrees.Finite.Low.Move.Legal

#check HeunSpectralTrees.Finite.Low.mem_moves
#print HeunSpectralTrees.Finite.Low.mem_moves
#print axioms HeunSpectralTrees.Finite.Low.mem_moves

#check HeunSpectralTrees.Finite.Low.Term
#print HeunSpectralTrees.Finite.Low.Term
#print axioms HeunSpectralTrees.Finite.Low.Term

#check HeunSpectralTrees.Finite.Low.Column
#print HeunSpectralTrees.Finite.Low.Column
#print axioms HeunSpectralTrees.Finite.Low.Column

#check HeunSpectralTrees.Finite.Low.Row
#print HeunSpectralTrees.Finite.Low.Row
#print axioms HeunSpectralTrees.Finite.Low.Row

#check HeunSpectralTrees.Finite.Low.collect
#print HeunSpectralTrees.Finite.Low.collect
#print axioms HeunSpectralTrees.Finite.Low.collect

#check HeunSpectralTrees.Finite.Low.radial
#print HeunSpectralTrees.Finite.Low.radial
#print axioms HeunSpectralTrees.Finite.Low.radial

#check HeunSpectralTrees.Finite.Low.shift
#print HeunSpectralTrees.Finite.Low.shift
#print axioms HeunSpectralTrees.Finite.Low.shift

#check HeunSpectralTrees.Finite.Low.adjacent
#print HeunSpectralTrees.Finite.Low.adjacent
#print axioms HeunSpectralTrees.Finite.Low.adjacent

#check HeunSpectralTrees.Finite.Low.act
#print HeunSpectralTrees.Finite.Low.act
#print axioms HeunSpectralTrees.Finite.Low.act

#check HeunSpectralTrees.Finite.Low.RootPair
#print HeunSpectralTrees.Finite.Low.RootPair
#print axioms HeunSpectralTrees.Finite.Low.RootPair

#check HeunSpectralTrees.Finite.Low.add
#print HeunSpectralTrees.Finite.Low.add
#print axioms HeunSpectralTrees.Finite.Low.add

#check HeunSpectralTrees.Finite.Low.mul
#print HeunSpectralTrees.Finite.Low.mul
#print axioms HeunSpectralTrees.Finite.Low.mul

#check HeunSpectralTrees.Finite.Low.sine
#print HeunSpectralTrees.Finite.Low.sine
#print axioms HeunSpectralTrees.Finite.Low.sine

#check HeunSpectralTrees.Finite.Low.atom
#print HeunSpectralTrees.Finite.Low.atom
#print axioms HeunSpectralTrees.Finite.Low.atom

#check HeunSpectralTrees.Finite.Low.cross
#print HeunSpectralTrees.Finite.Low.cross
#print axioms HeunSpectralTrees.Finite.Low.cross

#check HeunSpectralTrees.Finite.Low.H
#print HeunSpectralTrees.Finite.Low.H
#print axioms HeunSpectralTrees.Finite.Low.H

#check HeunSpectralTrees.Finite.Low.sign
#print HeunSpectralTrees.Finite.Low.sign
#print axioms HeunSpectralTrees.Finite.Low.sign

#check HeunSpectralTrees.Finite.Low.signs
#print HeunSpectralTrees.Finite.Low.signs
#print axioms HeunSpectralTrees.Finite.Low.signs

#check HeunSpectralTrees.Finite.Low.forms
#print HeunSpectralTrees.Finite.Low.forms
#print axioms HeunSpectralTrees.Finite.Low.forms

#check HeunSpectralTrees.Finite.Low.Report
#print HeunSpectralTrees.Finite.Low.Report
#print axioms HeunSpectralTrees.Finite.Low.Report

#check HeunSpectralTrees.Finite.Low.sumReports
#print HeunSpectralTrees.Finite.Low.sumReports
#print axioms HeunSpectralTrees.Finite.Low.sumReports

#check HeunSpectralTrees.Finite.Low.report
#print HeunSpectralTrees.Finite.Low.report
#print axioms HeunSpectralTrees.Finite.Low.report

#check HeunSpectralTrees.Finite.Low.empty
#print HeunSpectralTrees.Finite.Low.empty
#print axioms HeunSpectralTrees.Finite.Low.empty

#check HeunSpectralTrees.Finite.Low.checkForms
#print HeunSpectralTrees.Finite.Low.checkForms
#print axioms HeunSpectralTrees.Finite.Low.checkForms

#check HeunSpectralTrees.Finite.Low.audit
#print HeunSpectralTrees.Finite.Low.audit
#print axioms HeunSpectralTrees.Finite.Low.audit

#check HeunSpectralTrees.Finite.Low.SameDirection
#print HeunSpectralTrees.Finite.Low.SameDirection
#print axioms HeunSpectralTrees.Finite.Low.SameDirection

#check HeunSpectralTrees.Finite.Low.direction_iff
#print HeunSpectralTrees.Finite.Low.direction_iff
#print axioms HeunSpectralTrees.Finite.Low.direction_iff

#check HeunSpectralTrees.Finite.Low.finite_contacts_pair
#print HeunSpectralTrees.Finite.Low.finite_contacts_pair
#print axioms HeunSpectralTrees.Finite.Low.finite_contacts_pair

#check HeunSpectralTrees.Finite.Low.finite_contacts
#print HeunSpectralTrees.Finite.Low.finite_contacts
#print axioms HeunSpectralTrees.Finite.Low.finite_contacts

#check HeunSpectralTrees.Finite.Low.QuadraticDecay
#print HeunSpectralTrees.Finite.Low.QuadraticDecay
#print axioms HeunSpectralTrees.Finite.Low.QuadraticDecay

#check HeunSpectralTrees.Finite.Low.rectangle_top
#print HeunSpectralTrees.Finite.Low.rectangle_top
#print axioms HeunSpectralTrees.Finite.Low.rectangle_top

#check HeunSpectralTrees.Finite.Low.horizontal_zero
#print HeunSpectralTrees.Finite.Low.horizontal_zero
#print axioms HeunSpectralTrees.Finite.Low.horizontal_zero

#check HeunSpectralTrees.Finite.Low.singular_factor
#print HeunSpectralTrees.Finite.Low.singular_factor
#print axioms HeunSpectralTrees.Finite.Low.singular_factor

#check HeunSpectralTrees.Finite.Low.continuous_away
#print HeunSpectralTrees.Finite.Low.continuous_away
#print axioms HeunSpectralTrees.Finite.Low.continuous_away

#check HeunSpectralTrees.Finite.Low.singular_product
#print HeunSpectralTrees.Finite.Low.singular_product
#print axioms HeunSpectralTrees.Finite.Low.singular_product

#check HeunSpectralTrees.Finite.Model.exponent
#print HeunSpectralTrees.Finite.Model.exponent
#print axioms HeunSpectralTrees.Finite.Model.exponent

#check HeunSpectralTrees.Finite.Model.exponent_pos
#print HeunSpectralTrees.Finite.Model.exponent_pos
#print axioms HeunSpectralTrees.Finite.Model.exponent_pos

#check HeunSpectralTrees.Finite.Model.aperture
#print HeunSpectralTrees.Finite.Model.aperture
#print axioms HeunSpectralTrees.Finite.Model.aperture

#check HeunSpectralTrees.Finite.Model.arg_pos
#print HeunSpectralTrees.Finite.Model.arg_pos
#print axioms HeunSpectralTrees.Finite.Model.arg_pos

#check HeunSpectralTrees.Finite.Model.mul_height
#print HeunSpectralTrees.Finite.Model.mul_height
#print axioms HeunSpectralTrees.Finite.Model.mul_height

#check HeunSpectralTrees.Finite.Model.cone_iff
#print HeunSpectralTrees.Finite.Model.cone_iff
#print axioms HeunSpectralTrees.Finite.Model.cone_iff

#check HeunSpectralTrees.Finite.Model.cone_lt
#print HeunSpectralTrees.Finite.Model.cone_lt
#print axioms HeunSpectralTrees.Finite.Model.cone_lt

#check HeunSpectralTrees.Finite.Model.real_power_arg
#print HeunSpectralTrees.Finite.Model.real_power_arg
#print axioms HeunSpectralTrees.Finite.Model.real_power_arg

#check HeunSpectralTrees.Finite.Model.real_power_inv
#print HeunSpectralTrees.Finite.Model.real_power_inv
#print axioms HeunSpectralTrees.Finite.Model.real_power_inv

#check HeunSpectralTrees.Finite.cyclic_next
#print HeunSpectralTrees.Finite.cyclic_next
#print axioms HeunSpectralTrees.Finite.cyclic_next

#check HeunSpectralTrees.Finite.factor_cross
#print HeunSpectralTrees.Finite.factor_cross
#print axioms HeunSpectralTrees.Finite.factor_cross

#check HeunSpectralTrees.Finite.factor_orientation
#print HeunSpectralTrees.Finite.factor_orientation
#print axioms HeunSpectralTrees.Finite.factor_orientation

#check HeunSpectralTrees.Finite.seam_adjacent
#print HeunSpectralTrees.Finite.seam_adjacent
#print axioms HeunSpectralTrees.Finite.seam_adjacent

#check HeunSpectralTrees.Finite.Low.forward
#print HeunSpectralTrees.Finite.Low.forward
#print axioms HeunSpectralTrees.Finite.Low.forward

#check HeunSpectralTrees.Finite.Low.backward
#print HeunSpectralTrees.Finite.Low.backward
#print axioms HeunSpectralTrees.Finite.Low.backward

#check HeunSpectralTrees.Finite.Low.exchange_sum
#print HeunSpectralTrees.Finite.Low.exchange_sum
#print axioms HeunSpectralTrees.Finite.Low.exchange_sum

#check HeunSpectralTrees.Finite.Low.inverse_exchange
#print HeunSpectralTrees.Finite.Low.inverse_exchange
#print axioms HeunSpectralTrees.Finite.Low.inverse_exchange

#check HeunSpectralTrees.Finite.Low.exchange_area
#print HeunSpectralTrees.Finite.Low.exchange_area
#print axioms HeunSpectralTrees.Finite.Low.exchange_area

#check HeunSpectralTrees.Phase.tent
#print HeunSpectralTrees.Phase.tent
#print axioms HeunSpectralTrees.Phase.tent

#check HeunSpectralTrees.Phase.Slopes
#print HeunSpectralTrees.Phase.Slopes
#print axioms HeunSpectralTrees.Phase.Slopes

#check HeunSpectralTrees.Phase.arcMean
#print HeunSpectralTrees.Phase.arcMean
#print axioms HeunSpectralTrees.Phase.arcMean

#check HeunSpectralTrees.Phase.arc_sub
#print HeunSpectralTrees.Phase.arc_sub
#print axioms HeunSpectralTrees.Phase.arc_sub

#check HeunSpectralTrees.Phase.arc_abs_sub
#print HeunSpectralTrees.Phase.arc_abs_sub
#print axioms HeunSpectralTrees.Phase.arc_abs_sub

#check HeunSpectralTrees.Phase.arc_scale
#print HeunSpectralTrees.Phase.arc_scale
#print axioms HeunSpectralTrees.Phase.arc_scale

#check HeunSpectralTrees.Phase.arc_mean
#print HeunSpectralTrees.Phase.arc_mean
#print axioms HeunSpectralTrees.Phase.arc_mean

#check HeunSpectralTrees.Phase.arc
#print HeunSpectralTrees.Phase.arc
#print axioms HeunSpectralTrees.Phase.arc

#check HeunSpectralTrees.Phase.pointwise
#print HeunSpectralTrees.Phase.pointwise
#print axioms HeunSpectralTrees.Phase.pointwise

#check HeunSpectralTrees.Phase.propagate
#print HeunSpectralTrees.Phase.propagate
#print axioms HeunSpectralTrees.Phase.propagate

#check HeunSpectralTrees.Phase.cos4
#print HeunSpectralTrees.Phase.cos4
#print axioms HeunSpectralTrees.Phase.cos4

#check HeunSpectralTrees.Phase.sin5
#print HeunSpectralTrees.Phase.sin5
#print axioms HeunSpectralTrees.Phase.sin5

#check HeunSpectralTrees.Phase.cos6
#print HeunSpectralTrees.Phase.cos6
#print axioms HeunSpectralTrees.Phase.cos6

#check HeunSpectralTrees.Phase.sin7
#print HeunSpectralTrees.Phase.sin7
#print axioms HeunSpectralTrees.Phase.sin7

#check HeunSpectralTrees.Phase.cos8
#print HeunSpectralTrees.Phase.cos8
#print axioms HeunSpectralTrees.Phase.cos8

#check HeunSpectralTrees.Phase.sin9
#print HeunSpectralTrees.Phase.sin9
#print axioms HeunSpectralTrees.Phase.sin9

#check HeunSpectralTrees.Phase.cos10
#print HeunSpectralTrees.Phase.cos10
#print axioms HeunSpectralTrees.Phase.cos10

#check HeunSpectralTrees.Phase.sin11
#print HeunSpectralTrees.Phase.sin11
#print axioms HeunSpectralTrees.Phase.sin11

#check HeunSpectralTrees.Phase.diskPolynomial
#print HeunSpectralTrees.Phase.diskPolynomial
#print axioms HeunSpectralTrees.Phase.diskPolynomial

#check HeunSpectralTrees.Phase.diskTrig
#print HeunSpectralTrees.Phase.diskTrig
#print axioms HeunSpectralTrees.Phase.diskTrig

#check HeunSpectralTrees.LowRadial.axisField
#print HeunSpectralTrees.LowRadial.axisField
#print axioms HeunSpectralTrees.LowRadial.axisField

#check HeunSpectralTrees.LowRadial.chart_compact
#print HeunSpectralTrees.LowRadial.chart_compact
#print axioms HeunSpectralTrees.LowRadial.chart_compact

#check HeunSpectralTrees.LowRadial.controlBound
#print HeunSpectralTrees.LowRadial.controlBound
#print axioms HeunSpectralTrees.LowRadial.controlBound

#check HeunSpectralTrees.LowRadial.chart_growth
#print HeunSpectralTrees.LowRadial.chart_growth
#print axioms HeunSpectralTrees.LowRadial.chart_growth

#check HeunSpectralTrees.LowRadial.chart_control
#print HeunSpectralTrees.LowRadial.chart_control
#print axioms HeunSpectralTrees.LowRadial.chart_control

#check HeunSpectralTrees.LowRadial.sectionDerivative
#print HeunSpectralTrees.LowRadial.sectionDerivative
#print axioms HeunSpectralTrees.LowRadial.sectionDerivative

#check HeunSpectralTrees.LowRadial.section_deriv
#print HeunSpectralTrees.LowRadial.section_deriv
#print axioms HeunSpectralTrees.LowRadial.section_deriv

#check HeunSpectralTrees.LowRadial.sections_continuous
#print HeunSpectralTrees.LowRadial.sections_continuous
#print axioms HeunSpectralTrees.LowRadial.sections_continuous

#check HeunSpectralTrees.LowRadial.integral_weighted
#print HeunSpectralTrees.LowRadial.integral_weighted
#print axioms HeunSpectralTrees.LowRadial.integral_weighted

#check HeunSpectralTrees.LowRadial.powerKernel
#print HeunSpectralTrees.LowRadial.powerKernel
#print axioms HeunSpectralTrees.LowRadial.powerKernel

#check HeunSpectralTrees.LowRadial.kernel_left
#print HeunSpectralTrees.LowRadial.kernel_left
#print axioms HeunSpectralTrees.LowRadial.kernel_left

#check HeunSpectralTrees.LowRadial.kernel_right
#print HeunSpectralTrees.LowRadial.kernel_right
#print axioms HeunSpectralTrees.LowRadial.kernel_right

#check HeunSpectralTrees.LowRadial.split_kernel
#print HeunSpectralTrees.LowRadial.split_kernel
#print axioms HeunSpectralTrees.LowRadial.split_kernel

#check HeunSpectralTrees.LowRadial.kernel_integrable
#print HeunSpectralTrees.LowRadial.kernel_integrable
#print axioms HeunSpectralTrees.LowRadial.kernel_integrable

#check HeunSpectralTrees.LowRadial.kernel_integral
#print HeunSpectralTrees.LowRadial.kernel_integral
#print axioms HeunSpectralTrees.LowRadial.kernel_integral

#check HeunSpectralTrees.LowRadial.kernel_continuous
#print HeunSpectralTrees.LowRadial.kernel_continuous
#print axioms HeunSpectralTrees.LowRadial.kernel_continuous

#check HeunSpectralTrees.LowRadial.continuous_of_real_probes
#print HeunSpectralTrees.LowRadial.continuous_of_real_probes
#print axioms HeunSpectralTrees.LowRadial.continuous_of_real_probes

#check HeunSpectralTrees.LowRadial.strip
#print HeunSpectralTrees.LowRadial.strip
#print axioms HeunSpectralTrees.LowRadial.strip

#check HeunSpectralTrees.LowRadial.edge
#print HeunSpectralTrees.LowRadial.edge
#print axioms HeunSpectralTrees.LowRadial.edge

#check HeunSpectralTrees.LowRadial.above
#print HeunSpectralTrees.LowRadial.above
#print axioms HeunSpectralTrees.LowRadial.above

#check HeunSpectralTrees.LowRadial.strip_open
#print HeunSpectralTrees.LowRadial.strip_open
#print axioms HeunSpectralTrees.LowRadial.strip_open

#check HeunSpectralTrees.LowRadial.strip_connected
#print HeunSpectralTrees.LowRadial.strip_connected
#print axioms HeunSpectralTrees.LowRadial.strip_connected

#check HeunSpectralTrees.LowRadial.min_constant
#print HeunSpectralTrees.LowRadial.min_constant
#print axioms HeunSpectralTrees.LowRadial.min_constant

#check HeunSpectralTrees.LowRadial.edge_left
#print HeunSpectralTrees.LowRadial.edge_left
#print axioms HeunSpectralTrees.LowRadial.edge_left

#check HeunSpectralTrees.LowRadial.support_tangent
#print HeunSpectralTrees.LowRadial.support_tangent
#print axioms HeunSpectralTrees.LowRadial.support_tangent

#check HeunSpectralTrees.LowRadial.normal_quadratic
#print HeunSpectralTrees.LowRadial.normal_quadratic
#print axioms HeunSpectralTrees.LowRadial.normal_quadratic

#check HeunSpectralTrees.LowRadial.variable_bound
#print HeunSpectralTrees.LowRadial.variable_bound
#print axioms HeunSpectralTrees.LowRadial.variable_bound

#check HeunSpectralTrees.Spatial.lin
#print HeunSpectralTrees.Spatial.lin
#print axioms HeunSpectralTrees.Spatial.lin

#check HeunSpectralTrees.Spatial.quad
#print HeunSpectralTrees.Spatial.quad
#print axioms HeunSpectralTrees.Spatial.quad

#check HeunSpectralTrees.Spatial.cube
#print HeunSpectralTrees.Spatial.cube
#print axioms HeunSpectralTrees.Spatial.cube

#check HeunSpectralTrees.Spatial.quart
#print HeunSpectralTrees.Spatial.quart
#print axioms HeunSpectralTrees.Spatial.quart

#check HeunSpectralTrees.Spatial.cube_mono
#print HeunSpectralTrees.Spatial.cube_mono
#print axioms HeunSpectralTrees.Spatial.cube_mono

#check HeunSpectralTrees.Spatial.quart_mono
#print HeunSpectralTrees.Spatial.quart_mono
#print axioms HeunSpectralTrees.Spatial.quart_mono

#check HeunSpectralTrees.Spatial.quad_mul_quad
#print HeunSpectralTrees.Spatial.quad_mul_quad
#print axioms HeunSpectralTrees.Spatial.quad_mul_quad

#check HeunSpectralTrees.Spatial.lin_mul_cube
#print HeunSpectralTrees.Spatial.lin_mul_cube
#print axioms HeunSpectralTrees.Spatial.lin_mul_cube

#check HeunSpectralTrees.Spatial.scale_cube
#print HeunSpectralTrees.Spatial.scale_cube
#print axioms HeunSpectralTrees.Spatial.scale_cube

#check HeunSpectralTrees.Spatial.add_cube
#print HeunSpectralTrees.Spatial.add_cube
#print axioms HeunSpectralTrees.Spatial.add_cube

#check HeunSpectralTrees.Spatial.lin_cube
#print HeunSpectralTrees.Spatial.lin_cube
#print axioms HeunSpectralTrees.Spatial.lin_cube

#check HeunSpectralTrees.Spatial.lin_sq_cube
#print HeunSpectralTrees.Spatial.lin_sq_cube
#print axioms HeunSpectralTrees.Spatial.lin_sq_cube

#check HeunSpectralTrees.Spatial.cube_quart
#print HeunSpectralTrees.Spatial.cube_quart
#print axioms HeunSpectralTrees.Spatial.cube_quart

#check HeunSpectralTrees.Spatial.lin_quart
#print HeunSpectralTrees.Spatial.lin_quart
#print axioms HeunSpectralTrees.Spatial.lin_quart

#check HeunSpectralTrees.Spatial.lin_sub
#print HeunSpectralTrees.Spatial.lin_sub
#print axioms HeunSpectralTrees.Spatial.lin_sub

#check HeunSpectralTrees.Spatial.Circle.Regular
#print HeunSpectralTrees.Spatial.Circle.Regular
#print axioms HeunSpectralTrees.Spatial.Circle.Regular

#check HeunSpectralTrees.Spatial.Circle.coeff
#print HeunSpectralTrees.Spatial.Circle.coeff
#print axioms HeunSpectralTrees.Spatial.Circle.coeff

#check HeunSpectralTrees.Spatial.Poly.val
#print HeunSpectralTrees.Spatial.Poly.val
#print axioms HeunSpectralTrees.Spatial.Poly.val

#check HeunSpectralTrees.Spatial.Poly.slope
#print HeunSpectralTrees.Spatial.Poly.slope
#print axioms HeunSpectralTrees.Spatial.Poly.slope

#check HeunSpectralTrees.Spatial.Poly.val_deriv
#print HeunSpectralTrees.Spatial.Poly.val_deriv
#print axioms HeunSpectralTrees.Spatial.Poly.val_deriv

#check HeunSpectralTrees.Spatial.Poly.offset
#print HeunSpectralTrees.Spatial.Poly.offset
#print axioms HeunSpectralTrees.Spatial.Poly.offset

#check HeunSpectralTrees.Spatial.Poly.byLinear
#print HeunSpectralTrees.Spatial.Poly.byLinear
#print axioms HeunSpectralTrees.Spatial.Poly.byLinear

#check HeunSpectralTrees.Spatial.Poly.rebase
#print HeunSpectralTrees.Spatial.Poly.rebase
#print axioms HeunSpectralTrees.Spatial.Poly.rebase

#check HeunSpectralTrees.Spatial.Poly.low
#print HeunSpectralTrees.Spatial.Poly.low
#print axioms HeunSpectralTrees.Spatial.Poly.low

#check HeunSpectralTrees.Spatial.Poly.scan
#print HeunSpectralTrees.Spatial.Poly.scan
#print axioms HeunSpectralTrees.Spatial.Poly.scan

#check HeunSpectralTrees.Spatial.Poly.val_offset
#print HeunSpectralTrees.Spatial.Poly.val_offset
#print axioms HeunSpectralTrees.Spatial.Poly.val_offset

#check HeunSpectralTrees.Spatial.Poly.val_byLinear
#print HeunSpectralTrees.Spatial.Poly.val_byLinear
#print axioms HeunSpectralTrees.Spatial.Poly.val_byLinear

#check HeunSpectralTrees.Spatial.Poly.val_rebase
#print HeunSpectralTrees.Spatial.Poly.val_rebase
#print axioms HeunSpectralTrees.Spatial.Poly.val_rebase

#check HeunSpectralTrees.Spatial.Poly.val_low
#print HeunSpectralTrees.Spatial.Poly.val_low
#print axioms HeunSpectralTrees.Spatial.Poly.val_low

#check HeunSpectralTrees.Spatial.Poly.scan_cell
#print HeunSpectralTrees.Spatial.Poly.scan_cell
#print axioms HeunSpectralTrees.Spatial.Poly.scan_cell

#check HeunSpectralTrees.Spatial.Poly.scan_sound
#print HeunSpectralTrees.Spatial.Poly.scan_sound
#print axioms HeunSpectralTrees.Spatial.Poly.scan_sound

#check HeunSpectralTrees.Spatial.log_remainder
#print HeunSpectralTrees.Spatial.log_remainder
#print axioms HeunSpectralTrees.Spatial.log_remainder

#check HeunSpectralTrees.Spatial.logTerm
#print HeunSpectralTrees.Spatial.logTerm
#print axioms HeunSpectralTrees.Spatial.logTerm

#check HeunSpectralTrees.Spatial.logSum
#print HeunSpectralTrees.Spatial.logSum
#print axioms HeunSpectralTrees.Spatial.logSum

#check HeunSpectralTrees.Spatial.logBase
#print HeunSpectralTrees.Spatial.logBase
#print axioms HeunSpectralTrees.Spatial.logBase

#check HeunSpectralTrees.Spatial.lossPrim
#print HeunSpectralTrees.Spatial.lossPrim
#print axioms HeunSpectralTrees.Spatial.lossPrim

#check HeunSpectralTrees.Spatial.lossSlope
#print HeunSpectralTrees.Spatial.lossSlope
#print axioms HeunSpectralTrees.Spatial.lossSlope

#check HeunSpectralTrees.Spatial.logTerm_deriv
#print HeunSpectralTrees.Spatial.logTerm_deriv
#print axioms HeunSpectralTrees.Spatial.logTerm_deriv

#check HeunSpectralTrees.Spatial.logSum_deriv
#print HeunSpectralTrees.Spatial.logSum_deriv
#print axioms HeunSpectralTrees.Spatial.logSum_deriv

#check HeunSpectralTrees.Spatial.lossPrim_deriv
#print HeunSpectralTrees.Spatial.lossPrim_deriv
#print axioms HeunSpectralTrees.Spatial.lossPrim_deriv

#check HeunSpectralTrees.Spatial.lossSlope_lower
#print HeunSpectralTrees.Spatial.lossSlope_lower
#print axioms HeunSpectralTrees.Spatial.lossSlope_lower

#check HeunSpectralTrees.Spatial.logTerm_bounds
#print HeunSpectralTrees.Spatial.logTerm_bounds
#print axioms HeunSpectralTrees.Spatial.logTerm_bounds

#check HeunSpectralTrees.Spatial.logSum_bounds
#print HeunSpectralTrees.Spatial.logSum_bounds
#print axioms HeunSpectralTrees.Spatial.logSum_bounds

#check HeunSpectralTrees.Spatial.lossPrim_bounds
#print HeunSpectralTrees.Spatial.lossPrim_bounds
#print axioms HeunSpectralTrees.Spatial.lossPrim_bounds

#check HeunSpectralTrees.Spatial.pair
#print HeunSpectralTrees.Spatial.pair
#print axioms HeunSpectralTrees.Spatial.pair

#check HeunSpectralTrees.Spatial.pairBound
#print HeunSpectralTrees.Spatial.pairBound
#print axioms HeunSpectralTrees.Spatial.pairBound

#check HeunSpectralTrees.Spatial.pair_swap
#print HeunSpectralTrees.Spatial.pair_swap
#print axioms HeunSpectralTrees.Spatial.pair_swap

#check HeunSpectralTrees.Spatial.pair_ordered
#print HeunSpectralTrees.Spatial.pair_ordered
#print axioms HeunSpectralTrees.Spatial.pair_ordered

#check HeunSpectralTrees.Spatial.pair_le
#print HeunSpectralTrees.Spatial.pair_le
#print axioms HeunSpectralTrees.Spatial.pair_le

#check HeunSpectralTrees.Spatial.norm_le
#print HeunSpectralTrees.Spatial.norm_le
#print axioms HeunSpectralTrees.Spatial.norm_le

#check HeunSpectralTrees.Spatial.core
#print HeunSpectralTrees.Spatial.core
#print axioms HeunSpectralTrees.Spatial.core

#check HeunSpectralTrees.Spatial.core_swap
#print HeunSpectralTrees.Spatial.core_swap
#print axioms HeunSpectralTrees.Spatial.core_swap

#check HeunSpectralTrees.Spatial.core_increase
#print HeunSpectralTrees.Spatial.core_increase
#print axioms HeunSpectralTrees.Spatial.core_increase

#check HeunSpectralTrees.Spatial.pair_shift_ordered
#print HeunSpectralTrees.Spatial.pair_shift_ordered
#print axioms HeunSpectralTrees.Spatial.pair_shift_ordered

#check HeunSpectralTrees.Spatial.pair_shift
#print HeunSpectralTrees.Spatial.pair_shift
#print axioms HeunSpectralTrees.Spatial.pair_shift

#check HeunSpectralTrees.Spatial.cutoff_identity
#print HeunSpectralTrees.Spatial.cutoff_identity
#print axioms HeunSpectralTrees.Spatial.cutoff_identity

#check HeunSpectralTrees.Spatial.prefix_fubini
#print HeunSpectralTrees.Spatial.prefix_fubini
#print axioms HeunSpectralTrees.Spatial.prefix_fubini

#check HeunSpectralTrees.Spatial.IsTail
#print HeunSpectralTrees.Spatial.IsTail
#print axioms HeunSpectralTrees.Spatial.IsTail

#check HeunSpectralTrees.Spatial.IsTail.test
#print HeunSpectralTrees.Spatial.IsTail.test
#print axioms HeunSpectralTrees.Spatial.IsTail.test

#check HeunSpectralTrees.Spatial.Bounded
#print HeunSpectralTrees.Spatial.Bounded
#print axioms HeunSpectralTrees.Spatial.Bounded

#check HeunSpectralTrees.Spatial.Bounded.const
#print HeunSpectralTrees.Spatial.Bounded.const
#print axioms HeunSpectralTrees.Spatial.Bounded.const

#check HeunSpectralTrees.Spatial.Bounded.mul
#print HeunSpectralTrees.Spatial.Bounded.mul
#print axioms HeunSpectralTrees.Spatial.Bounded.mul

#check HeunSpectralTrees.Spatial.Bounded.add
#print HeunSpectralTrees.Spatial.Bounded.add
#print axioms HeunSpectralTrees.Spatial.Bounded.add

#check HeunSpectralTrees.Spatial.Bounded.integral
#print HeunSpectralTrees.Spatial.Bounded.integral
#print axioms HeunSpectralTrees.Spatial.Bounded.integral

#check HeunSpectralTrees.Spatial.spike
#print HeunSpectralTrees.Spatial.spike
#print axioms HeunSpectralTrees.Spatial.spike

#check HeunSpectralTrees.Spatial.spike_bounded
#print HeunSpectralTrees.Spatial.spike_bounded
#print axioms HeunSpectralTrees.Spatial.spike_bounded

#check HeunSpectralTrees.Spatial.spike_integral
#print HeunSpectralTrees.Spatial.spike_integral
#print axioms HeunSpectralTrees.Spatial.spike_integral

#check HeunSpectralTrees.Spatial.rowPrice
#print HeunSpectralTrees.Spatial.rowPrice
#print axioms HeunSpectralTrees.Spatial.rowPrice

#check HeunSpectralTrees.Spatial.coeff
#print HeunSpectralTrees.Spatial.coeff
#print axioms HeunSpectralTrees.Spatial.coeff

#check HeunSpectralTrees.Spatial.coeff_pos
#print HeunSpectralTrees.Spatial.coeff_pos
#print axioms HeunSpectralTrees.Spatial.coeff_pos

#check HeunSpectralTrees.Spatial.coeff_sum
#print HeunSpectralTrees.Spatial.coeff_sum
#print axioms HeunSpectralTrees.Spatial.coeff_sum

#check HeunSpectralTrees.Spatial.gen
#print HeunSpectralTrees.Spatial.gen
#print axioms HeunSpectralTrees.Spatial.gen

#check HeunSpectralTrees.Spatial.gen_major
#print HeunSpectralTrees.Spatial.gen_major
#print axioms HeunSpectralTrees.Spatial.gen_major

#check HeunSpectralTrees.Spatial.gen_sum
#print HeunSpectralTrees.Spatial.gen_sum
#print axioms HeunSpectralTrees.Spatial.gen_sum

#check HeunSpectralTrees.Spatial.gen_inner
#print HeunSpectralTrees.Spatial.gen_inner
#print axioms HeunSpectralTrees.Spatial.gen_inner

#check HeunSpectralTrees.Spatial.gen_closed
#print HeunSpectralTrees.Spatial.gen_closed
#print axioms HeunSpectralTrees.Spatial.gen_closed

#check HeunSpectralTrees.LowContact.turn
#print HeunSpectralTrees.LowContact.turn
#print axioms HeunSpectralTrees.LowContact.turn

#check HeunSpectralTrees.LowContact.delta
#print HeunSpectralTrees.LowContact.delta
#print axioms HeunSpectralTrees.LowContact.delta

#check HeunSpectralTrees.LowContact.δ
#print HeunSpectralTrees.LowContact.δ
#print axioms HeunSpectralTrees.LowContact.δ

#check HeunSpectralTrees.LowContact.turn_ne
#print HeunSpectralTrees.LowContact.turn_ne
#print axioms HeunSpectralTrees.LowContact.turn_ne

#check HeunSpectralTrees.LowContact.turn_zero
#print HeunSpectralTrees.LowContact.turn_zero
#print axioms HeunSpectralTrees.LowContact.turn_zero

#check HeunSpectralTrees.LowContact.turn_one
#print HeunSpectralTrees.LowContact.turn_one
#print axioms HeunSpectralTrees.LowContact.turn_one

#check HeunSpectralTrees.LowContact.turn_add
#print HeunSpectralTrees.LowContact.turn_add
#print axioms HeunSpectralTrees.LowContact.turn_add

#check HeunSpectralTrees.LowContact.turn_neg
#print HeunSpectralTrees.LowContact.turn_neg
#print axioms HeunSpectralTrees.LowContact.turn_neg

#check HeunSpectralTrees.LowContact.turn_arg
#print HeunSpectralTrees.LowContact.turn_arg
#print axioms HeunSpectralTrees.LowContact.turn_arg

#check HeunSpectralTrees.LowContact.turn_im
#print HeunSpectralTrees.LowContact.turn_im
#print axioms HeunSpectralTrees.LowContact.turn_im

#check HeunSpectralTrees.LowContact.ne_im
#print HeunSpectralTrees.LowContact.ne_im
#print axioms HeunSpectralTrees.LowContact.ne_im

#check HeunSpectralTrees.LowContact.arg_compare
#print HeunSpectralTrees.LowContact.arg_compare
#print axioms HeunSpectralTrees.LowContact.arg_compare

#check HeunSpectralTrees.LowContact.delta_nonneg
#print HeunSpectralTrees.LowContact.delta_nonneg
#print axioms HeunSpectralTrees.LowContact.delta_nonneg

#check HeunSpectralTrees.LowContact.delta_end_pos
#print HeunSpectralTrees.LowContact.delta_end_pos
#print axioms HeunSpectralTrees.LowContact.delta_end_pos

#check HeunSpectralTrees.LowContact.delta_end_neg
#print HeunSpectralTrees.LowContact.delta_end_neg
#print axioms HeunSpectralTrees.LowContact.delta_end_neg

#check HeunSpectralTrees.LowContact.delta_conj
#print HeunSpectralTrees.LowContact.delta_conj
#print axioms HeunSpectralTrees.LowContact.delta_conj

#check HeunSpectralTrees.LowContact.delta_inc
#print HeunSpectralTrees.LowContact.delta_inc
#print axioms HeunSpectralTrees.LowContact.delta_inc

#check HeunSpectralTrees.LowContact.delta_zero
#print HeunSpectralTrees.LowContact.delta_zero
#print axioms HeunSpectralTrees.LowContact.delta_zero

#check HeunSpectralTrees.LowContact.delta_dec
#print HeunSpectralTrees.LowContact.delta_dec
#print axioms HeunSpectralTrees.LowContact.delta_dec

#check HeunSpectralTrees.LowContact.delta_opp
#print HeunSpectralTrees.LowContact.delta_opp
#print axioms HeunSpectralTrees.LowContact.delta_opp

#check HeunSpectralTrees.LowContact.delta_on_real
#print HeunSpectralTrees.LowContact.delta_on_real
#print axioms HeunSpectralTrees.LowContact.delta_on_real

#check HeunSpectralTrees.LowContact.side
#print HeunSpectralTrees.LowContact.side
#print axioms HeunSpectralTrees.LowContact.side

#check HeunSpectralTrees.LowContact.inside
#print HeunSpectralTrees.LowContact.inside
#print axioms HeunSpectralTrees.LowContact.inside

#check HeunSpectralTrees.LowContact.side_mem
#print HeunSpectralTrees.LowContact.side_mem
#print axioms HeunSpectralTrees.LowContact.side_mem

#check HeunSpectralTrees.LowContact.inside_mem
#print HeunSpectralTrees.LowContact.inside_mem
#print axioms HeunSpectralTrees.LowContact.inside_mem

#check HeunSpectralTrees.LowContact.distance_lower
#print HeunSpectralTrees.LowContact.distance_lower
#print axioms HeunSpectralTrees.LowContact.distance_lower

#check HeunSpectralTrees.LowContact.distance_ratio
#print HeunSpectralTrees.LowContact.distance_ratio
#print axioms HeunSpectralTrees.LowContact.distance_ratio

#check HeunSpectralTrees.LowContact.side_inset
#print HeunSpectralTrees.LowContact.side_inset
#print axioms HeunSpectralTrees.LowContact.side_inset

#check HeunSpectralTrees.LowContact.Motion.selectRoot
#print HeunSpectralTrees.LowContact.Motion.selectRoot
#print axioms HeunSpectralTrees.LowContact.Motion.selectRoot

#check HeunSpectralTrees.LowContact.Motion.select_pow
#print HeunSpectralTrees.LowContact.Motion.select_pow
#print axioms HeunSpectralTrees.LowContact.Motion.select_pow

#check HeunSpectralTrees.LowContact.Motion.select_near
#print HeunSpectralTrees.LowContact.Motion.select_near
#print axioms HeunSpectralTrees.LowContact.Motion.select_near

#check HeunSpectralTrees.LowContact.Motion.select_self
#print HeunSpectralTrees.LowContact.Motion.select_self
#print axioms HeunSpectralTrees.LowContact.Motion.select_self

#check HeunSpectralTrees.LowContact.Motion.select_diff
#print HeunSpectralTrees.LowContact.Motion.select_diff
#print axioms HeunSpectralTrees.LowContact.Motion.select_diff

#check HeunSpectralTrees.LowContact.Motion.select_diff_at
#print HeunSpectralTrees.LowContact.Motion.select_diff_at
#print axioms HeunSpectralTrees.LowContact.Motion.select_diff_at

#check HeunSpectralTrees.LowContact.Motion.diff_power
#print HeunSpectralTrees.LowContact.Motion.diff_power
#print axioms HeunSpectralTrees.LowContact.Motion.diff_power

#check HeunSpectralTrees.LowContact.Motion.power_zero
#print HeunSpectralTrees.LowContact.Motion.power_zero
#print axioms HeunSpectralTrees.LowContact.Motion.power_zero

#check HeunSpectralTrees.LowContact.Hull.regularPart
#print HeunSpectralTrees.LowContact.Hull.regularPart
#print axioms HeunSpectralTrees.LowContact.Hull.regularPart

#check HeunSpectralTrees.LowContact.Hull.extension
#print HeunSpectralTrees.LowContact.Hull.extension
#print axioms HeunSpectralTrees.LowContact.Hull.extension

#check HeunSpectralTrees.LowContact.Hull.pole_identity
#print HeunSpectralTrees.LowContact.Hull.pole_identity
#print axioms HeunSpectralTrees.LowContact.Hull.pole_identity

#check HeunSpectralTrees.Geometry.analytic_average
#print HeunSpectralTrees.Geometry.analytic_average
#print axioms HeunSpectralTrees.Geometry.analytic_average

#check HeunSpectralTrees.Geometry.cluster_amgm
#print HeunSpectralTrees.Geometry.cluster_amgm
#print axioms HeunSpectralTrees.Geometry.cluster_amgm

#check HeunSpectralTrees.Geometry.projection_bound
#print HeunSpectralTrees.Geometry.projection_bound
#print axioms HeunSpectralTrees.Geometry.projection_bound

#check HeunSpectralTrees.Geometry.interval_comparison
#print HeunSpectralTrees.Geometry.interval_comparison
#print axioms HeunSpectralTrees.Geometry.interval_comparison

#check HeunSpectralTrees.Geometry.single_chord_bound
#print HeunSpectralTrees.Geometry.single_chord_bound
#print axioms HeunSpectralTrees.Geometry.single_chord_bound

#check HeunSpectralTrees.Geometry.cluster_chord_bound
#print HeunSpectralTrees.Geometry.cluster_chord_bound
#print axioms HeunSpectralTrees.Geometry.cluster_chord_bound

#check HeunSpectralTrees.Geometry.exists_root_labels
#print HeunSpectralTrees.Geometry.exists_root_labels
#print axioms HeunSpectralTrees.Geometry.exists_root_labels

#check HeunSpectralTrees.Geometry.rootSet_eq_range
#print HeunSpectralTrees.Geometry.rootSet_eq_range
#print axioms HeunSpectralTrees.Geometry.rootSet_eq_range

#check HeunSpectralTrees.Geometry.two_other_roots
#print HeunSpectralTrees.Geometry.two_other_roots
#print axioms HeunSpectralTrees.Geometry.two_other_roots

#check HeunSpectralTrees.Geometry.multiplicity_lt_order
#print HeunSpectralTrees.Geometry.multiplicity_lt_order
#print axioms HeunSpectralTrees.Geometry.multiplicity_lt_order

#check HeunSpectralTrees.Geometry.rootTurns
#print HeunSpectralTrees.Geometry.rootTurns
#print axioms HeunSpectralTrees.Geometry.rootTurns

#check HeunSpectralTrees.Geometry.canceledTurns
#print HeunSpectralTrees.Geometry.canceledTurns
#print axioms HeunSpectralTrees.Geometry.canceledTurns

#check HeunSpectralTrees.Geometry.turns_at_root
#print HeunSpectralTrees.Geometry.turns_at_root
#print axioms HeunSpectralTrees.Geometry.turns_at_root

#check HeunSpectralTrees.Geometry.departureDirections
#print HeunSpectralTrees.Geometry.departureDirections
#print axioms HeunSpectralTrees.Geometry.departureDirections

#check HeunSpectralTrees.Geometry.mem_departureDirections
#print HeunSpectralTrees.Geometry.mem_departureDirections
#print axioms HeunSpectralTrees.Geometry.mem_departureDirections

#check HeunSpectralTrees.Geometry.card_departureDirections_le
#print HeunSpectralTrees.Geometry.card_departureDirections_le
#print axioms HeunSpectralTrees.Geometry.card_departureDirections_le

#check HeunSpectralTrees.Geometry.slope_atTop_of_deriv
#print HeunSpectralTrees.Geometry.slope_atTop_of_deriv
#print axioms HeunSpectralTrees.Geometry.slope_atTop_of_deriv

#check HeunSpectralTrees.Geometry.cyclic_gap_sum
#print HeunSpectralTrees.Geometry.cyclic_gap_sum
#print axioms HeunSpectralTrees.Geometry.cyclic_gap_sum

#check HeunSpectralTrees.Geometry.gap_add_mass_const
#print HeunSpectralTrees.Geometry.gap_add_mass_const
#print axioms HeunSpectralTrees.Geometry.gap_add_mass_const

#check HeunSpectralTrees.Geometry.oriented_gap_limits
#print HeunSpectralTrees.Geometry.oriented_gap_limits
#print axioms HeunSpectralTrees.Geometry.oriented_gap_limits

#check HeunSpectralTrees.Geometry.coalesced_gap
#print HeunSpectralTrees.Geometry.coalesced_gap
#print axioms HeunSpectralTrees.Geometry.coalesced_gap

#check HeunSpectralTrees.Geometry.density
#print HeunSpectralTrees.Geometry.density
#print axioms HeunSpectralTrees.Geometry.density

#check HeunSpectralTrees.Geometry.density_nonneg
#print HeunSpectralTrees.Geometry.density_nonneg
#print axioms HeunSpectralTrees.Geometry.density_nonneg

#check HeunSpectralTrees.Geometry.pathCosts
#print HeunSpectralTrees.Geometry.pathCosts
#print axioms HeunSpectralTrees.Geometry.pathCosts

#check HeunSpectralTrees.Geometry.distanceTo
#print HeunSpectralTrees.Geometry.distanceTo
#print axioms HeunSpectralTrees.Geometry.distanceTo

#check HeunSpectralTrees.Geometry.cost_nonneg
#print HeunSpectralTrees.Geometry.cost_nonneg
#print axioms HeunSpectralTrees.Geometry.cost_nonneg

#check HeunSpectralTrees.Geometry.distanceTo_nonneg
#print HeunSpectralTrees.Geometry.distanceTo_nonneg
#print axioms HeunSpectralTrees.Geometry.distanceTo_nonneg

#check HeunSpectralTrees.Geometry.distanceTo_le
#print HeunSpectralTrees.Geometry.distanceTo_le
#print axioms HeunSpectralTrees.Geometry.distanceTo_le

#check HeunSpectralTrees.Geometry.distanceTo_self
#print HeunSpectralTrees.Geometry.distanceTo_self
#print axioms HeunSpectralTrees.Geometry.distanceTo_self

#check HeunSpectralTrees.Geometry.distanceTo_le_chord
#print HeunSpectralTrees.Geometry.distanceTo_le_chord
#print axioms HeunSpectralTrees.Geometry.distanceTo_le_chord

#check HeunSpectralTrees.Geometry.endHeight
#print HeunSpectralTrees.Geometry.endHeight
#print axioms HeunSpectralTrees.Geometry.endHeight

#check HeunSpectralTrees.Geometry.highLevel
#print HeunSpectralTrees.Geometry.highLevel
#print axioms HeunSpectralTrees.Geometry.highLevel

#check HeunSpectralTrees.Geometry.metricHeight
#print HeunSpectralTrees.Geometry.metricHeight
#print axioms HeunSpectralTrees.Geometry.metricHeight

#check HeunSpectralTrees.Geometry.IsShortestRay
#print HeunSpectralTrees.Geometry.IsShortestRay
#print axioms HeunSpectralTrees.Geometry.IsShortestRay

#check HeunSpectralTrees.Geometry.IsTie
#print HeunSpectralTrees.Geometry.IsTie
#print axioms HeunSpectralTrees.Geometry.IsTie

#check HeunSpectralTrees.Geometry.spectralTree
#print HeunSpectralTrees.Geometry.spectralTree
#print axioms HeunSpectralTrees.Geometry.spectralTree

#check HeunSpectralTrees.Geometry.IsShortestRay.injOn
#print HeunSpectralTrees.Geometry.IsShortestRay.injOn
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.injOn

#check HeunSpectralTrees.Geometry.signedArea
#print HeunSpectralTrees.Geometry.signedArea
#print axioms HeunSpectralTrees.Geometry.signedArea

#check HeunSpectralTrees.Geometry.signedArea_cyclic
#print HeunSpectralTrees.Geometry.signedArea_cyclic
#print axioms HeunSpectralTrees.Geometry.signedArea_cyclic

#check HeunSpectralTrees.Geometry.signedArea_conj
#print HeunSpectralTrees.Geometry.signedArea_conj
#print axioms HeunSpectralTrees.Geometry.signedArea_conj

#check HeunSpectralTrees.Geometry.signedArea_scale
#print HeunSpectralTrees.Geometry.signedArea_scale
#print axioms HeunSpectralTrees.Geometry.signedArea_scale

#check HeunSpectralTrees.Geometry.orientation_scale
#print HeunSpectralTrees.Geometry.orientation_scale
#print axioms HeunSpectralTrees.Geometry.orientation_scale

#check HeunSpectralTrees.Geometry.ratio_im
#print HeunSpectralTrees.Geometry.ratio_im
#print axioms HeunSpectralTrees.Geometry.ratio_im

#check HeunSpectralTrees.Geometry.orientation_iff_ratio_im_neg
#print HeunSpectralTrees.Geometry.orientation_iff_ratio_im_neg
#print axioms HeunSpectralTrees.Geometry.orientation_iff_ratio_im_neg

#check HeunSpectralTrees.Geometry.seam_cancel
#print HeunSpectralTrees.Geometry.seam_cancel
#print axioms HeunSpectralTrees.Geometry.seam_cancel

#check HeunSpectralTrees.Geometry.seam_difference
#print HeunSpectralTrees.Geometry.seam_difference
#print axioms HeunSpectralTrees.Geometry.seam_difference

#check HeunSpectralTrees.Geometry.apex_exponent
#print HeunSpectralTrees.Geometry.apex_exponent
#print axioms HeunSpectralTrees.Geometry.apex_exponent

#check HeunSpectralTrees.Geometry.above_threshold_positive
#print HeunSpectralTrees.Geometry.above_threshold_positive
#print axioms HeunSpectralTrees.Geometry.above_threshold_positive

#check HeunSpectralTrees.Geometry.above_threshold_increasing
#print HeunSpectralTrees.Geometry.above_threshold_increasing
#print axioms HeunSpectralTrees.Geometry.above_threshold_increasing

#check HeunSpectralTrees.Geometry.coneKernel
#print HeunSpectralTrees.Geometry.coneKernel
#print axioms HeunSpectralTrees.Geometry.coneKernel

#check HeunSpectralTrees.Geometry.rayKernel
#print HeunSpectralTrees.Geometry.rayKernel
#print axioms HeunSpectralTrees.Geometry.rayKernel

#check HeunSpectralTrees.Geometry.chargeEnergy
#print HeunSpectralTrees.Geometry.chargeEnergy
#print axioms HeunSpectralTrees.Geometry.chargeEnergy

#check HeunSpectralTrees.Geometry.coneKernel_formula
#print HeunSpectralTrees.Geometry.coneKernel_formula
#print axioms HeunSpectralTrees.Geometry.coneKernel_formula

#check HeunSpectralTrees.Geometry.coneKernel_even
#print HeunSpectralTrees.Geometry.coneKernel_even
#print axioms HeunSpectralTrees.Geometry.coneKernel_even

#check HeunSpectralTrees.Geometry.coneKernel_difference
#print HeunSpectralTrees.Geometry.coneKernel_difference
#print axioms HeunSpectralTrees.Geometry.coneKernel_difference

#check HeunSpectralTrees.Geometry.gap_sin_pos
#print HeunSpectralTrees.Geometry.gap_sin_pos
#print axioms HeunSpectralTrees.Geometry.gap_sin_pos

#check HeunSpectralTrees.Geometry.coneKernel_le
#print HeunSpectralTrees.Geometry.coneKernel_le
#print axioms HeunSpectralTrees.Geometry.coneKernel_le

#check HeunSpectralTrees.Geometry.coneKernel_lt
#print HeunSpectralTrees.Geometry.coneKernel_lt
#print axioms HeunSpectralTrees.Geometry.coneKernel_lt

#check HeunSpectralTrees.Geometry.pair_energy
#print HeunSpectralTrees.Geometry.pair_energy
#print axioms HeunSpectralTrees.Geometry.pair_energy

#check HeunSpectralTrees.Geometry.distinct_of_pair_energy
#print HeunSpectralTrees.Geometry.distinct_of_pair_energy
#print axioms HeunSpectralTrees.Geometry.distinct_of_pair_energy

#check HeunSpectralTrees.Geometry.some_strict_gap
#print HeunSpectralTrees.Geometry.some_strict_gap
#print axioms HeunSpectralTrees.Geometry.some_strict_gap

#check HeunSpectralTrees.Geometry.uniform_ratio_bound
#print HeunSpectralTrees.Geometry.uniform_ratio_bound
#print axioms HeunSpectralTrees.Geometry.uniform_ratio_bound

#check HeunSpectralTrees.Geometry.mass_of_cut
#print HeunSpectralTrees.Geometry.mass_of_cut
#print axioms HeunSpectralTrees.Geometry.mass_of_cut

#check HeunSpectralTrees.Geometry.compact_integral_derivative
#print HeunSpectralTrees.Geometry.compact_integral_derivative
#print axioms HeunSpectralTrees.Geometry.compact_integral_derivative

#check HeunSpectralTrees.Geometry.primitiveLine
#print HeunSpectralTrees.Geometry.primitiveLine
#print axioms HeunSpectralTrees.Geometry.primitiveLine

#check HeunSpectralTrees.Geometry.primitiveLine_mem
#print HeunSpectralTrees.Geometry.primitiveLine_mem
#print axioms HeunSpectralTrees.Geometry.primitiveLine_mem

#check HeunSpectralTrees.Geometry.star_primitive
#print HeunSpectralTrees.Geometry.star_primitive
#print axioms HeunSpectralTrees.Geometry.star_primitive

#check HeunSpectralTrees.Geometry.chartMap
#print HeunSpectralTrees.Geometry.chartMap
#print axioms HeunSpectralTrees.Geometry.chartMap

#check HeunSpectralTrees.Geometry.analytic_chartMap
#print HeunSpectralTrees.Geometry.analytic_chartMap
#print axioms HeunSpectralTrees.Geometry.analytic_chartMap

#check HeunSpectralTrees.Geometry.injective_chart_tangent
#print HeunSpectralTrees.Geometry.injective_chart_tangent
#print axioms HeunSpectralTrees.Geometry.injective_chart_tangent

#check HeunSpectralTrees.Geometry.analytic_chart_inverse
#print HeunSpectralTrees.Geometry.analytic_chart_inverse
#print axioms HeunSpectralTrees.Geometry.analytic_chart_inverse

#check HeunSpectralTrees.Geometry.winding
#print HeunSpectralTrees.Geometry.winding
#print axioms HeunSpectralTrees.Geometry.winding

#check HeunSpectralTrees.Geometry.sum_winding
#print HeunSpectralTrees.Geometry.sum_winding
#print axioms HeunSpectralTrees.Geometry.sum_winding

#check HeunSpectralTrees.Geometry.internalEdges
#print HeunSpectralTrees.Geometry.internalEdges
#print axioms HeunSpectralTrees.Geometry.internalEdges

#check HeunSpectralTrees.Geometry.card_internalEdges_lt
#print HeunSpectralTrees.Geometry.card_internalEdges_lt
#print axioms HeunSpectralTrees.Geometry.card_internalEdges_lt

#check HeunSpectralTrees.Geometry.winding_card
#print HeunSpectralTrees.Geometry.winding_card
#print axioms HeunSpectralTrees.Geometry.winding_card

#check HeunSpectralTrees.Geometry.incidenceGraph
#print HeunSpectralTrees.Geometry.incidenceGraph
#print axioms HeunSpectralTrees.Geometry.incidenceGraph

#check HeunSpectralTrees.Geometry.no_loop_of_internalEdges
#print HeunSpectralTrees.Geometry.no_loop_of_internalEdges
#print axioms HeunSpectralTrees.Geometry.no_loop_of_internalEdges

#check HeunSpectralTrees.Geometry.injective_of_internalEdges
#print HeunSpectralTrees.Geometry.injective_of_internalEdges
#print axioms HeunSpectralTrees.Geometry.injective_of_internalEdges

#check HeunSpectralTrees.Geometry.connected_of_internalEdges
#print HeunSpectralTrees.Geometry.connected_of_internalEdges
#print axioms HeunSpectralTrees.Geometry.connected_of_internalEdges

#check HeunSpectralTrees.Geometry.tree_of_winding
#print HeunSpectralTrees.Geometry.tree_of_winding
#print axioms HeunSpectralTrees.Geometry.tree_of_winding

#check HeunSpectralTrees.Periods.betaPDF_measurable
#print HeunSpectralTrees.Periods.betaPDF_measurable
#print axioms HeunSpectralTrees.Periods.betaPDF_measurable

#check HeunSpectralTrees.Periods.betaPDF_toReal
#print HeunSpectralTrees.Periods.betaPDF_toReal
#print axioms HeunSpectralTrees.Periods.betaPDF_toReal

#check HeunSpectralTrees.Periods.betaPDF_integral
#print HeunSpectralTrees.Periods.betaPDF_integral
#print axioms HeunSpectralTrees.Periods.betaPDF_integral

#check HeunSpectralTrees.Periods.betaPDF_shift
#print HeunSpectralTrees.Periods.betaPDF_shift
#print axioms HeunSpectralTrees.Periods.betaPDF_shift

#check HeunSpectralTrees.Periods.beta_mixed_ratio
#print HeunSpectralTrees.Periods.beta_mixed_ratio
#print axioms HeunSpectralTrees.Periods.beta_mixed_ratio

#check HeunSpectralTrees.Periods.pochhammer_gamma
#print HeunSpectralTrees.Periods.pochhammer_gamma
#print axioms HeunSpectralTrees.Periods.pochhammer_gamma

#check HeunSpectralTrees.Periods.pochhammer_ne
#print HeunSpectralTrees.Periods.pochhammer_ne
#print axioms HeunSpectralTrees.Periods.pochhammer_ne

#check HeunSpectralTrees.Periods.beta_mixed_moment
#print HeunSpectralTrees.Periods.beta_mixed_moment
#print axioms HeunSpectralTrees.Periods.beta_mixed_moment

#check HeunSpectralTrees.Periods.cauchy_hasDerivAt
#print HeunSpectralTrees.Periods.cauchy_hasDerivAt
#print axioms HeunSpectralTrees.Periods.cauchy_hasDerivAt

#check HeunSpectralTrees.Periods.cauchy_analytic
#print HeunSpectralTrees.Periods.cauchy_analytic
#print axioms HeunSpectralTrees.Periods.cauchy_analytic

#check HeunSpectralTrees.Periods.cauchy_eq_of_germ
#print HeunSpectralTrees.Periods.cauchy_eq_of_germ
#print axioms HeunSpectralTrees.Periods.cauchy_eq_of_germ

#check HeunSpectralTrees.Periods.action_tangent
#print HeunSpectralTrees.Periods.action_tangent
#print axioms HeunSpectralTrees.Periods.action_tangent

#check HeunSpectralTrees.Periods.jump_orientation
#print HeunSpectralTrees.Periods.jump_orientation
#print axioms HeunSpectralTrees.Periods.jump_orientation

#check HeunSpectralTrees.Periods.convex_compact_compl
#print HeunSpectralTrees.Periods.convex_compact_compl
#print axioms HeunSpectralTrees.Periods.convex_compact_compl

#check HeunSpectralTrees.Periods.segment_area_zero
#print HeunSpectralTrees.Periods.segment_area_zero
#print axioms HeunSpectralTrees.Periods.segment_area_zero

#check HeunSpectralTrees.Periods.segment_geometry
#print HeunSpectralTrees.Periods.segment_geometry
#print axioms HeunSpectralTrees.Periods.segment_geometry

#check HeunSpectralTrees.Periods.cauchy_mass_limit
#print HeunSpectralTrees.Periods.cauchy_mass_limit
#print axioms HeunSpectralTrees.Periods.cauchy_mass_limit

#check HeunSpectralTrees.Periods.cauchy_mass_eq
#print HeunSpectralTrees.Periods.cauchy_mass_eq
#print axioms HeunSpectralTrees.Periods.cauchy_mass_eq

#check HeunSpectralTrees.Periods.alpha
#print HeunSpectralTrees.Periods.alpha
#print axioms HeunSpectralTrees.Periods.alpha

#check HeunSpectralTrees.Periods.rising
#print HeunSpectralTrees.Periods.rising
#print axioms HeunSpectralTrees.Periods.rising

#check HeunSpectralTrees.Periods.rising_zero
#print HeunSpectralTrees.Periods.rising_zero
#print axioms HeunSpectralTrees.Periods.rising_zero

#check HeunSpectralTrees.Periods.rising_succ
#print HeunSpectralTrees.Periods.rising_succ
#print axioms HeunSpectralTrees.Periods.rising_succ

#check HeunSpectralTrees.Periods.alpha_ne_neg_nat
#print HeunSpectralTrees.Periods.alpha_ne_neg_nat
#print axioms HeunSpectralTrees.Periods.alpha_ne_neg_nat

#check HeunSpectralTrees.Periods.rising_alpha_ne_zero
#print HeunSpectralTrees.Periods.rising_alpha_ne_zero
#print axioms HeunSpectralTrees.Periods.rising_alpha_ne_zero

#check HeunSpectralTrees.Periods.pfOperator
#print HeunSpectralTrees.Periods.pfOperator
#print axioms HeunSpectralTrees.Periods.pfOperator

#check HeunSpectralTrees.Periods.pfOperator_three
#print HeunSpectralTrees.Periods.pfOperator_three
#print axioms HeunSpectralTrees.Periods.pfOperator_three

#check HeunSpectralTrees.Periods.quartic_iff
#print HeunSpectralTrees.Periods.quartic_iff
#print axioms HeunSpectralTrees.Periods.quartic_iff

#check HeunSpectralTrees.Periods.iterDerivative_eval
#print HeunSpectralTrees.Periods.iterDerivative_eval
#print axioms HeunSpectralTrees.Periods.iterDerivative_eval

#check HeunSpectralTrees.Periods.weighted_taylor
#print HeunSpectralTrees.Periods.weighted_taylor
#print axioms HeunSpectralTrees.Periods.weighted_taylor

#check HeunSpectralTrees.Periods.picard_approximants
#print HeunSpectralTrees.Periods.picard_approximants
#print axioms HeunSpectralTrees.Periods.picard_approximants

#check HeunSpectralTrees.Periods.picard_bounds
#print HeunSpectralTrees.Periods.picard_bounds
#print axioms HeunSpectralTrees.Periods.picard_bounds

#check HeunSpectralTrees.Periods.picard_unique
#print HeunSpectralTrees.Periods.picard_unique
#print axioms HeunSpectralTrees.Periods.picard_unique

#check HeunSpectralTrees.Periods.power_bound_of_scaled_derivative
#print HeunSpectralTrees.Periods.power_bound_of_scaled_derivative
#print axioms HeunSpectralTrees.Periods.power_bound_of_scaled_derivative

#check HeunSpectralTrees.Periods.meromorphic_inversion_of_power_bound
#print HeunSpectralTrees.Periods.meromorphic_inversion_of_power_bound
#print axioms HeunSpectralTrees.Periods.meromorphic_inversion_of_power_bound

#check HeunSpectralTrees.Periods.norm_eq_abs_im
#print HeunSpectralTrees.Periods.norm_eq_abs_im
#print axioms HeunSpectralTrees.Periods.norm_eq_abs_im

#check HeunSpectralTrees.Periods.exceptional_rotation_pair
#print HeunSpectralTrees.Periods.exceptional_rotation_pair
#print axioms HeunSpectralTrees.Periods.exceptional_rotation_pair

#check HeunSpectralTrees.Periods.analytic_zeros_countable
#print HeunSpectralTrees.Periods.analytic_zeros_countable
#print axioms HeunSpectralTrees.Periods.analytic_zeros_countable

#check HeunSpectralTrees.Periods.countable_rotated_locus
#print HeunSpectralTrees.Periods.countable_rotated_locus
#print axioms HeunSpectralTrees.Periods.countable_rotated_locus

#check HeunSpectralTrees.Periods.testCut
#print HeunSpectralTrees.Periods.testCut
#print axioms HeunSpectralTrees.Periods.testCut

#check HeunSpectralTrees.Periods.limit_testCut
#print HeunSpectralTrees.Periods.limit_testCut
#print axioms HeunSpectralTrees.Periods.limit_testCut

#check HeunSpectralTrees.Periods.measure_eq_of_tests
#print HeunSpectralTrees.Periods.measure_eq_of_tests
#print axioms HeunSpectralTrees.Periods.measure_eq_of_tests

#check HeunSpectralTrees.Periods.rootDirections
#print HeunSpectralTrees.Periods.rootDirections
#print axioms HeunSpectralTrees.Periods.rootDirections

#check HeunSpectralTrees.Periods.directionLaw
#print HeunSpectralTrees.Periods.directionLaw
#print axioms HeunSpectralTrees.Periods.directionLaw

#check HeunSpectralTrees.Periods.direction_mem
#print HeunSpectralTrees.Periods.direction_mem
#print axioms HeunSpectralTrees.Periods.direction_mem

#check HeunSpectralTrees.Periods.direction_card
#print HeunSpectralTrees.Periods.direction_card
#print axioms HeunSpectralTrees.Periods.direction_card

#check HeunSpectralTrees.Periods.direction_probability
#print HeunSpectralTrees.Periods.direction_probability
#print axioms HeunSpectralTrees.Periods.direction_probability

#check HeunSpectralTrees.Periods.direction_support
#print HeunSpectralTrees.Periods.direction_support
#print axioms HeunSpectralTrees.Periods.direction_support

#check HeunSpectralTrees.Periods.direction_power_sum
#print HeunSpectralTrees.Periods.direction_power_sum
#print axioms HeunSpectralTrees.Periods.direction_power_sum

#check HeunSpectralTrees.Periods.direction_moment
#print HeunSpectralTrees.Periods.direction_moment
#print axioms HeunSpectralTrees.Periods.direction_moment

#check HeunSpectralTrees.pointMasses
#print HeunSpectralTrees.pointMasses
#print axioms HeunSpectralTrees.pointMasses

#check HeunSpectralTrees.pointMasses_cons
#print HeunSpectralTrees.pointMasses_cons
#print axioms HeunSpectralTrees.pointMasses_cons

#check HeunSpectralTrees.pointMasses_univ
#print HeunSpectralTrees.pointMasses_univ
#print axioms HeunSpectralTrees.pointMasses_univ

#check HeunSpectralTrees.pointMasses_singleton
#print HeunSpectralTrees.pointMasses_singleton
#print axioms HeunSpectralTrees.pointMasses_singleton

#check HeunSpectralTrees.integrable_pointMasses
#print HeunSpectralTrees.integrable_pointMasses
#print axioms HeunSpectralTrees.integrable_pointMasses

#check HeunSpectralTrees.integral_pointMasses
#print HeunSpectralTrees.integral_pointMasses
#print axioms HeunSpectralTrees.integral_pointMasses

#check HeunSpectralTrees.Operator.spectralRoots
#print HeunSpectralTrees.Operator.spectralRoots
#print axioms HeunSpectralTrees.Operator.spectralRoots

#check HeunSpectralTrees.Operator.spectralRoots_card
#print HeunSpectralTrees.Operator.spectralRoots_card
#print axioms HeunSpectralTrees.Operator.spectralRoots_card

#check HeunSpectralTrees.Operator.spectralMeasure
#print HeunSpectralTrees.Operator.spectralMeasure
#print axioms HeunSpectralTrees.Operator.spectralMeasure

#check HeunSpectralTrees.Operator.spectralMeasure_singleton
#print HeunSpectralTrees.Operator.spectralMeasure_singleton
#print axioms HeunSpectralTrees.Operator.spectralMeasure_singleton

#check HeunSpectralTrees.Operator.integral_spectralMeasure
#print HeunSpectralTrees.Operator.integral_spectralMeasure
#print axioms HeunSpectralTrees.Operator.integral_spectralMeasure

#check HeunSpectralTrees.Operator.gap
#print HeunSpectralTrees.Operator.gap
#print axioms HeunSpectralTrees.Operator.gap

#check HeunSpectralTrees.Operator.gap_nonneg
#print HeunSpectralTrees.Operator.gap_nonneg
#print axioms HeunSpectralTrees.Operator.gap_nonneg

#check HeunSpectralTrees.Operator.gap_step
#print HeunSpectralTrees.Operator.gap_step
#print axioms HeunSpectralTrees.Operator.gap_step

#check HeunSpectralTrees.Operator.gap_increasing
#print HeunSpectralTrees.Operator.gap_increasing
#print axioms HeunSpectralTrees.Operator.gap_increasing

#check HeunSpectralTrees.Operator.gap_scale
#print HeunSpectralTrees.Operator.gap_scale
#print axioms HeunSpectralTrees.Operator.gap_scale

#check HeunSpectralTrees.Operator.gap_pos
#print HeunSpectralTrees.Operator.gap_pos
#print axioms HeunSpectralTrees.Operator.gap_pos

#check HeunSpectralTrees.Operator.separationCost
#print HeunSpectralTrees.Operator.separationCost
#print axioms HeunSpectralTrees.Operator.separationCost

#check HeunSpectralTrees.Operator.lambda_re_sub
#print HeunSpectralTrees.Operator.lambda_re_sub
#print axioms HeunSpectralTrees.Operator.lambda_re_sub

#check HeunSpectralTrees.Operator.lambda_re_lt
#print HeunSpectralTrees.Operator.lambda_re_lt
#print axioms HeunSpectralTrees.Operator.lambda_re_lt

#check HeunSpectralTrees.Operator.lambda_zero
#print HeunSpectralTrees.Operator.lambda_zero
#print axioms HeunSpectralTrees.Operator.lambda_zero

#check HeunSpectralTrees.Operator.eventually_separated
#print HeunSpectralTrees.Operator.eventually_separated
#print axioms HeunSpectralTrees.Operator.eventually_separated

#check HeunSpectralTrees.Operator.polynomialMap
#print HeunSpectralTrees.Operator.polynomialMap
#print axioms HeunSpectralTrees.Operator.polynomialMap

#check HeunSpectralTrees.Operator.polynomialMap_apply
#print HeunSpectralTrees.Operator.polynomialMap_apply
#print axioms HeunSpectralTrees.Operator.polynomialMap_apply

#check HeunSpectralTrees.Operator.mem_space
#print HeunSpectralTrees.Operator.mem_space
#print axioms HeunSpectralTrees.Operator.mem_space

#check HeunSpectralTrees.Operator.restriction
#print HeunSpectralTrees.Operator.restriction
#print axioms HeunSpectralTrees.Operator.restriction

#check HeunSpectralTrees.Operator.restriction_apply
#print HeunSpectralTrees.Operator.restriction_apply
#print axioms HeunSpectralTrees.Operator.restriction_apply

#check HeunSpectralTrees.Operator.matrix_eq_toMatrix
#print HeunSpectralTrees.Operator.matrix_eq_toMatrix
#print axioms HeunSpectralTrees.Operator.matrix_eq_toMatrix

#check HeunSpectralTrees.Operator.charpoly_root_iff
#print HeunSpectralTrees.Operator.charpoly_root_iff
#print axioms HeunSpectralTrees.Operator.charpoly_root_iff

#check HeunSpectralTrees.Operator.eigen_lambda
#print HeunSpectralTrees.Operator.eigen_lambda
#print axioms HeunSpectralTrees.Operator.eigen_lambda

#check HeunSpectralTrees.Planar.equal_on_graph
#print HeunSpectralTrees.Planar.equal_on_graph
#print axioms HeunSpectralTrees.Planar.equal_on_graph

#check HeunSpectralTrees.Planar.boundaryValue
#print HeunSpectralTrees.Planar.boundaryValue
#print axioms HeunSpectralTrees.Planar.boundaryValue

#check HeunSpectralTrees.Planar.prescribe_increments
#print HeunSpectralTrees.Planar.prescribe_increments
#print axioms HeunSpectralTrees.Planar.prescribe_increments

#check HeunSpectralTrees.Selection.eq_of_ae_average_eq
#print HeunSpectralTrees.Selection.eq_of_ae_average_eq
#print axioms HeunSpectralTrees.Selection.eq_of_ae_average_eq

#check HeunSpectralTrees.Selection.scaledTerm
#print HeunSpectralTrees.Selection.scaledTerm
#print axioms HeunSpectralTrees.Selection.scaledTerm

#check HeunSpectralTrees.Selection.scaledTerm_eq
#print HeunSpectralTrees.Selection.scaledTerm_eq
#print axioms HeunSpectralTrees.Selection.scaledTerm_eq

#check HeunSpectralTrees.Selection.sum_scaledTerm
#print HeunSpectralTrees.Selection.sum_scaledTerm
#print axioms HeunSpectralTrees.Selection.sum_scaledTerm

#check HeunSpectralTrees.Selection.tendsto_eval_of_tendsto_coeff
#print HeunSpectralTrees.Selection.tendsto_eval_of_tendsto_coeff
#print axioms HeunSpectralTrees.Selection.tendsto_eval_of_tendsto_coeff

#check HeunSpectralTrees.Selection.limit_product
#print HeunSpectralTrees.Selection.limit_product
#print axioms HeunSpectralTrees.Selection.limit_product

#check HeunSpectralTrees.Selection.factors_ne_zero
#print HeunSpectralTrees.Selection.factors_ne_zero
#print axioms HeunSpectralTrees.Selection.factors_ne_zero

#check HeunSpectralTrees.Selection.analytic_fibre_section
#print HeunSpectralTrees.Selection.analytic_fibre_section
#print axioms HeunSpectralTrees.Selection.analytic_fibre_section

#check HeunSpectralTrees.Selection.fibre_injective
#print HeunSpectralTrees.Selection.fibre_injective
#print axioms HeunSpectralTrees.Selection.fibre_injective

#check HeunSpectralTrees.Selection.slit_calibration
#print HeunSpectralTrees.Selection.slit_calibration
#print axioms HeunSpectralTrees.Selection.slit_calibration

#check HeunSpectralTrees.Selection.ae_chart_ne_zero
#print HeunSpectralTrees.Selection.ae_chart_ne_zero
#print axioms HeunSpectralTrees.Selection.ae_chart_ne_zero

#check HeunSpectralTrees.Selection.compact_test_limit
#print HeunSpectralTrees.Selection.compact_test_limit
#print axioms HeunSpectralTrees.Selection.compact_test_limit

#check HeunSpectralTrees.Selection.regSquare
#print HeunSpectralTrees.Selection.regSquare
#print axioms HeunSpectralTrees.Selection.regSquare

#check HeunSpectralTrees.Selection.regPotential
#print HeunSpectralTrees.Selection.regPotential
#print axioms HeunSpectralTrees.Selection.regPotential

#check HeunSpectralTrees.Selection.regField
#print HeunSpectralTrees.Selection.regField
#print axioms HeunSpectralTrees.Selection.regField

#check HeunSpectralTrees.Selection.regSquare_pos
#print HeunSpectralTrees.Selection.regSquare_pos
#print axioms HeunSpectralTrees.Selection.regSquare_pos

#check HeunSpectralTrees.Selection.regSquare_contDiff
#print HeunSpectralTrees.Selection.regSquare_contDiff
#print axioms HeunSpectralTrees.Selection.regSquare_contDiff

#check HeunSpectralTrees.Selection.regSquare_derivative
#print HeunSpectralTrees.Selection.regSquare_derivative
#print axioms HeunSpectralTrees.Selection.regSquare_derivative

#check HeunSpectralTrees.Selection.regPotential_contDiff
#print HeunSpectralTrees.Selection.regPotential_contDiff
#print axioms HeunSpectralTrees.Selection.regPotential_contDiff

#check HeunSpectralTrees.Selection.regField_contDiff
#print HeunSpectralTrees.Selection.regField_contDiff
#print axioms HeunSpectralTrees.Selection.regField_contDiff

#check HeunSpectralTrees.Selection.regPotential_derivative
#print HeunSpectralTrees.Selection.regPotential_derivative
#print axioms HeunSpectralTrees.Selection.regPotential_derivative

#check HeunSpectralTrees.Selection.regField_derivative
#print HeunSpectralTrees.Selection.regField_derivative
#print axioms HeunSpectralTrees.Selection.regField_derivative

#check HeunSpectralTrees.Selection.regField_barDiff
#print HeunSpectralTrees.Selection.regField_barDiff
#print axioms HeunSpectralTrees.Selection.regField_barDiff

#check HeunSpectralTrees.Selection.ae_chart_pullback
#print HeunSpectralTrees.Selection.ae_chart_pullback
#print axioms HeunSpectralTrees.Selection.ae_chart_pullback

#check HeunSpectralTrees.Selection.half_plane_bound
#print HeunSpectralTrees.Selection.half_plane_bound
#print axioms HeunSpectralTrees.Selection.half_plane_bound

#check HeunSpectralTrees.Selection.extremal_step
#print HeunSpectralTrees.Selection.extremal_step
#print axioms HeunSpectralTrees.Selection.extremal_step

#check HeunSpectralTrees.Selection.jet_roots_subset
#print HeunSpectralTrees.Selection.jet_roots_subset
#print axioms HeunSpectralTrees.Selection.jet_roots_subset

#check HeunSpectralTrees.Selection.jet_step
#print HeunSpectralTrees.Selection.jet_step
#print axioms HeunSpectralTrees.Selection.jet_step

#check HeunSpectralTrees.Selection.jet_product_bound
#print HeunSpectralTrees.Selection.jet_product_bound
#print axioms HeunSpectralTrees.Selection.jet_product_bound

#check HeunSpectralTrees.Selection.joinLevels
#print HeunSpectralTrees.Selection.joinLevels
#print axioms HeunSpectralTrees.Selection.joinLevels

#check HeunSpectralTrees.Selection.join_maximum
#print HeunSpectralTrees.Selection.join_maximum
#print axioms HeunSpectralTrees.Selection.join_maximum

#check HeunSpectralTrees.Selection.upper_level_cover
#print HeunSpectralTrees.Selection.upper_level_cover
#print axioms HeunSpectralTrees.Selection.upper_level_cover

#check HeunSpectralTrees.Selection.first_join
#print HeunSpectralTrees.Selection.first_join
#print axioms HeunSpectralTrees.Selection.first_join

#check HeunSpectralTrees.Selection.tendsto_eLpNorm_average
#print HeunSpectralTrees.Selection.tendsto_eLpNorm_average
#print axioms HeunSpectralTrees.Selection.tendsto_eLpNorm_average

#check HeunSpectralTrees.Selection.average_eq_indicator
#print HeunSpectralTrees.Selection.average_eq_indicator
#print axioms HeunSpectralTrees.Selection.average_eq_indicator

#check HeunSpectralTrees.Selection.tendsto_eLpNorm_average_local
#print HeunSpectralTrees.Selection.tendsto_eLpNorm_average_local
#print axioms HeunSpectralTrees.Selection.tendsto_eLpNorm_average_local

#check HeunSpectralTrees.Selection.tendstoInMeasure_average_local
#print HeunSpectralTrees.Selection.tendstoInMeasure_average_local
#print axioms HeunSpectralTrees.Selection.tendstoInMeasure_average_local

#check HeunSpectralTrees.Selection.jet_add
#print HeunSpectralTrees.Selection.jet_add
#print axioms HeunSpectralTrees.Selection.jet_add

#check HeunSpectralTrees.Selection.eval_jet_lt_multiplicity
#print HeunSpectralTrees.Selection.eval_jet_lt_multiplicity
#print axioms HeunSpectralTrees.Selection.eval_jet_lt_multiplicity

#check HeunSpectralTrees.Selection.eval_jet_multiplicity_ne_zero
#print HeunSpectralTrees.Selection.eval_jet_multiplicity_ne_zero
#print axioms HeunSpectralTrees.Selection.eval_jet_multiplicity_ne_zero

#check HeunSpectralTrees.Selection.eval_jet_mul_jet
#print HeunSpectralTrees.Selection.eval_jet_mul_jet
#print axioms HeunSpectralTrees.Selection.eval_jet_mul_jet

#check HeunSpectralTrees.Selection.multiplicity_lt_order
#print HeunSpectralTrees.Selection.multiplicity_lt_order
#print axioms HeunSpectralTrees.Selection.multiplicity_lt_order

#check HeunSpectralTrees.Selection.zeroLog
#print HeunSpectralTrees.Selection.zeroLog
#print axioms HeunSpectralTrees.Selection.zeroLog

#check HeunSpectralTrees.Selection.log_eval_div_leadingCoeff
#print HeunSpectralTrees.Selection.log_eval_div_leadingCoeff
#print axioms HeunSpectralTrees.Selection.log_eval_div_leadingCoeff

#check HeunSpectralTrees.Selection.normalized_log_ratio
#print HeunSpectralTrees.Selection.normalized_log_ratio
#print axioms HeunSpectralTrees.Selection.normalized_log_ratio

#check HeunSpectralTrees.Selection.adjacent_log_limits
#print HeunSpectralTrees.Selection.adjacent_log_limits
#print axioms HeunSpectralTrees.Selection.adjacent_log_limits

#check HeunSpectralTrees.Selection.test_product_integrable
#print HeunSpectralTrees.Selection.test_product_integrable
#print axioms HeunSpectralTrees.Selection.test_product_integrable

#check HeunSpectralTrees.Selection.integrate_barDiff
#print HeunSpectralTrees.Selection.integrate_barDiff
#print axioms HeunSpectralTrees.Selection.integrate_barDiff

#check HeunSpectralTrees.Selection.test_barDiff_nonpos
#print HeunSpectralTrees.Selection.test_barDiff_nonpos
#print axioms HeunSpectralTrees.Selection.test_barDiff_nonpos

#check HeunSpectralTrees.Selection.smallBump
#print HeunSpectralTrees.Selection.smallBump
#print axioms HeunSpectralTrees.Selection.smallBump

#check HeunSpectralTrees.Selection.smallBump_tendsto
#print HeunSpectralTrees.Selection.smallBump_tendsto
#print axioms HeunSpectralTrees.Selection.smallBump_tendsto

#check HeunSpectralTrees.Selection.ae_smoothAverage
#print HeunSpectralTrees.Selection.ae_smoothAverage
#print axioms HeunSpectralTrees.Selection.ae_smoothAverage

#check HeunSpectralTrees.Selection.smoothAverage_compare
#print HeunSpectralTrees.Selection.smoothAverage_compare
#print axioms HeunSpectralTrees.Selection.smoothAverage_compare

#check HeunSpectralTrees.Selection.ae_order_of_increasing
#print HeunSpectralTrees.Selection.ae_order_of_increasing
#print axioms HeunSpectralTrees.Selection.ae_order_of_increasing

#check HeunSpectralTrees.Finite.Low.block_00
#print HeunSpectralTrees.Finite.Low.block_00
#print axioms HeunSpectralTrees.Finite.Low.block_00

#check HeunSpectralTrees.Finite.High.Coefficients
#print HeunSpectralTrees.Finite.High.Coefficients
#print axioms HeunSpectralTrees.Finite.High.Coefficients

#check HeunSpectralTrees.Finite.High.constants
#print HeunSpectralTrees.Finite.High.constants
#print axioms HeunSpectralTrees.Finite.High.constants

#check HeunSpectralTrees.Finite.High.Coefficients.pRange
#print HeunSpectralTrees.Finite.High.Coefficients.pRange
#print axioms HeunSpectralTrees.Finite.High.Coefficients.pRange

#check HeunSpectralTrees.Finite.High.Coefficients.invN
#print HeunSpectralTrees.Finite.High.Coefficients.invN
#print axioms HeunSpectralTrees.Finite.High.Coefficients.invN

#check HeunSpectralTrees.Finite.High.Coefficients.initial
#print HeunSpectralTrees.Finite.High.Coefficients.initial
#print axioms HeunSpectralTrees.Finite.High.Coefficients.initial

#check HeunSpectralTrees.Finite.High.Coefficients.polynomialPart
#print HeunSpectralTrees.Finite.High.Coefficients.polynomialPart
#print axioms HeunSpectralTrees.Finite.High.Coefficients.polynomialPart

#check HeunSpectralTrees.Finite.High.Coefficients.positiveFraction
#print HeunSpectralTrees.Finite.High.Coefficients.positiveFraction
#print axioms HeunSpectralTrees.Finite.High.Coefficients.positiveFraction

#check HeunSpectralTrees.Finite.High.Coefficients.accept
#print HeunSpectralTrees.Finite.High.Coefficients.accept
#print axioms HeunSpectralTrees.Finite.High.Coefficients.accept

#check HeunSpectralTrees.Finite.High.scale_pos
#print HeunSpectralTrees.Finite.High.scale_pos
#print axioms HeunSpectralTrees.Finite.High.scale_pos

#check HeunSpectralTrees.Finite.High.scale_pos_real
#print HeunSpectralTrees.Finite.High.scale_pos_real
#print axioms HeunSpectralTrees.Finite.High.scale_pos_real

#check HeunSpectralTrees.Finite.High.Interval.Covers
#print HeunSpectralTrees.Finite.High.Interval.Covers
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers

#check HeunSpectralTrees.Finite.High.Interval.rational_covers
#print HeunSpectralTrees.Finite.High.Interval.rational_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.rational_covers

#check HeunSpectralTrees.Finite.High.Interval.point_covers
#print HeunSpectralTrees.Finite.High.Interval.point_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.point_covers

#check HeunSpectralTrees.Finite.High.Interval.Covers.add
#print HeunSpectralTrees.Finite.High.Interval.Covers.add
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.add

#check HeunSpectralTrees.Finite.High.Interval.Covers.sub
#print HeunSpectralTrees.Finite.High.Interval.Covers.sub
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.sub

#check HeunSpectralTrees.Finite.High.Interval.Covers.mul
#print HeunSpectralTrees.Finite.High.Interval.Covers.mul
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.mul

#check HeunSpectralTrees.Finite.High.Interval.Covers.sq
#print HeunSpectralTrees.Finite.High.Interval.Covers.sq
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.sq

#check HeunSpectralTrees.Finite.High.Interval.Covers.div
#print HeunSpectralTrees.Finite.High.Interval.Covers.div
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.div

#check HeunSpectralTrees.Finite.High.Interval.Covers.meet
#print HeunSpectralTrees.Finite.High.Interval.Covers.meet
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.meet

#check HeunSpectralTrees.Finite.High.Interval.Covers.split
#print HeunSpectralTrees.Finite.High.Interval.Covers.split
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.split

#check HeunSpectralTrees.Finite.High.Box.Covers
#print HeunSpectralTrees.Finite.High.Box.Covers
#print axioms HeunSpectralTrees.Finite.High.Box.Covers

#check HeunSpectralTrees.Finite.High.Box.split_covers
#print HeunSpectralTrees.Finite.High.Box.split_covers
#print axioms HeunSpectralTrees.Finite.High.Box.split_covers

#check HeunSpectralTrees.Finite.High.Box.check_sound
#print HeunSpectralTrees.Finite.High.Box.check_sound
#print axioms HeunSpectralTrees.Finite.High.Box.check_sound

#check HeunSpectralTrees.Finite.High.quadratic
#print HeunSpectralTrees.Finite.High.quadratic
#print axioms HeunSpectralTrees.Finite.High.quadratic

#check HeunSpectralTrees.Finite.High.quadratic_derivative
#print HeunSpectralTrees.Finite.High.quadratic_derivative
#print axioms HeunSpectralTrees.Finite.High.quadratic_derivative

#check HeunSpectralTrees.Finite.High.phi
#print HeunSpectralTrees.Finite.High.phi
#print axioms HeunSpectralTrees.Finite.High.phi

#check HeunSpectralTrees.Finite.High.phi_derivative
#print HeunSpectralTrees.Finite.High.phi_derivative
#print axioms HeunSpectralTrees.Finite.High.phi_derivative

#check HeunSpectralTrees.Finite.High.phi_identity
#print HeunSpectralTrees.Finite.High.phi_identity
#print axioms HeunSpectralTrees.Finite.High.phi_identity

#check HeunSpectralTrees.Finite.High.range_order
#print HeunSpectralTrees.Finite.High.range_order
#print axioms HeunSpectralTrees.Finite.High.range_order

#check HeunSpectralTrees.Finite.High.recover_bounds
#print HeunSpectralTrees.Finite.High.recover_bounds
#print axioms HeunSpectralTrees.Finite.High.recover_bounds

#check HeunSpectralTrees.Finite.High.r₂_domain
#print HeunSpectralTrees.Finite.High.r₂_domain
#print axioms HeunSpectralTrees.Finite.High.r₂_domain

#check HeunSpectralTrees.Finite.High.mixed
#print HeunSpectralTrees.Finite.High.mixed
#print axioms HeunSpectralTrees.Finite.High.mixed

#check HeunSpectralTrees.Finite.High.r₀
#print HeunSpectralTrees.Finite.High.r₀
#print axioms HeunSpectralTrees.Finite.High.r₀

#check HeunSpectralTrees.Finite.High.r₁
#print HeunSpectralTrees.Finite.High.r₁
#print axioms HeunSpectralTrees.Finite.High.r₁

#check HeunSpectralTrees.Finite.High.spatialDenom
#print HeunSpectralTrees.Finite.High.spatialDenom
#print axioms HeunSpectralTrees.Finite.High.spatialDenom

#check HeunSpectralTrees.Finite.High.spatialDenom_bounds
#print HeunSpectralTrees.Finite.High.spatialDenom_bounds
#print axioms HeunSpectralTrees.Finite.High.spatialDenom_bounds

#check HeunSpectralTrees.Finite.High.first_square
#print HeunSpectralTrees.Finite.High.first_square
#print axioms HeunSpectralTrees.Finite.High.first_square

#check HeunSpectralTrees.Finite.High.second_square
#print HeunSpectralTrees.Finite.High.second_square
#print axioms HeunSpectralTrees.Finite.High.second_square

#check HeunSpectralTrees.Finite.High.reduce_integrand
#print HeunSpectralTrees.Finite.High.reduce_integrand
#print axioms HeunSpectralTrees.Finite.High.reduce_integrand

#check HeunSpectralTrees.Finite.High.Strip.splice
#print HeunSpectralTrees.Finite.High.Strip.splice
#print axioms HeunSpectralTrees.Finite.High.Strip.splice

#check HeunSpectralTrees.Finite.High.Strip.splice_lower
#print HeunSpectralTrees.Finite.High.Strip.splice_lower
#print axioms HeunSpectralTrees.Finite.High.Strip.splice_lower

#check HeunSpectralTrees.Finite.High.Strip.splice_upper
#print HeunSpectralTrees.Finite.High.Strip.splice_upper
#print axioms HeunSpectralTrees.Finite.High.Strip.splice_upper

#check HeunSpectralTrees.Finite.High.Strip.splice_continuous
#print HeunSpectralTrees.Finite.High.Strip.splice_continuous
#print axioms HeunSpectralTrees.Finite.High.Strip.splice_continuous

#check HeunSpectralTrees.Finite.High.Strip.splice_analytic
#print HeunSpectralTrees.Finite.High.Strip.splice_analytic
#print axioms HeunSpectralTrees.Finite.High.Strip.splice_analytic

#check HeunSpectralTrees.Finite.Low.finite_continuation
#print HeunSpectralTrees.Finite.Low.finite_continuation
#print axioms HeunSpectralTrees.Finite.Low.finite_continuation

#check HeunSpectralTrees.Finite.Low.Contact
#print HeunSpectralTrees.Finite.Low.Contact
#print axioms HeunSpectralTrees.Finite.Low.Contact

#check HeunSpectralTrees.Finite.Low.analytic_continuation
#print HeunSpectralTrees.Finite.Low.analytic_continuation
#print axioms HeunSpectralTrees.Finite.Low.analytic_continuation

#check HeunSpectralTrees.Finite.Low.nodup_orders
#print HeunSpectralTrees.Finite.Low.nodup_orders
#print axioms HeunSpectralTrees.Finite.Low.nodup_orders

#check HeunSpectralTrees.Finite.Low.nodup_moves
#print HeunSpectralTrees.Finite.Low.nodup_moves
#print axioms HeunSpectralTrees.Finite.Low.nodup_moves

#check HeunSpectralTrees.Finite.Low.order_count
#print HeunSpectralTrees.Finite.Low.order_count
#print axioms HeunSpectralTrees.Finite.Low.order_count

#check HeunSpectralTrees.Finite.Low.audit_append
#print HeunSpectralTrees.Finite.Low.audit_append
#print axioms HeunSpectralTrees.Finite.Low.audit_append

#check HeunSpectralTrees.Finite.Low.audit_split
#print HeunSpectralTrees.Finite.Low.audit_split
#print axioms HeunSpectralTrees.Finite.Low.audit_split

#check HeunSpectralTrees.Finite.Low.audit_strict
#print HeunSpectralTrees.Finite.Low.audit_strict
#print axioms HeunSpectralTrees.Finite.Low.audit_strict

#check HeunSpectralTrees.Finite.Low.mem_signs
#print HeunSpectralTrees.Finite.Low.mem_signs
#print axioms HeunSpectralTrees.Finite.Low.mem_signs

#check HeunSpectralTrees.Finite.Low.form_strict
#print HeunSpectralTrees.Finite.Low.form_strict
#print axioms HeunSpectralTrees.Finite.Low.form_strict

#check HeunSpectralTrees.Finite.Low.logPanel
#print HeunSpectralTrees.Finite.Low.logPanel
#print axioms HeunSpectralTrees.Finite.Low.logPanel

#check HeunSpectralTrees.Finite.Low.turnDomain
#print HeunSpectralTrees.Finite.Low.turnDomain
#print axioms HeunSpectralTrees.Finite.Low.turnDomain

#check HeunSpectralTrees.Finite.Low.turn_inj
#print HeunSpectralTrees.Finite.Low.turn_inj
#print axioms HeunSpectralTrees.Finite.Low.turn_inj

#check HeunSpectralTrees.Finite.Low.turn_image
#print HeunSpectralTrees.Finite.Low.turn_image
#print axioms HeunSpectralTrees.Finite.Low.turn_image

#check HeunSpectralTrees.Finite.Low.logDensity
#print HeunSpectralTrees.Finite.Low.logDensity
#print axioms HeunSpectralTrees.Finite.Low.logDensity

#check HeunSpectralTrees.Finite.Low.log_change
#print HeunSpectralTrees.Finite.Low.log_change
#print axioms HeunSpectralTrees.Finite.Low.log_change

#check HeunSpectralTrees.Finite.Low.val
#print HeunSpectralTrees.Finite.Low.val
#print axioms HeunSpectralTrees.Finite.Low.val

#check HeunSpectralTrees.Finite.Low.val_add
#print HeunSpectralTrees.Finite.Low.val_add
#print axioms HeunSpectralTrees.Finite.Low.val_add

#check HeunSpectralTrees.Finite.Low.val_mul
#print HeunSpectralTrees.Finite.Low.val_mul
#print axioms HeunSpectralTrees.Finite.Low.val_mul

#check HeunSpectralTrees.Finite.Low.sign_spec
#print HeunSpectralTrees.Finite.Low.sign_spec
#print axioms HeunSpectralTrees.Finite.Low.sign_spec

#check HeunSpectralTrees.Finite.Low.angle
#print HeunSpectralTrees.Finite.Low.angle
#print axioms HeunSpectralTrees.Finite.Low.angle

#check HeunSpectralTrees.Finite.Low.sin_pos
#print HeunSpectralTrees.Finite.Low.sin_pos
#print axioms HeunSpectralTrees.Finite.Low.sin_pos

#check HeunSpectralTrees.Finite.Low.sine_spec
#print HeunSpectralTrees.Finite.Low.sine_spec
#print axioms HeunSpectralTrees.Finite.Low.sine_spec

#check HeunSpectralTrees.Finite.Low.sine_ratio
#print HeunSpectralTrees.Finite.Low.sine_ratio
#print axioms HeunSpectralTrees.Finite.Low.sine_ratio

#check HeunSpectralTrees.Finite.Low.table_three
#print HeunSpectralTrees.Finite.Low.table_three
#print axioms HeunSpectralTrees.Finite.Low.table_three

#check HeunSpectralTrees.Finite.turns
#print HeunSpectralTrees.Finite.turns
#print axioms HeunSpectralTrees.Finite.turns

#check HeunSpectralTrees.Finite.Clockwise
#print HeunSpectralTrees.Finite.Clockwise
#print axioms HeunSpectralTrees.Finite.Clockwise

#check HeunSpectralTrees.Finite.arc
#print HeunSpectralTrees.Finite.arc
#print axioms HeunSpectralTrees.Finite.arc

#check HeunSpectralTrees.Finite.arc_zero
#print HeunSpectralTrees.Finite.arc_zero
#print axioms HeunSpectralTrees.Finite.arc_zero

#check HeunSpectralTrees.Finite.arc_succ
#print HeunSpectralTrees.Finite.arc_succ
#print axioms HeunSpectralTrees.Finite.arc_succ

#check HeunSpectralTrees.Finite.arc_cycle
#print HeunSpectralTrees.Finite.arc_cycle
#print axioms HeunSpectralTrees.Finite.arc_cycle

#check HeunSpectralTrees.Finite.Clockwise.nz
#print HeunSpectralTrees.Finite.Clockwise.nz
#print axioms HeunSpectralTrees.Finite.Clockwise.nz

#check HeunSpectralTrees.Finite.Clockwise.ratio
#print HeunSpectralTrees.Finite.Clockwise.ratio
#print axioms HeunSpectralTrees.Finite.Clockwise.ratio

#check HeunSpectralTrees.Finite.Clockwise.pos
#print HeunSpectralTrees.Finite.Clockwise.pos
#print axioms HeunSpectralTrees.Finite.Clockwise.pos

#check HeunSpectralTrees.Finite.Clockwise.lt_pi
#print HeunSpectralTrees.Finite.Clockwise.lt_pi
#print axioms HeunSpectralTrees.Finite.Clockwise.lt_pi

#check HeunSpectralTrees.Finite.Clockwise.increasing
#print HeunSpectralTrees.Finite.Clockwise.increasing
#print axioms HeunSpectralTrees.Finite.Clockwise.increasing

#check HeunSpectralTrees.Finite.Clockwise.angle
#print HeunSpectralTrees.Finite.Clockwise.angle
#print axioms HeunSpectralTrees.Finite.Clockwise.angle

#check HeunSpectralTrees.Finite.Clockwise.integral
#print HeunSpectralTrees.Finite.Clockwise.integral
#print axioms HeunSpectralTrees.Finite.Clockwise.integral

#check HeunSpectralTrees.Phase.angularMean
#print HeunSpectralTrees.Phase.angularMean
#print axioms HeunSpectralTrees.Phase.angularMean

#check HeunSpectralTrees.Phase.wave
#print HeunSpectralTrees.Phase.wave
#print axioms HeunSpectralTrees.Phase.wave

#check HeunSpectralTrees.Phase.wave_eq
#print HeunSpectralTrees.Phase.wave_eq
#print axioms HeunSpectralTrees.Phase.wave_eq

#check HeunSpectralTrees.Phase.wave_unit
#print HeunSpectralTrees.Phase.wave_unit
#print axioms HeunSpectralTrees.Phase.wave_unit

#check HeunSpectralTrees.Phase.wave_one
#print HeunSpectralTrees.Phase.wave_one
#print axioms HeunSpectralTrees.Phase.wave_one

#check HeunSpectralTrees.Phase.wave_mul
#print HeunSpectralTrees.Phase.wave_mul
#print axioms HeunSpectralTrees.Phase.wave_mul

#check HeunSpectralTrees.Phase.wave_improved
#print HeunSpectralTrees.Phase.wave_improved
#print axioms HeunSpectralTrees.Phase.wave_improved

#check HeunSpectralTrees.Phase.wave_disk
#print HeunSpectralTrees.Phase.wave_disk
#print axioms HeunSpectralTrees.Phase.wave_disk

#check HeunSpectralTrees.Phase.Transport
#print HeunSpectralTrees.Phase.Transport
#print axioms HeunSpectralTrees.Phase.Transport

#check HeunSpectralTrees.Phase.secant_upper
#print HeunSpectralTrees.Phase.secant_upper
#print axioms HeunSpectralTrees.Phase.secant_upper

#check HeunSpectralTrees.Phase.secants
#print HeunSpectralTrees.Phase.secants
#print axioms HeunSpectralTrees.Phase.secants

#check HeunSpectralTrees.Phase.velocityMean
#print HeunSpectralTrees.Phase.velocityMean
#print axioms HeunSpectralTrees.Phase.velocityMean

#check HeunSpectralTrees.Phase.velocity
#print HeunSpectralTrees.Phase.velocity
#print axioms HeunSpectralTrees.Phase.velocity

#check HeunSpectralTrees.Phase.velocity_zero
#print HeunSpectralTrees.Phase.velocity_zero
#print axioms HeunSpectralTrees.Phase.velocity_zero

#check HeunSpectralTrees.Phase.velocity_slopes
#print HeunSpectralTrees.Phase.velocity_slopes
#print axioms HeunSpectralTrees.Phase.velocity_slopes

#check HeunSpectralTrees.Phase.velocity_bound
#print HeunSpectralTrees.Phase.velocity_bound
#print axioms HeunSpectralTrees.Phase.velocity_bound

#check HeunSpectralTrees.LowRadial.Arm
#print HeunSpectralTrees.LowRadial.Arm
#print axioms HeunSpectralTrees.LowRadial.Arm

#check HeunSpectralTrees.LowRadial.Arm.eval
#print HeunSpectralTrees.LowRadial.Arm.eval
#print axioms HeunSpectralTrees.LowRadial.Arm.eval

#check HeunSpectralTrees.LowRadial.Arm.moment
#print HeunSpectralTrees.LowRadial.Arm.moment
#print axioms HeunSpectralTrees.LowRadial.Arm.moment

#check HeunSpectralTrees.LowRadial.powerChord
#print HeunSpectralTrees.LowRadial.powerChord
#print axioms HeunSpectralTrees.LowRadial.powerChord

#check HeunSpectralTrees.LowRadial.factorAtZero
#print HeunSpectralTrees.LowRadial.factorAtZero
#print axioms HeunSpectralTrees.LowRadial.factorAtZero

#check HeunSpectralTrees.LowRadial.move
#print HeunSpectralTrees.LowRadial.move
#print axioms HeunSpectralTrees.LowRadial.move

#check HeunSpectralTrees.LowRadial.factorAtTip
#print HeunSpectralTrees.LowRadial.factorAtTip
#print axioms HeunSpectralTrees.LowRadial.factorAtTip

#check HeunSpectralTrees.LowRadial.speed
#print HeunSpectralTrees.LowRadial.speed
#print axioms HeunSpectralTrees.LowRadial.speed

#check HeunSpectralTrees.LowRadial.multiplier
#print HeunSpectralTrees.LowRadial.multiplier
#print axioms HeunSpectralTrees.LowRadial.multiplier

#check HeunSpectralTrees.LowRadial.densityChange
#print HeunSpectralTrees.LowRadial.densityChange
#print axioms HeunSpectralTrees.LowRadial.densityChange

#check HeunSpectralTrees.LowRadial.transported
#print HeunSpectralTrees.LowRadial.transported
#print axioms HeunSpectralTrees.LowRadial.transported

#check HeunSpectralTrees.LowRadial.StarTransport
#print HeunSpectralTrees.LowRadial.StarTransport
#print axioms HeunSpectralTrees.LowRadial.StarTransport

#check HeunSpectralTrees.LowRadial.sublevel_closed
#print HeunSpectralTrees.LowRadial.sublevel_closed
#print axioms HeunSpectralTrees.LowRadial.sublevel_closed

#check HeunSpectralTrees.LowRadial.strip_min
#print HeunSpectralTrees.LowRadial.strip_min
#print axioms HeunSpectralTrees.LowRadial.strip_min

#check HeunSpectralTrees.LowRadial.gap
#print HeunSpectralTrees.LowRadial.gap
#print axioms HeunSpectralTrees.LowRadial.gap

#check HeunSpectralTrees.LowRadial.Good
#print HeunSpectralTrees.LowRadial.Good
#print axioms HeunSpectralTrees.LowRadial.Good

#check HeunSpectralTrees.LowRadial.free
#print HeunSpectralTrees.LowRadial.free
#print axioms HeunSpectralTrees.LowRadial.free

#check HeunSpectralTrees.LowRadial.slide
#print HeunSpectralTrees.LowRadial.slide
#print axioms HeunSpectralTrees.LowRadial.slide

#check HeunSpectralTrees.LowRadial.lower
#print HeunSpectralTrees.LowRadial.lower
#print axioms HeunSpectralTrees.LowRadial.lower

#check HeunSpectralTrees.LowRadial.upper
#print HeunSpectralTrees.LowRadial.upper
#print axioms HeunSpectralTrees.LowRadial.upper

#check HeunSpectralTrees.LowRadial.gap_sum
#print HeunSpectralTrees.LowRadial.gap_sum
#print axioms HeunSpectralTrees.LowRadial.gap_sum

#check HeunSpectralTrees.LowRadial.slide_zero
#print HeunSpectralTrees.LowRadial.slide_zero
#print axioms HeunSpectralTrees.LowRadial.slide_zero

#check HeunSpectralTrees.LowRadial.slide_cont
#print HeunSpectralTrees.LowRadial.slide_cont
#print axioms HeunSpectralTrees.LowRadial.slide_cont

#check HeunSpectralTrees.LowRadial.free_iff
#print HeunSpectralTrees.LowRadial.free_iff
#print axioms HeunSpectralTrees.LowRadial.free_iff

#check HeunSpectralTrees.LowRadial.gap_slide
#print HeunSpectralTrees.LowRadial.gap_slide
#print axioms HeunSpectralTrees.LowRadial.gap_slide

#check HeunSpectralTrees.LowRadial.shifted_lower
#print HeunSpectralTrees.LowRadial.shifted_lower
#print axioms HeunSpectralTrees.LowRadial.shifted_lower

#check HeunSpectralTrees.LowRadial.paired_bound
#print HeunSpectralTrees.LowRadial.paired_bound
#print axioms HeunSpectralTrees.LowRadial.paired_bound

#check HeunSpectralTrees.LowRadial.normalKernel
#print HeunSpectralTrees.LowRadial.normalKernel
#print axioms HeunSpectralTrees.LowRadial.normalKernel

#check HeunSpectralTrees.LowRadial.pairKernel
#print HeunSpectralTrees.LowRadial.pairKernel
#print axioms HeunSpectralTrees.LowRadial.pairKernel

#check HeunSpectralTrees.LowRadial.kernel_formula
#print HeunSpectralTrees.LowRadial.kernel_formula
#print axioms HeunSpectralTrees.LowRadial.kernel_formula

#check HeunSpectralTrees.LowRadial.bound_normal
#print HeunSpectralTrees.LowRadial.bound_normal
#print axioms HeunSpectralTrees.LowRadial.bound_normal

#check HeunSpectralTrees.LowRadial.outside
#print HeunSpectralTrees.LowRadial.outside
#print axioms HeunSpectralTrees.LowRadial.outside

#check HeunSpectralTrees.LowRadial.pole
#print HeunSpectralTrees.LowRadial.pole
#print axioms HeunSpectralTrees.LowRadial.pole

#check HeunSpectralTrees.LowRadial.edge_ne
#print HeunSpectralTrees.LowRadial.edge_ne
#print axioms HeunSpectralTrees.LowRadial.edge_ne

#check HeunSpectralTrees.LowRadial.outside_bound
#print HeunSpectralTrees.LowRadial.outside_bound
#print axioms HeunSpectralTrees.LowRadial.outside_bound

#check HeunSpectralTrees.LowRadial.pole_harmonic
#print HeunSpectralTrees.LowRadial.pole_harmonic
#print axioms HeunSpectralTrees.LowRadial.pole_harmonic

#check HeunSpectralTrees.LowRadial.pole_nonneg
#print HeunSpectralTrees.LowRadial.pole_nonneg
#print axioms HeunSpectralTrees.LowRadial.pole_nonneg

#check HeunSpectralTrees.LowRadial.pole_large
#print HeunSpectralTrees.LowRadial.pole_large
#print axioms HeunSpectralTrees.LowRadial.pole_large

#check HeunSpectralTrees.LowRadial.global_quadratic
#print HeunSpectralTrees.LowRadial.global_quadratic
#print axioms HeunSpectralTrees.LowRadial.global_quadratic

#check HeunSpectralTrees.Spatial.test0
#print HeunSpectralTrees.Spatial.test0
#print axioms HeunSpectralTrees.Spatial.test0

#check HeunSpectralTrees.Spatial.test0_ok
#print HeunSpectralTrees.Spatial.test0_ok
#print axioms HeunSpectralTrees.Spatial.test0_ok

#check HeunSpectralTrees.Spatial.test0_nonneg
#print HeunSpectralTrees.Spatial.test0_nonneg
#print axioms HeunSpectralTrees.Spatial.test0_nonneg

#check HeunSpectralTrees.Spatial.test1
#print HeunSpectralTrees.Spatial.test1
#print axioms HeunSpectralTrees.Spatial.test1

#check HeunSpectralTrees.Spatial.test1_ok
#print HeunSpectralTrees.Spatial.test1_ok
#print axioms HeunSpectralTrees.Spatial.test1_ok

#check HeunSpectralTrees.Spatial.test1_nonneg
#print HeunSpectralTrees.Spatial.test1_nonneg
#print axioms HeunSpectralTrees.Spatial.test1_nonneg

#check HeunSpectralTrees.Spatial.test2
#print HeunSpectralTrees.Spatial.test2
#print axioms HeunSpectralTrees.Spatial.test2

#check HeunSpectralTrees.Spatial.test2_ok
#print HeunSpectralTrees.Spatial.test2_ok
#print axioms HeunSpectralTrees.Spatial.test2_ok

#check HeunSpectralTrees.Spatial.test2_nonneg
#print HeunSpectralTrees.Spatial.test2_nonneg
#print axioms HeunSpectralTrees.Spatial.test2_nonneg

#check HeunSpectralTrees.Spatial.test3
#print HeunSpectralTrees.Spatial.test3
#print axioms HeunSpectralTrees.Spatial.test3

#check HeunSpectralTrees.Spatial.test3_ok
#print HeunSpectralTrees.Spatial.test3_ok
#print axioms HeunSpectralTrees.Spatial.test3_ok

#check HeunSpectralTrees.Spatial.test3_nonneg
#print HeunSpectralTrees.Spatial.test3_nonneg
#print axioms HeunSpectralTrees.Spatial.test3_nonneg

#check HeunSpectralTrees.Spatial.test4
#print HeunSpectralTrees.Spatial.test4
#print axioms HeunSpectralTrees.Spatial.test4

#check HeunSpectralTrees.Spatial.test4_ok
#print HeunSpectralTrees.Spatial.test4_ok
#print axioms HeunSpectralTrees.Spatial.test4_ok

#check HeunSpectralTrees.Spatial.test4_nonneg
#print HeunSpectralTrees.Spatial.test4_nonneg
#print axioms HeunSpectralTrees.Spatial.test4_nonneg

#check HeunSpectralTrees.Spatial.test5
#print HeunSpectralTrees.Spatial.test5
#print axioms HeunSpectralTrees.Spatial.test5

#check HeunSpectralTrees.Spatial.test5_ok
#print HeunSpectralTrees.Spatial.test5_ok
#print axioms HeunSpectralTrees.Spatial.test5_ok

#check HeunSpectralTrees.Spatial.test5_nonneg
#print HeunSpectralTrees.Spatial.test5_nonneg
#print axioms HeunSpectralTrees.Spatial.test5_nonneg

#check HeunSpectralTrees.Spatial.test6
#print HeunSpectralTrees.Spatial.test6
#print axioms HeunSpectralTrees.Spatial.test6

#check HeunSpectralTrees.Spatial.test6_ok
#print HeunSpectralTrees.Spatial.test6_ok
#print axioms HeunSpectralTrees.Spatial.test6_ok

#check HeunSpectralTrees.Spatial.test6_nonneg
#print HeunSpectralTrees.Spatial.test6_nonneg
#print axioms HeunSpectralTrees.Spatial.test6_nonneg

#check HeunSpectralTrees.Spatial.test7
#print HeunSpectralTrees.Spatial.test7
#print axioms HeunSpectralTrees.Spatial.test7

#check HeunSpectralTrees.Spatial.test7_ok
#print HeunSpectralTrees.Spatial.test7_ok
#print axioms HeunSpectralTrees.Spatial.test7_ok

#check HeunSpectralTrees.Spatial.test7_nonneg
#print HeunSpectralTrees.Spatial.test7_nonneg
#print axioms HeunSpectralTrees.Spatial.test7_nonneg

#check HeunSpectralTrees.Spatial.Circle.period_pos
#print HeunSpectralTrees.Spatial.Circle.period_pos
#print axioms HeunSpectralTrees.Spatial.Circle.period_pos

#check HeunSpectralTrees.Spatial.Circle.rescale
#print HeunSpectralTrees.Spatial.Circle.rescale
#print axioms HeunSpectralTrees.Spatial.Circle.rescale

#check HeunSpectralTrees.Spatial.Circle.coeff_length
#print HeunSpectralTrees.Spatial.Circle.coeff_length
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_length

#check HeunSpectralTrees.Spatial.Circle.continuous_regular
#print HeunSpectralTrees.Spatial.Circle.continuous_regular
#print axioms HeunSpectralTrees.Spatial.Circle.continuous_regular

#check HeunSpectralTrees.Spatial.Circle.coeff_shift
#print HeunSpectralTrees.Spatial.Circle.coeff_shift
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_shift

#check HeunSpectralTrees.Spatial.Circle.coeff_phase
#print HeunSpectralTrees.Spatial.Circle.coeff_phase
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_phase

#check HeunSpectralTrees.Spatial.Circle.coeff_conj
#print HeunSpectralTrees.Spatial.Circle.coeff_conj
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_conj

#check HeunSpectralTrees.Spatial.Circle.coeff_real
#print HeunSpectralTrees.Spatial.Circle.coeff_real
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_real

#check HeunSpectralTrees.Spatial.Circle.off_seams
#print HeunSpectralTrees.Spatial.Circle.off_seams
#print axioms HeunSpectralTrees.Spatial.Circle.off_seams

#check HeunSpectralTrees.Spatial.Circle.bounded_regular
#print HeunSpectralTrees.Spatial.Circle.bounded_regular
#print axioms HeunSpectralTrees.Spatial.Circle.bounded_regular

#check HeunSpectralTrees.Spatial.scale
#print HeunSpectralTrees.Spatial.scale
#print axioms HeunSpectralTrees.Spatial.scale

#check HeunSpectralTrees.Spatial.scale_pos'
#print HeunSpectralTrees.Spatial.scale_pos'
#print axioms HeunSpectralTrees.Spatial.scale_pos'

#check HeunSpectralTrees.Spatial.coef0
#print HeunSpectralTrees.Spatial.coef0
#print axioms HeunSpectralTrees.Spatial.coef0

#check HeunSpectralTrees.Spatial.poly0
#print HeunSpectralTrees.Spatial.poly0
#print axioms HeunSpectralTrees.Spatial.poly0

#check HeunSpectralTrees.Spatial.coef1
#print HeunSpectralTrees.Spatial.coef1
#print axioms HeunSpectralTrees.Spatial.coef1

#check HeunSpectralTrees.Spatial.poly1
#print HeunSpectralTrees.Spatial.poly1
#print axioms HeunSpectralTrees.Spatial.poly1

#check HeunSpectralTrees.Spatial.coef2
#print HeunSpectralTrees.Spatial.coef2
#print axioms HeunSpectralTrees.Spatial.coef2

#check HeunSpectralTrees.Spatial.poly2
#print HeunSpectralTrees.Spatial.poly2
#print axioms HeunSpectralTrees.Spatial.poly2

#check HeunSpectralTrees.Spatial.coef3
#print HeunSpectralTrees.Spatial.coef3
#print axioms HeunSpectralTrees.Spatial.coef3

#check HeunSpectralTrees.Spatial.poly3
#print HeunSpectralTrees.Spatial.poly3
#print axioms HeunSpectralTrees.Spatial.poly3

#check HeunSpectralTrees.Spatial.coef4
#print HeunSpectralTrees.Spatial.coef4
#print axioms HeunSpectralTrees.Spatial.coef4

#check HeunSpectralTrees.Spatial.poly4
#print HeunSpectralTrees.Spatial.poly4
#print axioms HeunSpectralTrees.Spatial.poly4

#check HeunSpectralTrees.Spatial.poly0_deriv
#print HeunSpectralTrees.Spatial.poly0_deriv
#print axioms HeunSpectralTrees.Spatial.poly0_deriv

#check HeunSpectralTrees.Spatial.poly1_deriv
#print HeunSpectralTrees.Spatial.poly1_deriv
#print axioms HeunSpectralTrees.Spatial.poly1_deriv

#check HeunSpectralTrees.Spatial.poly2_deriv
#print HeunSpectralTrees.Spatial.poly2_deriv
#print axioms HeunSpectralTrees.Spatial.poly2_deriv

#check HeunSpectralTrees.Spatial.poly3_deriv
#print HeunSpectralTrees.Spatial.poly3_deriv
#print axioms HeunSpectralTrees.Spatial.poly3_deriv

#check HeunSpectralTrees.Spatial.phasor
#print HeunSpectralTrees.Spatial.phasor
#print axioms HeunSpectralTrees.Spatial.phasor

#check HeunSpectralTrees.Spatial.kernel
#print HeunSpectralTrees.Spatial.kernel
#print axioms HeunSpectralTrees.Spatial.kernel

#check HeunSpectralTrees.Spatial.modePair
#print HeunSpectralTrees.Spatial.modePair
#print axioms HeunSpectralTrees.Spatial.modePair

#check HeunSpectralTrees.Spatial.phasor_re
#print HeunSpectralTrees.Spatial.phasor_re
#print axioms HeunSpectralTrees.Spatial.phasor_re

#check HeunSpectralTrees.Spatial.phasor_im
#print HeunSpectralTrees.Spatial.phasor_im
#print axioms HeunSpectralTrees.Spatial.phasor_im

#check HeunSpectralTrees.Spatial.phasor_norm
#print HeunSpectralTrees.Spatial.phasor_norm
#print axioms HeunSpectralTrees.Spatial.phasor_norm

#check HeunSpectralTrees.Spatial.phasor_pow
#print HeunSpectralTrees.Spatial.phasor_pow
#print axioms HeunSpectralTrees.Spatial.phasor_pow

#check HeunSpectralTrees.Spatial.gen_pairs
#print HeunSpectralTrees.Spatial.gen_pairs
#print axioms HeunSpectralTrees.Spatial.gen_pairs

#check HeunSpectralTrees.Spatial.phasor_half
#print HeunSpectralTrees.Spatial.phasor_half
#print axioms HeunSpectralTrees.Spatial.phasor_half

#check HeunSpectralTrees.Spatial.phasor_arg
#print HeunSpectralTrees.Spatial.phasor_arg
#print axioms HeunSpectralTrees.Spatial.phasor_arg

#check HeunSpectralTrees.Spatial.phasor_cancel
#print HeunSpectralTrees.Spatial.phasor_cancel
#print axioms HeunSpectralTrees.Spatial.phasor_cancel

#check HeunSpectralTrees.Spatial.gen_value
#print HeunSpectralTrees.Spatial.gen_value
#print axioms HeunSpectralTrees.Spatial.gen_value

#check HeunSpectralTrees.Spatial.kernel_sum
#print HeunSpectralTrees.Spatial.kernel_sum
#print axioms HeunSpectralTrees.Spatial.kernel_sum

#check HeunSpectralTrees.Spatial.bounded_slope
#print HeunSpectralTrees.Spatial.bounded_slope
#print axioms HeunSpectralTrees.Spatial.bounded_slope

#check HeunSpectralTrees.Spatial.loss_point
#print HeunSpectralTrees.Spatial.loss_point
#print axioms HeunSpectralTrees.Spatial.loss_point

#check HeunSpectralTrees.Spatial.loss_integral
#print HeunSpectralTrees.Spatial.loss_integral
#print axioms HeunSpectralTrees.Spatial.loss_integral

#check HeunSpectralTrees.Spatial.Mixture
#print HeunSpectralTrees.Spatial.Mixture
#print axioms HeunSpectralTrees.Spatial.Mixture

#check HeunSpectralTrees.Spatial.Mixture.linear
#print HeunSpectralTrees.Spatial.Mixture.linear
#print axioms HeunSpectralTrees.Spatial.Mixture.linear

#check HeunSpectralTrees.Spatial.energy
#print HeunSpectralTrees.Spatial.energy
#print axioms HeunSpectralTrees.Spatial.energy

#check HeunSpectralTrees.Spatial.offset
#print HeunSpectralTrees.Spatial.offset
#print axioms HeunSpectralTrees.Spatial.offset

#check HeunSpectralTrees.Spatial.tangent
#print HeunSpectralTrees.Spatial.tangent
#print axioms HeunSpectralTrees.Spatial.tangent

#check HeunSpectralTrees.Spatial.energy_swap
#print HeunSpectralTrees.Spatial.energy_swap
#print axioms HeunSpectralTrees.Spatial.energy_swap

#check HeunSpectralTrees.Spatial.offset_integrable
#print HeunSpectralTrees.Spatial.offset_integrable
#print axioms HeunSpectralTrees.Spatial.offset_integrable

#check HeunSpectralTrees.Spatial.tangent_integrable
#print HeunSpectralTrees.Spatial.tangent_integrable
#print axioms HeunSpectralTrees.Spatial.tangent_integrable

#check HeunSpectralTrees.Spatial.energy_integrable
#print HeunSpectralTrees.Spatial.energy_integrable
#print axioms HeunSpectralTrees.Spatial.energy_integrable

#check HeunSpectralTrees.Spatial.energy_identity
#print HeunSpectralTrees.Spatial.energy_identity
#print axioms HeunSpectralTrees.Spatial.energy_identity

#check HeunSpectralTrees.Spatial.energy_support
#print HeunSpectralTrees.Spatial.energy_support
#print axioms HeunSpectralTrees.Spatial.energy_support

#check HeunSpectralTrees.Spatial.energy_replace
#print HeunSpectralTrees.Spatial.energy_replace
#print axioms HeunSpectralTrees.Spatial.energy_replace

#check HeunSpectralTrees.Spatial.energy_mixture
#print HeunSpectralTrees.Spatial.energy_mixture
#print axioms HeunSpectralTrees.Spatial.energy_mixture

#check HeunSpectralTrees.Spatial.peak
#print HeunSpectralTrees.Spatial.peak
#print axioms HeunSpectralTrees.Spatial.peak

#check HeunSpectralTrees.Spatial.Envelope
#print HeunSpectralTrees.Spatial.Envelope
#print axioms HeunSpectralTrees.Spatial.Envelope

#check HeunSpectralTrees.Spatial.Envelope.mono
#print HeunSpectralTrees.Spatial.Envelope.mono
#print axioms HeunSpectralTrees.Spatial.Envelope.mono

#check HeunSpectralTrees.Spatial.Envelope.normalize
#print HeunSpectralTrees.Spatial.Envelope.normalize
#print axioms HeunSpectralTrees.Spatial.Envelope.normalize

#check HeunSpectralTrees.Spatial.peak_bound
#print HeunSpectralTrees.Spatial.peak_bound
#print axioms HeunSpectralTrees.Spatial.peak_bound

#check HeunSpectralTrees.Spatial.peak_mono
#print HeunSpectralTrees.Spatial.peak_mono
#print axioms HeunSpectralTrees.Spatial.peak_mono

#check HeunSpectralTrees.Spatial.peak_round
#print HeunSpectralTrees.Spatial.peak_round
#print axioms HeunSpectralTrees.Spatial.peak_round

#check HeunSpectralTrees.Spatial.negSlope
#print HeunSpectralTrees.Spatial.negSlope
#print axioms HeunSpectralTrees.Spatial.negSlope

#check HeunSpectralTrees.Spatial.slopeCheck
#print HeunSpectralTrees.Spatial.slopeCheck
#print axioms HeunSpectralTrees.Spatial.slopeCheck

#check HeunSpectralTrees.Spatial.scaledQ
#print HeunSpectralTrees.Spatial.scaledQ
#print axioms HeunSpectralTrees.Spatial.scaledQ

#check HeunSpectralTrees.Spatial.scaledQ_expand
#print HeunSpectralTrees.Spatial.scaledQ_expand
#print axioms HeunSpectralTrees.Spatial.scaledQ_expand

#check HeunSpectralTrees.Spatial.slope_sound
#print HeunSpectralTrees.Spatial.slope_sound
#print axioms HeunSpectralTrees.Spatial.slope_sound

#check HeunSpectralTrees.Spatial.piHat
#print HeunSpectralTrees.Spatial.piHat
#print axioms HeunSpectralTrees.Spatial.piHat

#check HeunSpectralTrees.Spatial.cos12
#print HeunSpectralTrees.Spatial.cos12
#print axioms HeunSpectralTrees.Spatial.cos12

#check HeunSpectralTrees.Spatial.sin11
#print HeunSpectralTrees.Spatial.sin11
#print axioms HeunSpectralTrees.Spatial.sin11

#check HeunSpectralTrees.Spatial.cos12_deriv
#print HeunSpectralTrees.Spatial.cos12_deriv
#print axioms HeunSpectralTrees.Spatial.cos12_deriv

#check HeunSpectralTrees.Spatial.sin11_deriv
#print HeunSpectralTrees.Spatial.sin11_deriv
#print axioms HeunSpectralTrees.Spatial.sin11_deriv

#check HeunSpectralTrees.Spatial.cos12_upper
#print HeunSpectralTrees.Spatial.cos12_upper
#print axioms HeunSpectralTrees.Spatial.cos12_upper

#check HeunSpectralTrees.Spatial.sin13_upper
#print HeunSpectralTrees.Spatial.sin13_upper
#print axioms HeunSpectralTrees.Spatial.sin13_upper

#check HeunSpectralTrees.Spatial.cos14_lower
#print HeunSpectralTrees.Spatial.cos14_lower
#print axioms HeunSpectralTrees.Spatial.cos14_lower

#check HeunSpectralTrees.Spatial.cos12_error
#print HeunSpectralTrees.Spatial.cos12_error
#print axioms HeunSpectralTrees.Spatial.cos12_error

#check HeunSpectralTrees.Spatial.sin11_error
#print HeunSpectralTrees.Spatial.sin11_error
#print axioms HeunSpectralTrees.Spatial.sin11_error

#check HeunSpectralTrees.Spatial.piHat_bounds
#print HeunSpectralTrees.Spatial.piHat_bounds
#print axioms HeunSpectralTrees.Spatial.piHat_bounds

#check HeunSpectralTrees.LowContact.distances
#print HeunSpectralTrees.LowContact.distances
#print axioms HeunSpectralTrees.LowContact.distances

#check HeunSpectralTrees.LowContact.vanish
#print HeunSpectralTrees.LowContact.vanish
#print axioms HeunSpectralTrees.LowContact.vanish

#check HeunSpectralTrees.LowContact.vanish_nonneg
#print HeunSpectralTrees.LowContact.vanish_nonneg
#print axioms HeunSpectralTrees.LowContact.vanish_nonneg

#check HeunSpectralTrees.LowContact.vanish_product
#print HeunSpectralTrees.LowContact.vanish_product
#print axioms HeunSpectralTrees.LowContact.vanish_product

#check HeunSpectralTrees.LowContact.edge_lower
#print HeunSpectralTrees.LowContact.edge_lower
#print axioms HeunSpectralTrees.LowContact.edge_lower

#check HeunSpectralTrees.LowContact.uniform_lower
#print HeunSpectralTrees.LowContact.uniform_lower
#print axioms HeunSpectralTrees.LowContact.uniform_lower

#check HeunSpectralTrees.LowContact.Phase
#print HeunSpectralTrees.LowContact.Phase
#print axioms HeunSpectralTrees.LowContact.Phase

#check HeunSpectralTrees.LowContact.phase_arg
#print HeunSpectralTrees.LowContact.phase_arg
#print axioms HeunSpectralTrees.LowContact.phase_arg

#check HeunSpectralTrees.LowContact.turn_re
#print HeunSpectralTrees.LowContact.turn_re
#print axioms HeunSpectralTrees.LowContact.turn_re

#check HeunSpectralTrees.LowContact.norm_turn
#print HeunSpectralTrees.LowContact.norm_turn
#print axioms HeunSpectralTrees.LowContact.norm_turn

#check HeunSpectralTrees.LowContact.phase_mul
#print HeunSpectralTrees.LowContact.phase_mul
#print axioms HeunSpectralTrees.LowContact.phase_mul

#check HeunSpectralTrees.LowContact.phase_real_mul
#print HeunSpectralTrees.LowContact.phase_real_mul
#print axioms HeunSpectralTrees.LowContact.phase_real_mul

#check HeunSpectralTrees.LowContact.phase_turn
#print HeunSpectralTrees.LowContact.phase_turn
#print axioms HeunSpectralTrees.LowContact.phase_turn

#check HeunSpectralTrees.LowContact.Phase.rotate_im
#print HeunSpectralTrees.LowContact.Phase.rotate_im
#print axioms HeunSpectralTrees.LowContact.Phase.rotate_im

#check HeunSpectralTrees.LowContact.Phase.rotate_re
#print HeunSpectralTrees.LowContact.Phase.rotate_re
#print axioms HeunSpectralTrees.LowContact.Phase.rotate_re

#check HeunSpectralTrees.LowContact.Phase.sign
#print HeunSpectralTrees.LowContact.Phase.sign
#print axioms HeunSpectralTrees.LowContact.Phase.sign

#check HeunSpectralTrees.LowContact.Phase.real_bound
#print HeunSpectralTrees.LowContact.Phase.real_bound
#print axioms HeunSpectralTrees.LowContact.Phase.real_bound

#check HeunSpectralTrees.LowContact.phase_lift
#print HeunSpectralTrees.LowContact.phase_lift
#print axioms HeunSpectralTrees.LowContact.phase_lift

#check HeunSpectralTrees.LowContact.inv_im_neg
#print HeunSpectralTrees.LowContact.inv_im_neg
#print axioms HeunSpectralTrees.LowContact.inv_im_neg

#check HeunSpectralTrees.LowContact.arg_pos
#print HeunSpectralTrees.LowContact.arg_pos
#print axioms HeunSpectralTrees.LowContact.arg_pos

#check HeunSpectralTrees.LowContact.endpoint
#print HeunSpectralTrees.LowContact.endpoint
#print axioms HeunSpectralTrees.LowContact.endpoint

#check HeunSpectralTrees.LowContact.delta_bound
#print HeunSpectralTrees.LowContact.delta_bound
#print axioms HeunSpectralTrees.LowContact.delta_bound

#check HeunSpectralTrees.LowContact.reciprocal_ratio
#print HeunSpectralTrees.LowContact.reciprocal_ratio
#print axioms HeunSpectralTrees.LowContact.reciprocal_ratio

#check HeunSpectralTrees.LowContact.reciprocal
#print HeunSpectralTrees.LowContact.reciprocal
#print axioms HeunSpectralTrees.LowContact.reciprocal

#check HeunSpectralTrees.LowContact.Hull.ht
#print HeunSpectralTrees.LowContact.Hull.ht
#print axioms HeunSpectralTrees.LowContact.Hull.ht

#check HeunSpectralTrees.LowContact.Hull.pos
#print HeunSpectralTrees.LowContact.Hull.pos
#print axioms HeunSpectralTrees.LowContact.Hull.pos

#check HeunSpectralTrees.LowContact.Hull.W
#print HeunSpectralTrees.LowContact.Hull.W
#print axioms HeunSpectralTrees.LowContact.Hull.W

#check HeunSpectralTrees.LowContact.Hull.grid
#print HeunSpectralTrees.LowContact.Hull.grid
#print axioms HeunSpectralTrees.LowContact.Hull.grid

#check HeunSpectralTrees.LowContact.Hull.grid_coord
#print HeunSpectralTrees.LowContact.Hull.grid_coord
#print axioms HeunSpectralTrees.LowContact.Hull.grid_coord

#check HeunSpectralTrees.LowContact.Hull.open_W
#print HeunSpectralTrees.LowContact.Hull.open_W
#print axioms HeunSpectralTrees.LowContact.Hull.open_W

#check HeunSpectralTrees.LowContact.Hull.convex_W
#print HeunSpectralTrees.LowContact.Hull.convex_W
#print axioms HeunSpectralTrees.LowContact.Hull.convex_W

#check HeunSpectralTrees.LowContact.Hull.grid_in
#print HeunSpectralTrees.LowContact.Hull.grid_in
#print axioms HeunSpectralTrees.LowContact.Hull.grid_in

#check HeunSpectralTrees.LowContact.Hull.grid_closed
#print HeunSpectralTrees.LowContact.Hull.grid_closed
#print axioms HeunSpectralTrees.LowContact.Hull.grid_closed

#check HeunSpectralTrees.LowContact.Hull.W_nonempty
#print HeunSpectralTrees.LowContact.Hull.W_nonempty
#print axioms HeunSpectralTrees.LowContact.Hull.W_nonempty

#check HeunSpectralTrees.LowContact.Hull.interior_closed_W
#print HeunSpectralTrees.LowContact.Hull.interior_closed_W
#print axioms HeunSpectralTrees.LowContact.Hull.interior_closed_W

#check HeunSpectralTrees.Geometry.bypassFactor
#print HeunSpectralTrees.Geometry.bypassFactor
#print axioms HeunSpectralTrees.Geometry.bypassFactor

#check HeunSpectralTrees.Geometry.exists_bypass_factor
#print HeunSpectralTrees.Geometry.exists_bypass_factor
#print axioms HeunSpectralTrees.Geometry.exists_bypass_factor

#check HeunSpectralTrees.Geometry.bypass_constants
#print HeunSpectralTrees.Geometry.bypass_constants
#print axioms HeunSpectralTrees.Geometry.bypass_constants

#check HeunSpectralTrees.Geometry.cutoff_integral
#print HeunSpectralTrees.Geometry.cutoff_integral
#print axioms HeunSpectralTrees.Geometry.cutoff_integral

#check HeunSpectralTrees.Geometry.density_factor
#print HeunSpectralTrees.Geometry.density_factor
#print axioms HeunSpectralTrees.Geometry.density_factor

#check HeunSpectralTrees.Geometry.moving_chord_bound
#print HeunSpectralTrees.Geometry.moving_chord_bound
#print axioms HeunSpectralTrees.Geometry.moving_chord_bound

#check HeunSpectralTrees.Geometry.crossing_interval
#print HeunSpectralTrees.Geometry.crossing_interval
#print axioms HeunSpectralTrees.Geometry.crossing_interval

#check HeunSpectralTrees.Geometry.crossing_cost
#print HeunSpectralTrees.Geometry.crossing_cost
#print axioms HeunSpectralTrees.Geometry.crossing_cost

#check HeunSpectralTrees.Geometry.card_departureDirections
#print HeunSpectralTrees.Geometry.card_departureDirections
#print axioms HeunSpectralTrees.Geometry.card_departureDirections

#check HeunSpectralTrees.Geometry.norm_departureDirection
#print HeunSpectralTrees.Geometry.norm_departureDirection
#print axioms HeunSpectralTrees.Geometry.norm_departureDirection

#check HeunSpectralTrees.Geometry.departure_of_arclength
#print HeunSpectralTrees.Geometry.departure_of_arclength
#print axioms HeunSpectralTrees.Geometry.departure_of_arclength

#check HeunSpectralTrees.Geometry.count_by_departure
#print HeunSpectralTrees.Geometry.count_by_departure
#print axioms HeunSpectralTrees.Geometry.count_by_departure

#check HeunSpectralTrees.Geometry.endFactor
#print HeunSpectralTrees.Geometry.endFactor
#print axioms HeunSpectralTrees.Geometry.endFactor

#check HeunSpectralTrees.Geometry.endFactor_zero
#print HeunSpectralTrees.Geometry.endFactor_zero
#print axioms HeunSpectralTrees.Geometry.endFactor_zero

#check HeunSpectralTrees.Geometry.endFactor_inv
#print HeunSpectralTrees.Geometry.endFactor_inv
#print axioms HeunSpectralTrees.Geometry.endFactor_inv

#check HeunSpectralTrees.Geometry.endFactor_differentiable
#print HeunSpectralTrees.Geometry.endFactor_differentiable
#print axioms HeunSpectralTrees.Geometry.endFactor_differentiable

#check HeunSpectralTrees.Geometry.endFactor_bound
#print HeunSpectralTrees.Geometry.endFactor_bound
#print axioms HeunSpectralTrees.Geometry.endFactor_bound

#check HeunSpectralTrees.Geometry.endHeight_bound
#print HeunSpectralTrees.Geometry.endHeight_bound
#print axioms HeunSpectralTrees.Geometry.endHeight_bound

#check HeunSpectralTrees.Geometry.local_pole_integrable
#print HeunSpectralTrees.Geometry.local_pole_integrable
#print axioms HeunSpectralTrees.Geometry.local_pole_integrable

#check HeunSpectralTrees.Geometry.density_at_factor
#print HeunSpectralTrees.Geometry.density_at_factor
#print axioms HeunSpectralTrees.Geometry.density_at_factor

#check HeunSpectralTrees.Geometry.density_on_line
#print HeunSpectralTrees.Geometry.density_on_line
#print axioms HeunSpectralTrees.Geometry.density_on_line

#check HeunSpectralTrees.Geometry.pathCosts_nonempty
#print HeunSpectralTrees.Geometry.pathCosts_nonempty
#print axioms HeunSpectralTrees.Geometry.pathCosts_nonempty

#check HeunSpectralTrees.Geometry.rootPolynomial
#print HeunSpectralTrees.Geometry.rootPolynomial
#print axioms HeunSpectralTrees.Geometry.rootPolynomial

#check HeunSpectralTrees.Geometry.monic_rootPolynomial
#print HeunSpectralTrees.Geometry.monic_rootPolynomial
#print axioms HeunSpectralTrees.Geometry.monic_rootPolynomial

#check HeunSpectralTrees.Geometry.eval_rootPolynomial
#print HeunSpectralTrees.Geometry.eval_rootPolynomial
#print axioms HeunSpectralTrees.Geometry.eval_rootPolynomial

#check HeunSpectralTrees.Geometry.rootPolynomial_eq_prod
#print HeunSpectralTrees.Geometry.rootPolynomial_eq_prod
#print axioms HeunSpectralTrees.Geometry.rootPolynomial_eq_prod

#check HeunSpectralTrees.Geometry.roots_rootPolynomial
#print HeunSpectralTrees.Geometry.roots_rootPolynomial
#print axioms HeunSpectralTrees.Geometry.roots_rootPolynomial

#check HeunSpectralTrees.Geometry.natDegree_rootPolynomial
#print HeunSpectralTrees.Geometry.natDegree_rootPolynomial
#print axioms HeunSpectralTrees.Geometry.natDegree_rootPolynomial

#check HeunSpectralTrees.Geometry.rootPolynomial_of_monic
#print HeunSpectralTrees.Geometry.rootPolynomial_of_monic
#print axioms HeunSpectralTrees.Geometry.rootPolynomial_of_monic

#check HeunSpectralTrees.Geometry.multiplicity_rootPolynomial
#print HeunSpectralTrees.Geometry.multiplicity_rootPolynomial
#print axioms HeunSpectralTrees.Geometry.multiplicity_rootPolynomial

#check HeunSpectralTrees.Geometry.eventually_refines_labels
#print HeunSpectralTrees.Geometry.eventually_refines_labels
#print axioms HeunSpectralTrees.Geometry.eventually_refines_labels

#check HeunSpectralTrees.Geometry.eventually_multiplicity_lt
#print HeunSpectralTrees.Geometry.eventually_multiplicity_lt
#print axioms HeunSpectralTrees.Geometry.eventually_multiplicity_lt

#check HeunSpectralTrees.Geometry.powerMean
#print HeunSpectralTrees.Geometry.powerMean
#print axioms HeunSpectralTrees.Geometry.powerMean

#check HeunSpectralTrees.Geometry.analytic_powerMean
#print HeunSpectralTrees.Geometry.analytic_powerMean
#print axioms HeunSpectralTrees.Geometry.analytic_powerMean

#check HeunSpectralTrees.Geometry.powerMean_rescale
#print HeunSpectralTrees.Geometry.powerMean_rescale
#print axioms HeunSpectralTrees.Geometry.powerMean_rescale

#check HeunSpectralTrees.Geometry.powerMean_identity
#print HeunSpectralTrees.Geometry.powerMean_identity
#print axioms HeunSpectralTrees.Geometry.powerMean_identity

#check HeunSpectralTrees.Geometry.reverse_position
#print HeunSpectralTrees.Geometry.reverse_position
#print axioms HeunSpectralTrees.Geometry.reverse_position

#check HeunSpectralTrees.Geometry.reverse_cost
#print HeunSpectralTrees.Geometry.reverse_cost
#print axioms HeunSpectralTrees.Geometry.reverse_cost

#check HeunSpectralTrees.Geometry.distanceTo_symm
#print HeunSpectralTrees.Geometry.distanceTo_symm
#print axioms HeunSpectralTrees.Geometry.distanceTo_symm

#check HeunSpectralTrees.Geometry.last_sublevel
#print HeunSpectralTrees.Geometry.last_sublevel
#print axioms HeunSpectralTrees.Geometry.last_sublevel

#check HeunSpectralTrees.Geometry.bounded_rise
#print HeunSpectralTrees.Geometry.bounded_rise
#print axioms HeunSpectralTrees.Geometry.bounded_rise

#check HeunSpectralTrees.Geometry.position
#print HeunSpectralTrees.Geometry.position
#print axioms HeunSpectralTrees.Geometry.position

#check HeunSpectralTrees.Geometry.speed
#print HeunSpectralTrees.Geometry.speed
#print axioms HeunSpectralTrees.Geometry.speed

#check HeunSpectralTrees.Geometry.position_zero
#print HeunSpectralTrees.Geometry.position_zero
#print axioms HeunSpectralTrees.Geometry.position_zero

#check HeunSpectralTrees.Geometry.position_continuousOn
#print HeunSpectralTrees.Geometry.position_continuousOn
#print axioms HeunSpectralTrees.Geometry.position_continuousOn

#check HeunSpectralTrees.Geometry.subarc_cost
#print HeunSpectralTrees.Geometry.subarc_cost
#print axioms HeunSpectralTrees.Geometry.subarc_cost

#check HeunSpectralTrees.Geometry.split_cost
#print HeunSpectralTrees.Geometry.split_cost
#print axioms HeunSpectralTrees.Geometry.split_cost

#check HeunSpectralTrees.Geometry.relative_mass_pos
#print HeunSpectralTrees.Geometry.relative_mass_pos
#print axioms HeunSpectralTrees.Geometry.relative_mass_pos

#check HeunSpectralTrees.Geometry.support_no_open_singleton
#print HeunSpectralTrees.Geometry.support_no_open_singleton
#print axioms HeunSpectralTrees.Geometry.support_no_open_singleton

#check HeunSpectralTrees.Geometry.sum_open_arc_mass
#print HeunSpectralTrees.Geometry.sum_open_arc_mass
#print axioms HeunSpectralTrees.Geometry.sum_open_arc_mass

#check HeunSpectralTrees.Geometry.connected_union_of_incidence
#print HeunSpectralTrees.Geometry.connected_union_of_incidence
#print axioms HeunSpectralTrees.Geometry.connected_union_of_incidence

#check HeunSpectralTrees.Geometry.support_tree_of_winding
#print HeunSpectralTrees.Geometry.support_tree_of_winding
#print axioms HeunSpectralTrees.Geometry.support_tree_of_winding

#check HeunSpectralTrees.Periods.betaPDF_set
#print HeunSpectralTrees.Periods.betaPDF_set
#print axioms HeunSpectralTrees.Periods.betaPDF_set

#check HeunSpectralTrees.Periods.beta_support
#print HeunSpectralTrees.Periods.beta_support
#print axioms HeunSpectralTrees.Periods.beta_support

#check HeunSpectralTrees.Periods.blend
#print HeunSpectralTrees.Periods.blend
#print axioms HeunSpectralTrees.Periods.blend

#check HeunSpectralTrees.Periods.blend_continuous
#print HeunSpectralTrees.Periods.blend_continuous
#print axioms HeunSpectralTrees.Periods.blend_continuous

#check HeunSpectralTrees.Periods.betaBlend
#print HeunSpectralTrees.Periods.betaBlend
#print axioms HeunSpectralTrees.Periods.betaBlend

#check HeunSpectralTrees.Periods.blend_probability
#print HeunSpectralTrees.Periods.blend_probability
#print axioms HeunSpectralTrees.Periods.blend_probability

#check HeunSpectralTrees.Periods.blend_conull
#print HeunSpectralTrees.Periods.blend_conull
#print axioms HeunSpectralTrees.Periods.blend_conull

#check HeunSpectralTrees.Periods.blend_support
#print HeunSpectralTrees.Periods.blend_support
#print axioms HeunSpectralTrees.Periods.blend_support

#check HeunSpectralTrees.Periods.blend_hull
#print HeunSpectralTrees.Periods.blend_hull
#print axioms HeunSpectralTrees.Periods.blend_hull

#check HeunSpectralTrees.Periods.bracket_end
#print HeunSpectralTrees.Periods.bracket_end
#print axioms HeunSpectralTrees.Periods.bracket_end

#check HeunSpectralTrees.Periods.normalized_end_difference
#print HeunSpectralTrees.Periods.normalized_end_difference
#print axioms HeunSpectralTrees.Periods.normalized_end_difference

#check HeunSpectralTrees.Periods.rising_succ_left
#print HeunSpectralTrees.Periods.rising_succ_left
#print axioms HeunSpectralTrees.Periods.rising_succ_left

#check HeunSpectralTrees.Periods.vandermondeSum
#print HeunSpectralTrees.Periods.vandermondeSum
#print axioms HeunSpectralTrees.Periods.vandermondeSum

#check HeunSpectralTrees.Periods.vandermonde_eval
#print HeunSpectralTrees.Periods.vandermonde_eval
#print axioms HeunSpectralTrees.Periods.vandermonde_eval

#check HeunSpectralTrees.Periods.indicial
#print HeunSpectralTrees.Periods.indicial
#print axioms HeunSpectralTrees.Periods.indicial

#check HeunSpectralTrees.Periods.indicial_eval
#print HeunSpectralTrees.Periods.indicial_eval
#print axioms HeunSpectralTrees.Periods.indicial_eval

#check HeunSpectralTrees.Periods.indicial_zero_iff
#print HeunSpectralTrees.Periods.indicial_zero_iff
#print axioms HeunSpectralTrees.Periods.indicial_zero_iff

#check HeunSpectralTrees.Periods.indicial_int_ne_zero
#print HeunSpectralTrees.Periods.indicial_int_ne_zero
#print axioms HeunSpectralTrees.Periods.indicial_int_ne_zero

#check HeunSpectralTrees.Periods.cover_parameter_derivative
#print HeunSpectralTrees.Periods.cover_parameter_derivative
#print axioms HeunSpectralTrees.Periods.cover_parameter_derivative

#check HeunSpectralTrees.Periods.kernel_parameter_derivative
#print HeunSpectralTrees.Periods.kernel_parameter_derivative
#print axioms HeunSpectralTrees.Periods.kernel_parameter_derivative

#check HeunSpectralTrees.Periods.kernel_iteratedDeriv
#print HeunSpectralTrees.Periods.kernel_iteratedDeriv
#print axioms HeunSpectralTrees.Periods.kernel_iteratedDeriv

#check HeunSpectralTrees.Periods.pfOperator_kernel
#print HeunSpectralTrees.Periods.pfOperator_kernel
#print axioms HeunSpectralTrees.Periods.pfOperator_kernel

#check HeunSpectralTrees.Periods.cover_spatial_identity
#print HeunSpectralTrees.Periods.cover_spatial_identity
#print axioms HeunSpectralTrees.Periods.cover_spatial_identity

#check HeunSpectralTrees.Periods.pf_exact_differential
#print HeunSpectralTrees.Periods.pf_exact_differential
#print axioms HeunSpectralTrees.Periods.pf_exact_differential

#check HeunSpectralTrees.Periods.reciprocal_derivative
#print HeunSpectralTrees.Periods.reciprocal_derivative
#print axioms HeunSpectralTrees.Periods.reciprocal_derivative

#check HeunSpectralTrees.Periods.reciprocal_jet
#print HeunSpectralTrees.Periods.reciprocal_jet
#print axioms HeunSpectralTrees.Periods.reciprocal_jet

#check HeunSpectralTrees.Periods.degree_derivative_iterate
#print HeunSpectralTrees.Periods.degree_derivative_iterate
#print axioms HeunSpectralTrees.Periods.degree_derivative_iterate

#check HeunSpectralTrees.Periods.leading_derivative_iterate
#print HeunSpectralTrees.Periods.leading_derivative_iterate
#print axioms HeunSpectralTrees.Periods.leading_derivative_iterate

#check HeunSpectralTrees.Periods.leading_pf_coefficient
#print HeunSpectralTrees.Periods.leading_pf_coefficient
#print axioms HeunSpectralTrees.Periods.leading_pf_coefficient

#check HeunSpectralTrees.Periods.rightSide
#print HeunSpectralTrees.Periods.rightSide
#print axioms HeunSpectralTrees.Periods.rightSide

#check HeunSpectralTrees.Periods.rightSide_open
#print HeunSpectralTrees.Periods.rightSide_open
#print axioms HeunSpectralTrees.Periods.rightSide_open

#check HeunSpectralTrees.Periods.rightSide_convex
#print HeunSpectralTrees.Periods.rightSide_convex
#print axioms HeunSpectralTrees.Periods.rightSide_convex

#check HeunSpectralTrees.Periods.rightSide_nonempty
#print HeunSpectralTrees.Periods.rightSide_nonempty
#print axioms HeunSpectralTrees.Periods.rightSide_nonempty

#check HeunSpectralTrees.Periods.segment_line
#print HeunSpectralTrees.Periods.segment_line
#print axioms HeunSpectralTrees.Periods.segment_line

#check HeunSpectralTrees.Periods.picard_disk
#print HeunSpectralTrees.Periods.picard_disk
#print axioms HeunSpectralTrees.Periods.picard_disk

#check HeunSpectralTrees.Periods.realPartProduct
#print HeunSpectralTrees.Periods.realPartProduct
#print axioms HeunSpectralTrees.Periods.realPartProduct

#check HeunSpectralTrees.Periods.hasFDerivAt_log_distance
#print HeunSpectralTrees.Periods.hasFDerivAt_log_distance
#print axioms HeunSpectralTrees.Periods.hasFDerivAt_log_distance

#check HeunSpectralTrees.Periods.log_distance_integrable
#print HeunSpectralTrees.Periods.log_distance_integrable
#print axioms HeunSpectralTrees.Periods.log_distance_integrable

#check HeunSpectralTrees.Periods.potential_derivative
#print HeunSpectralTrees.Periods.potential_derivative
#print axioms HeunSpectralTrees.Periods.potential_derivative

#check HeunSpectralTrees.Periods.band_to_cover
#print HeunSpectralTrees.Periods.band_to_cover
#print axioms HeunSpectralTrees.Periods.band_to_cover

#check HeunSpectralTrees.Periods.band_log_derivative
#print HeunSpectralTrees.Periods.band_log_derivative
#print axioms HeunSpectralTrees.Periods.band_log_derivative

#check HeunSpectralTrees.Periods.band_pullback
#print HeunSpectralTrees.Periods.band_pullback
#print axioms HeunSpectralTrees.Periods.band_pullback

#check HeunSpectralTrees.Periods.band_residue_end
#print HeunSpectralTrees.Periods.band_residue_end
#print axioms HeunSpectralTrees.Periods.band_residue_end

#check HeunSpectralTrees.Periods.trialSet
#print HeunSpectralTrees.Periods.trialSet
#print axioms HeunSpectralTrees.Periods.trialSet

#check HeunSpectralTrees.Periods.rotation_trials
#print HeunSpectralTrees.Periods.rotation_trials
#print axioms HeunSpectralTrees.Periods.rotation_trials

#check HeunSpectralTrees.Operator.eigen_degree
#print HeunSpectralTrees.Operator.eigen_degree
#print axioms HeunSpectralTrees.Operator.eigen_degree

#check HeunSpectralTrees.Operator.charpoly_root_iff_exact
#print HeunSpectralTrees.Operator.charpoly_root_iff_exact
#print axioms HeunSpectralTrees.Operator.charpoly_root_iff_exact

#check HeunSpectralTrees.Operator.uniform_separation
#print HeunSpectralTrees.Operator.uniform_separation
#print axioms HeunSpectralTrees.Operator.uniform_separation

#check HeunSpectralTrees.Operator.eventually_charpoly_root_iff_exact
#print HeunSpectralTrees.Operator.eventually_charpoly_root_iff_exact
#print axioms HeunSpectralTrees.Operator.eventually_charpoly_root_iff_exact

#check HeunSpectralTrees.coeffZ
#print HeunSpectralTrees.coeffZ
#print axioms HeunSpectralTrees.coeffZ

#check HeunSpectralTrees.coeffZ_natCast
#print HeunSpectralTrees.coeffZ_natCast
#print axioms HeunSpectralTrees.coeffZ_natCast

#check HeunSpectralTrees.coeffZ_X_pow
#print HeunSpectralTrees.coeffZ_X_pow
#print axioms HeunSpectralTrees.coeffZ_X_pow

#check HeunSpectralTrees.coeffZ_smul
#print HeunSpectralTrees.coeffZ_smul
#print axioms HeunSpectralTrees.coeffZ_smul

#check HeunSpectralTrees.coeffZ_add
#print HeunSpectralTrees.coeffZ_add
#print axioms HeunSpectralTrees.coeffZ_add

#check HeunSpectralTrees.coeffZ_sub
#print HeunSpectralTrees.coeffZ_sub
#print axioms HeunSpectralTrees.coeffZ_sub

#check HeunSpectralTrees.coeffZ_mul_X_pow
#print HeunSpectralTrees.coeffZ_mul_X_pow
#print axioms HeunSpectralTrees.coeffZ_mul_X_pow

#check HeunSpectralTrees.coeffZ_derivative_term
#print HeunSpectralTrees.coeffZ_derivative_term
#print axioms HeunSpectralTrees.coeffZ_derivative_term

#check HeunSpectralTrees.Operator.shifts
#print HeunSpectralTrees.Operator.shifts
#print axioms HeunSpectralTrees.Operator.shifts

#check HeunSpectralTrees.Operator.entry
#print HeunSpectralTrees.Operator.entry
#print axioms HeunSpectralTrees.Operator.entry

#check HeunSpectralTrees.Operator.column
#print HeunSpectralTrees.Operator.column
#print axioms HeunSpectralTrees.Operator.column

#check HeunSpectralTrees.Operator.matrix_entry
#print HeunSpectralTrees.Operator.matrix_entry
#print axioms HeunSpectralTrees.Operator.matrix_entry

#check HeunSpectralTrees.Operator.entry_off_band
#print HeunSpectralTrees.Operator.entry_off_band
#print axioms HeunSpectralTrees.Operator.entry_off_band

#check HeunSpectralTrees.Operator.coeffZ_action
#print HeunSpectralTrees.Operator.coeffZ_action
#print axioms HeunSpectralTrees.Operator.coeffZ_action

#check HeunSpectralTrees.roots_card_matrix
#print HeunSpectralTrees.roots_card_matrix
#print axioms HeunSpectralTrees.roots_card_matrix

#check HeunSpectralTrees.det_sub_scalar
#print HeunSpectralTrees.det_sub_scalar
#print axioms HeunSpectralTrees.det_sub_scalar

#check HeunSpectralTrees.det_aeval
#print HeunSpectralTrees.det_aeval
#print axioms HeunSpectralTrees.det_aeval

#check HeunSpectralTrees.charpoly_aeval
#print HeunSpectralTrees.charpoly_aeval
#print axioms HeunSpectralTrees.charpoly_aeval

#check HeunSpectralTrees.trace_aeval
#print HeunSpectralTrees.trace_aeval
#print axioms HeunSpectralTrees.trace_aeval

#check HeunSpectralTrees.trace_power
#print HeunSpectralTrees.trace_power
#print axioms HeunSpectralTrees.trace_power

#check HeunSpectralTrees.Operator.spectral_moment
#print HeunSpectralTrees.Operator.spectral_moment
#print axioms HeunSpectralTrees.Operator.spectral_moment

#check HeunSpectralTrees.Planar.velocity_zero_at_level
#print HeunSpectralTrees.Planar.velocity_zero_at_level
#print axioms HeunSpectralTrees.Planar.velocity_zero_at_level

#check HeunSpectralTrees.Planar.moving
#print HeunSpectralTrees.Planar.moving
#print axioms HeunSpectralTrees.Planar.moving

#check HeunSpectralTrees.Planar.cancel_density
#print HeunSpectralTrees.Planar.cancel_density
#print axioms HeunSpectralTrees.Planar.cancel_density

#check HeunSpectralTrees.Planar.cancel_costs
#print HeunSpectralTrees.Planar.cancel_costs
#print axioms HeunSpectralTrees.Planar.cancel_costs

#check HeunSpectralTrees.Planar.cancel_distance
#print HeunSpectralTrees.Planar.cancel_distance
#print axioms HeunSpectralTrees.Planar.cancel_distance

#check HeunSpectralTrees.Transfer.fibre_path
#print HeunSpectralTrees.Transfer.fibre_path
#print axioms HeunSpectralTrees.Transfer.fibre_path

#check HeunSpectralTrees.Transfer.path_separates
#print HeunSpectralTrees.Transfer.path_separates
#print axioms HeunSpectralTrees.Transfer.path_separates

#check HeunSpectralTrees.Operator.translate
#print HeunSpectralTrees.Operator.translate
#print axioms HeunSpectralTrees.Operator.translate

#check HeunSpectralTrees.Operator.translate_root
#print HeunSpectralTrees.Operator.translate_root
#print axioms HeunSpectralTrees.Operator.translate_root

#check HeunSpectralTrees.Operator.translate_lambda
#print HeunSpectralTrees.Operator.translate_lambda
#print axioms HeunSpectralTrees.Operator.translate_lambda

#check HeunSpectralTrees.Operator.derivative_taylor_iterate
#print HeunSpectralTrees.Operator.derivative_taylor_iterate
#print axioms HeunSpectralTrees.Operator.derivative_taylor_iterate

#check HeunSpectralTrees.Operator.translate_differential
#print HeunSpectralTrees.Operator.translate_differential
#print axioms HeunSpectralTrees.Operator.translate_differential

#check HeunSpectralTrees.Operator.translate_action
#print HeunSpectralTrees.Operator.translate_action
#print axioms HeunSpectralTrees.Operator.translate_action

#check HeunSpectralTrees.Operator.translationEquiv
#print HeunSpectralTrees.Operator.translationEquiv
#print axioms HeunSpectralTrees.Operator.translationEquiv

#check HeunSpectralTrees.Operator.translate_charpoly
#print HeunSpectralTrees.Operator.translate_charpoly
#print axioms HeunSpectralTrees.Operator.translate_charpoly

#check HeunSpectralTrees.Operator.translate_spectralRoots
#print HeunSpectralTrees.Operator.translate_spectralRoots
#print axioms HeunSpectralTrees.Operator.translate_spectralRoots

#check HeunSpectralTrees.Selection.strictWinner
#print HeunSpectralTrees.Selection.strictWinner
#print axioms HeunSpectralTrees.Selection.strictWinner

#check HeunSpectralTrees.Selection.winner_combination
#print HeunSpectralTrees.Selection.winner_combination
#print axioms HeunSpectralTrees.Selection.winner_combination

#check HeunSpectralTrees.Selection.approach_component
#print HeunSpectralTrees.Selection.approach_component
#print axioms HeunSpectralTrees.Selection.approach_component

#check HeunSpectralTrees.Selection.fibre_closure
#print HeunSpectralTrees.Selection.fibre_closure
#print axioms HeunSpectralTrees.Selection.fibre_closure

#check HeunSpectralTrees.Selection.chart_translated_integrable
#print HeunSpectralTrees.Selection.chart_translated_integrable
#print axioms HeunSpectralTrees.Selection.chart_translated_integrable

#check HeunSpectralTrees.Selection.regField_bound
#print HeunSpectralTrees.Selection.regField_bound
#print axioms HeunSpectralTrees.Selection.regField_bound

#check HeunSpectralTrees.Selection.regPotential_bound
#print HeunSpectralTrees.Selection.regPotential_bound
#print axioms HeunSpectralTrees.Selection.regPotential_bound

#check HeunSpectralTrees.Selection.regPotential_limit
#print HeunSpectralTrees.Selection.regPotential_limit
#print axioms HeunSpectralTrees.Selection.regPotential_limit

#check HeunSpectralTrees.Selection.regField_limit
#print HeunSpectralTrees.Selection.regField_limit
#print axioms HeunSpectralTrees.Selection.regField_limit

#check HeunSpectralTrees.Selection.ChartDerivative
#print HeunSpectralTrees.Selection.ChartDerivative
#print axioms HeunSpectralTrees.Selection.ChartDerivative

#check HeunSpectralTrees.Selection.affine_chartDerivative
#print HeunSpectralTrees.Selection.affine_chartDerivative
#print axioms HeunSpectralTrees.Selection.affine_chartDerivative

#check HeunSpectralTrees.Selection.constant_of_weak_zero
#print HeunSpectralTrees.Selection.constant_of_weak_zero
#print axioms HeunSpectralTrees.Selection.constant_of_weak_zero

#check HeunSpectralTrees.Selection.chart_affine
#print HeunSpectralTrees.Selection.chart_affine
#print axioms HeunSpectralTrees.Selection.chart_affine

#check HeunSpectralTrees.Selection.chartField
#print HeunSpectralTrees.Selection.chartField
#print axioms HeunSpectralTrees.Selection.chartField

#check HeunSpectralTrees.Selection.chartPotential
#print HeunSpectralTrees.Selection.chartPotential
#print axioms HeunSpectralTrees.Selection.chartPotential

#check HeunSpectralTrees.Selection.chartField_contDiffAt
#print HeunSpectralTrees.Selection.chartField_contDiffAt
#print axioms HeunSpectralTrees.Selection.chartField_contDiffAt

#check HeunSpectralTrees.Selection.chartPotential_contDiffAt
#print HeunSpectralTrees.Selection.chartPotential_contDiffAt
#print axioms HeunSpectralTrees.Selection.chartPotential_contDiffAt

#check HeunSpectralTrees.Selection.chartPotential_derivative
#print HeunSpectralTrees.Selection.chartPotential_derivative
#print axioms HeunSpectralTrees.Selection.chartPotential_derivative

#check HeunSpectralTrees.Selection.chartField_derivative
#print HeunSpectralTrees.Selection.chartField_derivative
#print axioms HeunSpectralTrees.Selection.chartField_derivative

#check HeunSpectralTrees.Selection.chartField_barDiff
#print HeunSpectralTrees.Selection.chartField_barDiff
#print axioms HeunSpectralTrees.Selection.chartField_barDiff

#check HeunSpectralTrees.Selection.poleApprox
#print HeunSpectralTrees.Selection.poleApprox
#print axioms HeunSpectralTrees.Selection.poleApprox

#check HeunSpectralTrees.Selection.poleApprox_mass
#print HeunSpectralTrees.Selection.poleApprox_mass
#print axioms HeunSpectralTrees.Selection.poleApprox_mass

#check HeunSpectralTrees.Selection.poleApprox_scale
#print HeunSpectralTrees.Selection.poleApprox_scale
#print axioms HeunSpectralTrees.Selection.poleApprox_scale

#check HeunSpectralTrees.Selection.PositiveBarOn
#print HeunSpectralTrees.Selection.PositiveBarOn
#print axioms HeunSpectralTrees.Selection.PositiveBarOn

#check HeunSpectralTrees.Selection.smoothField
#print HeunSpectralTrees.Selection.smoothField
#print axioms HeunSpectralTrees.Selection.smoothField

#check HeunSpectralTrees.Selection.ae_smoothField
#print HeunSpectralTrees.Selection.ae_smoothField
#print axioms HeunSpectralTrees.Selection.ae_smoothField

#check HeunSpectralTrees.Selection.contDiff_smoothField
#print HeunSpectralTrees.Selection.contDiff_smoothField
#print axioms HeunSpectralTrees.Selection.contDiff_smoothField

#check HeunSpectralTrees.Selection.smoothField_derivative
#print HeunSpectralTrees.Selection.smoothField_derivative
#print axioms HeunSpectralTrees.Selection.smoothField_derivative

#check HeunSpectralTrees.Selection.smoothField_barDiff
#print HeunSpectralTrees.Selection.smoothField_barDiff
#print axioms HeunSpectralTrees.Selection.smoothField_barDiff

#check HeunSpectralTrees.Selection.top_jet_ne_zero
#print HeunSpectralTrees.Selection.top_jet_ne_zero
#print axioms HeunSpectralTrees.Selection.top_jet_ne_zero

#check HeunSpectralTrees.Selection.extremal_leading_bound
#print HeunSpectralTrees.Selection.extremal_leading_bound
#print axioms HeunSpectralTrees.Selection.extremal_leading_bound

#check HeunSpectralTrees.Selection.level_separation
#print HeunSpectralTrees.Selection.level_separation
#print axioms HeunSpectralTrees.Selection.level_separation

#check HeunSpectralTrees.Selection.zero_separation
#print HeunSpectralTrees.Selection.zero_separation
#print axioms HeunSpectralTrees.Selection.zero_separation

#check HeunSpectralTrees.Selection.unique_zero_of_levels
#print HeunSpectralTrees.Selection.unique_zero_of_levels
#print axioms HeunSpectralTrees.Selection.unique_zero_of_levels

#check HeunSpectralTrees.Selection.LeadingLine
#print HeunSpectralTrees.Selection.LeadingLine
#print axioms HeunSpectralTrees.Selection.LeadingLine

#check HeunSpectralTrees.Selection.LeadingLine.lambda_eq
#print HeunSpectralTrees.Selection.LeadingLine.lambda_eq
#print axioms HeunSpectralTrees.Selection.LeadingLine.lambda_eq

#check HeunSpectralTrees.Selection.LeadingLine.differential_eq
#print HeunSpectralTrees.Selection.LeadingLine.differential_eq
#print axioms HeunSpectralTrees.Selection.LeadingLine.differential_eq

#check HeunSpectralTrees.Selection.LeadingLine.action_eq
#print HeunSpectralTrees.Selection.LeadingLine.action_eq
#print axioms HeunSpectralTrees.Selection.LeadingLine.action_eq

#check HeunSpectralTrees.Selection.LeadingLine.matrix_eq
#print HeunSpectralTrees.Selection.LeadingLine.matrix_eq
#print axioms HeunSpectralTrees.Selection.LeadingLine.matrix_eq

#check HeunSpectralTrees.Selection.pencil
#print HeunSpectralTrees.Selection.pencil
#print axioms HeunSpectralTrees.Selection.pencil

#check HeunSpectralTrees.Selection.pencil_degree
#print HeunSpectralTrees.Selection.pencil_degree
#print axioms HeunSpectralTrees.Selection.pencil_degree

#check HeunSpectralTrees.Selection.eval_pencil
#print HeunSpectralTrees.Selection.eval_pencil
#print axioms HeunSpectralTrees.Selection.eval_pencil

#check HeunSpectralTrees.Selection.LeadingLine.charpoly_eval
#print HeunSpectralTrees.Selection.LeadingLine.charpoly_eval
#print axioms HeunSpectralTrees.Selection.LeadingLine.charpoly_eval

#check HeunSpectralTrees.Selection.variationScale
#print HeunSpectralTrees.Selection.variationScale
#print axioms HeunSpectralTrees.Selection.variationScale

#check HeunSpectralTrees.Selection.partial_fraction_variation
#print HeunSpectralTrees.Selection.partial_fraction_variation
#print axioms HeunSpectralTrees.Selection.partial_fraction_variation

#check HeunSpectralTrees.Selection.variation_identity
#print HeunSpectralTrees.Selection.variation_identity
#print axioms HeunSpectralTrees.Selection.variation_identity

#check HeunSpectralTrees.Selection.contDiffAt_slopeLog
#print HeunSpectralTrees.Selection.contDiffAt_slopeLog
#print axioms HeunSpectralTrees.Selection.contDiffAt_slopeLog

#check HeunSpectralTrees.Selection.slopeLog_test
#print HeunSpectralTrees.Selection.slopeLog_test
#print axioms HeunSpectralTrees.Selection.slopeLog_test

#check HeunSpectralTrees.Selection.barDiff_outside
#print HeunSpectralTrees.Selection.barDiff_outside
#print axioms HeunSpectralTrees.Selection.barDiff_outside

#check HeunSpectralTrees.Selection.integrable_barDiff
#print HeunSpectralTrees.Selection.integrable_barDiff
#print axioms HeunSpectralTrees.Selection.integrable_barDiff

#check HeunSpectralTrees.Selection.test_pass
#print HeunSpectralTrees.Selection.test_pass
#print axioms HeunSpectralTrees.Selection.test_pass

#check HeunSpectralTrees.Selection.zeroMeasure
#print HeunSpectralTrees.Selection.zeroMeasure
#print axioms HeunSpectralTrees.Selection.zeroMeasure

#check HeunSpectralTrees.Selection.zeroMeasure_eq
#print HeunSpectralTrees.Selection.zeroMeasure_eq
#print axioms HeunSpectralTrees.Selection.zeroMeasure_eq

#check HeunSpectralTrees.Selection.zeroMeasure_jet_eq
#print HeunSpectralTrees.Selection.zeroMeasure_jet_eq
#print axioms HeunSpectralTrees.Selection.zeroMeasure_jet_eq

#check HeunSpectralTrees.Selection.cauchy
#print HeunSpectralTrees.Selection.cauchy
#print axioms HeunSpectralTrees.Selection.cauchy

#check HeunSpectralTrees.Selection.logKernel
#print HeunSpectralTrees.Selection.logKernel
#print axioms HeunSpectralTrees.Selection.logKernel

#check HeunSpectralTrees.Selection.cauchy_zeroMeasure
#print HeunSpectralTrees.Selection.cauchy_zeroMeasure
#print axioms HeunSpectralTrees.Selection.cauchy_zeroMeasure

#check HeunSpectralTrees.Selection.integral_real_pointMasses
#print HeunSpectralTrees.Selection.integral_real_pointMasses
#print axioms HeunSpectralTrees.Selection.integral_real_pointMasses

#check HeunSpectralTrees.Selection.logKernel_zeroMeasure
#print HeunSpectralTrees.Selection.logKernel_zeroMeasure
#print axioms HeunSpectralTrees.Selection.logKernel_zeroMeasure

#check HeunSpectralTrees.Selection.ae_eval_ne_zero
#print HeunSpectralTrees.Selection.ae_eval_ne_zero
#print axioms HeunSpectralTrees.Selection.ae_eval_ne_zero

#check HeunSpectralTrees.Selection.ae_jet_ne_zero
#print HeunSpectralTrees.Selection.ae_jet_ne_zero
#print axioms HeunSpectralTrees.Selection.ae_jet_ne_zero

#check HeunSpectralTrees.Selection.tendsto_natDegree_jet
#print HeunSpectralTrees.Selection.tendsto_natDegree_jet
#print axioms HeunSpectralTrees.Selection.tendsto_natDegree_jet

#check HeunSpectralTrees.Finite.Low.block_01
#print HeunSpectralTrees.Finite.Low.block_01
#print axioms HeunSpectralTrees.Finite.Low.block_01

#check HeunSpectralTrees.Finite.High.Interval.cast_min
#print HeunSpectralTrees.Finite.High.Interval.cast_min
#print axioms HeunSpectralTrees.Finite.High.Interval.cast_min

#check HeunSpectralTrees.Finite.High.Interval.cast_max
#print HeunSpectralTrees.Finite.High.Interval.cast_max
#print axioms HeunSpectralTrees.Finite.High.Interval.cast_max

#check HeunSpectralTrees.Finite.High.Interval.Covers.top
#print HeunSpectralTrees.Finite.High.Interval.Covers.top
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.top

#check HeunSpectralTrees.Finite.High.Interval.Covers.bot
#print HeunSpectralTrees.Finite.High.Interval.Covers.bot
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.bot

#check HeunSpectralTrees.Finite.High.Interval.Covers.bound
#print HeunSpectralTrees.Finite.High.Interval.Covers.bound
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.bound

#check HeunSpectralTrees.Finite.High.Interval.unit_covers
#print HeunSpectralTrees.Finite.High.Interval.unit_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.unit_covers

#check HeunSpectralTrees.Finite.High.Interval.Covers.unit
#print HeunSpectralTrees.Finite.High.Interval.Covers.unit
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.unit

#check HeunSpectralTrees.Finite.High.Interval.Covers.lo_zero
#print HeunSpectralTrees.Finite.High.Interval.Covers.lo_zero
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.lo_zero

#check HeunSpectralTrees.Finite.High.Interval.Covers.hi_nonneg
#print HeunSpectralTrees.Finite.High.Interval.Covers.hi_nonneg
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.hi_nonneg

#check HeunSpectralTrees.Finite.High.Interval.Covers.hi_pos
#print HeunSpectralTrees.Finite.High.Interval.Covers.hi_pos
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.hi_pos

#check HeunSpectralTrees.Finite.High.Interval.Covers.pos
#print HeunSpectralTrees.Finite.High.Interval.Covers.pos
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.pos

#check HeunSpectralTrees.Finite.High.Interval.Covers.div_lower
#print HeunSpectralTrees.Finite.High.Interval.Covers.div_lower
#print axioms HeunSpectralTrees.Finite.High.Interval.Covers.div_lower

#check HeunSpectralTrees.Finite.High.Interval.mid_covers
#print HeunSpectralTrees.Finite.High.Interval.mid_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.mid_covers

#check HeunSpectralTrees.Finite.High.Coefficients.positiveFraction_le
#print HeunSpectralTrees.Finite.High.Coefficients.positiveFraction_le
#print axioms HeunSpectralTrees.Finite.High.Coefficients.positiveFraction_le

#check HeunSpectralTrees.Finite.High.Coefficients.polynomialPart_covers
#print HeunSpectralTrees.Finite.High.Coefficients.polynomialPart_covers
#print axioms HeunSpectralTrees.Finite.High.Coefficients.polynomialPart_covers

#check HeunSpectralTrees.Finite.High.Box.y
#print HeunSpectralTrees.Finite.High.Box.y
#print axioms HeunSpectralTrees.Finite.High.Box.y

#check HeunSpectralTrees.Finite.High.Box.r'
#print HeunSpectralTrees.Finite.High.Box.r'
#print axioms HeunSpectralTrees.Finite.High.Box.r'

#check HeunSpectralTrees.Finite.High.Box.r
#print HeunSpectralTrees.Finite.High.Box.r
#print axioms HeunSpectralTrees.Finite.High.Box.r

#check HeunSpectralTrees.Finite.High.Box.ρ'
#print HeunSpectralTrees.Finite.High.Box.ρ'
#print axioms HeunSpectralTrees.Finite.High.Box.ρ'

#check HeunSpectralTrees.Finite.High.Box.ρ
#print HeunSpectralTrees.Finite.High.Box.ρ
#print axioms HeunSpectralTrees.Finite.High.Box.ρ

#check HeunSpectralTrees.Finite.High.Box.t₁
#print HeunSpectralTrees.Finite.High.Box.t₁
#print axioms HeunSpectralTrees.Finite.High.Box.t₁

#check HeunSpectralTrees.Finite.High.Box.t₂
#print HeunSpectralTrees.Finite.High.Box.t₂
#print axioms HeunSpectralTrees.Finite.High.Box.t₂

#check HeunSpectralTrees.Finite.High.Box.t
#print HeunSpectralTrees.Finite.High.Box.t
#print axioms HeunSpectralTrees.Finite.High.Box.t

#check HeunSpectralTrees.Finite.High.Box.xp
#print HeunSpectralTrees.Finite.High.Box.xp
#print axioms HeunSpectralTrees.Finite.High.Box.xp

#check HeunSpectralTrees.Finite.High.Box.cap
#print HeunSpectralTrees.Finite.High.Box.cap
#print axioms HeunSpectralTrees.Finite.High.Box.cap

#check HeunSpectralTrees.Finite.High.Box.rl
#print HeunSpectralTrees.Finite.High.Box.rl
#print axioms HeunSpectralTrees.Finite.High.Box.rl

#check HeunSpectralTrees.Finite.High.Box.bounded
#print HeunSpectralTrees.Finite.High.Box.bounded
#print axioms HeunSpectralTrees.Finite.High.Box.bounded

#check HeunSpectralTrees.Finite.High.Box.R
#print HeunSpectralTrees.Finite.High.Box.R
#print axioms HeunSpectralTrees.Finite.High.Box.R

#check HeunSpectralTrees.Finite.High.Box.G'
#print HeunSpectralTrees.Finite.High.Box.G'
#print axioms HeunSpectralTrees.Finite.High.Box.G'

#check HeunSpectralTrees.Finite.High.Box.G
#print HeunSpectralTrees.Finite.High.Box.G
#print axioms HeunSpectralTrees.Finite.High.Box.G

#check HeunSpectralTrees.Finite.High.Box.H
#print HeunSpectralTrees.Finite.High.Box.H
#print axioms HeunSpectralTrees.Finite.High.Box.H

#check HeunSpectralTrees.Finite.High.Box.u
#print HeunSpectralTrees.Finite.High.Box.u
#print axioms HeunSpectralTrees.Finite.High.Box.u

#check HeunSpectralTrees.Finite.High.Box.F
#print HeunSpectralTrees.Finite.High.Box.F
#print axioms HeunSpectralTrees.Finite.High.Box.F

#check HeunSpectralTrees.Finite.High.Box.b
#print HeunSpectralTrees.Finite.High.Box.b
#print axioms HeunSpectralTrees.Finite.High.Box.b

#check HeunSpectralTrees.Finite.High.Box.W
#print HeunSpectralTrees.Finite.High.Box.W
#print axioms HeunSpectralTrees.Finite.High.Box.W

#check HeunSpectralTrees.Finite.High.Box.g
#print HeunSpectralTrees.Finite.High.Box.g
#print axioms HeunSpectralTrees.Finite.High.Box.g

#check HeunSpectralTrees.Finite.High.Box.Y
#print HeunSpectralTrees.Finite.High.Box.Y
#print axioms HeunSpectralTrees.Finite.High.Box.Y

#check HeunSpectralTrees.Finite.High.Box.U
#print HeunSpectralTrees.Finite.High.Box.U
#print axioms HeunSpectralTrees.Finite.High.Box.U

#check HeunSpectralTrees.Finite.High.Box.V₀
#print HeunSpectralTrees.Finite.High.Box.V₀
#print axioms HeunSpectralTrees.Finite.High.Box.V₀

#check HeunSpectralTrees.Finite.High.Box.pi
#print HeunSpectralTrees.Finite.High.Box.pi
#print axioms HeunSpectralTrees.Finite.High.Box.pi

#check HeunSpectralTrees.Finite.High.Box.V
#print HeunSpectralTrees.Finite.High.Box.V
#print axioms HeunSpectralTrees.Finite.High.Box.V

#check HeunSpectralTrees.Finite.High.Box.L
#print HeunSpectralTrees.Finite.High.Box.L
#print axioms HeunSpectralTrees.Finite.High.Box.L

#check HeunSpectralTrees.Finite.High.Box.M
#print HeunSpectralTrees.Finite.High.Box.M
#print axioms HeunSpectralTrees.Finite.High.Box.M

#check HeunSpectralTrees.Finite.High.Box.MC
#print HeunSpectralTrees.Finite.High.Box.MC
#print axioms HeunSpectralTrees.Finite.High.Box.MC

#check HeunSpectralTrees.Finite.High.Box.mixed
#print HeunSpectralTrees.Finite.High.Box.mixed
#print axioms HeunSpectralTrees.Finite.High.Box.mixed

#check HeunSpectralTrees.Finite.High.Box.quad
#print HeunSpectralTrees.Finite.High.Box.quad
#print axioms HeunSpectralTrees.Finite.High.Box.quad

#check HeunSpectralTrees.Finite.High.Box.iy
#print HeunSpectralTrees.Finite.High.Box.iy
#print axioms HeunSpectralTrees.Finite.High.Box.iy

#check HeunSpectralTrees.Finite.High.Box.sy₀
#print HeunSpectralTrees.Finite.High.Box.sy₀
#print axioms HeunSpectralTrees.Finite.High.Box.sy₀

#check HeunSpectralTrees.Finite.High.Box.ty₀
#print HeunSpectralTrees.Finite.High.Box.ty₀
#print axioms HeunSpectralTrees.Finite.High.Box.ty₀

#check HeunSpectralTrees.Finite.High.Box.sy₁
#print HeunSpectralTrees.Finite.High.Box.sy₁
#print axioms HeunSpectralTrees.Finite.High.Box.sy₁

#check HeunSpectralTrees.Finite.High.Box.sy
#print HeunSpectralTrees.Finite.High.Box.sy
#print axioms HeunSpectralTrees.Finite.High.Box.sy

#check HeunSpectralTrees.Finite.High.Box.ty
#print HeunSpectralTrees.Finite.High.Box.ty
#print axioms HeunSpectralTrees.Finite.High.Box.ty

#check HeunSpectralTrees.Finite.High.Box.r₀
#print HeunSpectralTrees.Finite.High.Box.r₀
#print axioms HeunSpectralTrees.Finite.High.Box.r₀

#check HeunSpectralTrees.Finite.High.Box.r₁
#print HeunSpectralTrees.Finite.High.Box.r₁
#print axioms HeunSpectralTrees.Finite.High.Box.r₁

#check HeunSpectralTrees.Finite.High.Box.r₂
#print HeunSpectralTrees.Finite.High.Box.r₂
#print axioms HeunSpectralTrees.Finite.High.Box.r₂

#check HeunSpectralTrees.Finite.High.Box.cost
#print HeunSpectralTrees.Finite.High.Box.cost
#print axioms HeunSpectralTrees.Finite.High.Box.cost

#check HeunSpectralTrees.Finite.High.Box.w
#print HeunSpectralTrees.Finite.High.Box.w
#print axioms HeunSpectralTrees.Finite.High.Box.w

#check HeunSpectralTrees.Finite.High.Box.left
#print HeunSpectralTrees.Finite.High.Box.left
#print axioms HeunSpectralTrees.Finite.High.Box.left

#check HeunSpectralTrees.Finite.High.Box.q
#print HeunSpectralTrees.Finite.High.Box.q
#print axioms HeunSpectralTrees.Finite.High.Box.q

#check HeunSpectralTrees.Finite.High.Box.poly
#print HeunSpectralTrees.Finite.High.Box.poly
#print axioms HeunSpectralTrees.Finite.High.Box.poly

#check HeunSpectralTrees.Finite.High.Box.err
#print HeunSpectralTrees.Finite.High.Box.err
#print axioms HeunSpectralTrees.Finite.High.Box.err

#check HeunSpectralTrees.Finite.High.Box.pos
#print HeunSpectralTrees.Finite.High.Box.pos
#print axioms HeunSpectralTrees.Finite.High.Box.pos

#check HeunSpectralTrees.Finite.High.Box.extra
#print HeunSpectralTrees.Finite.High.Box.extra
#print axioms HeunSpectralTrees.Finite.High.Box.extra

#check HeunSpectralTrees.Finite.High.Box.margin
#print HeunSpectralTrees.Finite.High.Box.margin
#print axioms HeunSpectralTrees.Finite.High.Box.margin

#check HeunSpectralTrees.Finite.High.Box.stages
#print HeunSpectralTrees.Finite.High.Box.stages
#print axioms HeunSpectralTrees.Finite.High.Box.stages

#check HeunSpectralTrees.Finite.Low.phaseAngle
#print HeunSpectralTrees.Finite.Low.phaseAngle
#print axioms HeunSpectralTrees.Finite.Low.phaseAngle

#check HeunSpectralTrees.Finite.Low.area
#print HeunSpectralTrees.Finite.Low.area
#print axioms HeunSpectralTrees.Finite.Low.area

#check HeunSpectralTrees.Finite.Low.merge_area
#print HeunSpectralTrees.Finite.Low.merge_area
#print axioms HeunSpectralTrees.Finite.Low.merge_area

#check HeunSpectralTrees.Finite.Low.area_three
#print HeunSpectralTrees.Finite.Low.area_three
#print axioms HeunSpectralTrees.Finite.Low.area_three

#check HeunSpectralTrees.Finite.Low.area_four
#print HeunSpectralTrees.Finite.Low.area_four
#print axioms HeunSpectralTrees.Finite.Low.area_four

#check HeunSpectralTrees.Finite.Low.short_closed
#print HeunSpectralTrees.Finite.Low.short_closed
#print axioms HeunSpectralTrees.Finite.Low.short_closed

#check HeunSpectralTrees.Finite.Low.adjacent_halfplane
#print HeunSpectralTrees.Finite.Low.adjacent_halfplane
#print axioms HeunSpectralTrees.Finite.Low.adjacent_halfplane

#check HeunSpectralTrees.Finite.Low.orders_size
#print HeunSpectralTrees.Finite.Low.orders_size
#print axioms HeunSpectralTrees.Finite.Low.orders_size

#check HeunSpectralTrees.Finite.Low.moves_size
#print HeunSpectralTrees.Finite.Low.moves_size
#print axioms HeunSpectralTrees.Finite.Low.moves_size

#check HeunSpectralTrees.Finite.Low.signs_size
#print HeunSpectralTrees.Finite.Low.signs_size
#print axioms HeunSpectralTrees.Finite.Low.signs_size

#check HeunSpectralTrees.Finite.Low.forms_size
#print HeunSpectralTrees.Finite.Low.forms_size
#print axioms HeunSpectralTrees.Finite.Low.forms_size

#check HeunSpectralTrees.Finite.Low.form_report_count
#print HeunSpectralTrees.Finite.Low.form_report_count
#print axioms HeunSpectralTrees.Finite.Low.form_report_count

#check HeunSpectralTrees.Finite.Low.audit_count
#print HeunSpectralTrees.Finite.Low.audit_count
#print axioms HeunSpectralTrees.Finite.Low.audit_count

#check HeunSpectralTrees.Finite.Low.all_entries_count
#print HeunSpectralTrees.Finite.Low.all_entries_count
#print axioms HeunSpectralTrees.Finite.Low.all_entries_count

#check HeunSpectralTrees.Finite.Low.phase
#print HeunSpectralTrees.Finite.Low.phase
#print axioms HeunSpectralTrees.Finite.Low.phase

#check HeunSpectralTrees.Finite.Low.evalTerm
#print HeunSpectralTrees.Finite.Low.evalTerm
#print axioms HeunSpectralTrees.Finite.Low.evalTerm

#check HeunSpectralTrees.Finite.Low.evalColumn
#print HeunSpectralTrees.Finite.Low.evalColumn
#print axioms HeunSpectralTrees.Finite.Low.evalColumn

#check HeunSpectralTrees.Finite.Low.period
#print HeunSpectralTrees.Finite.Low.period
#print axioms HeunSpectralTrees.Finite.Low.period

#check HeunSpectralTrees.Finite.Low.eval_atom
#print HeunSpectralTrees.Finite.Low.eval_atom
#print axioms HeunSpectralTrees.Finite.Low.eval_atom

#check HeunSpectralTrees.Finite.Low.eval_cross
#print HeunSpectralTrees.Finite.Low.eval_cross
#print axioms HeunSpectralTrees.Finite.Low.eval_cross

#check HeunSpectralTrees.Finite.Low.eval_H
#print HeunSpectralTrees.Finite.Low.eval_H
#print axioms HeunSpectralTrees.Finite.Low.eval_H

#check HeunSpectralTrees.Finite.Low.quadratic_identity
#print HeunSpectralTrees.Finite.Low.quadratic_identity
#print axioms HeunSpectralTrees.Finite.Low.quadratic_identity

#check HeunSpectralTrees.Finite.Low.strict_of_coefficients
#print HeunSpectralTrees.Finite.Low.strict_of_coefficients
#print axioms HeunSpectralTrees.Finite.Low.strict_of_coefficients

#check HeunSpectralTrees.Finite.Low.all_coefficients
#print HeunSpectralTrees.Finite.Low.all_coefficients
#print axioms HeunSpectralTrees.Finite.Low.all_coefficients

#check HeunSpectralTrees.Finite.Low.sign_zero
#print HeunSpectralTrees.Finite.Low.sign_zero
#print axioms HeunSpectralTrees.Finite.Low.sign_zero

#check HeunSpectralTrees.Finite.Low.coefficient
#print HeunSpectralTrees.Finite.Low.coefficient
#print axioms HeunSpectralTrees.Finite.Low.coefficient

#check HeunSpectralTrees.Finite.Low.val_H
#print HeunSpectralTrees.Finite.Low.val_H
#print axioms HeunSpectralTrees.Finite.Low.val_H

#check HeunSpectralTrees.Finite.Low.realSign
#print HeunSpectralTrees.Finite.Low.realSign
#print axioms HeunSpectralTrees.Finite.Low.realSign

#check HeunSpectralTrees.Finite.Low.real_sign_matrix
#print HeunSpectralTrees.Finite.Low.real_sign_matrix
#print axioms HeunSpectralTrees.Finite.Low.real_sign_matrix

#check HeunSpectralTrees.Finite.Low.jump
#print HeunSpectralTrees.Finite.Low.jump
#print axioms HeunSpectralTrees.Finite.Low.jump

#check HeunSpectralTrees.Finite.Low.swapLog
#print HeunSpectralTrees.Finite.Low.swapLog
#print axioms HeunSpectralTrees.Finite.Low.swapLog

#check HeunSpectralTrees.Finite.Low.jump_exp
#print HeunSpectralTrees.Finite.Low.jump_exp
#print axioms HeunSpectralTrees.Finite.Low.jump_exp

#check HeunSpectralTrees.Finite.Low.swapLog_exp
#print HeunSpectralTrees.Finite.Low.swapLog_exp
#print axioms HeunSpectralTrees.Finite.Low.swapLog_exp

#check HeunSpectralTrees.Finite.Low.swapLog_continuous
#print HeunSpectralTrees.Finite.Low.swapLog_continuous
#print axioms HeunSpectralTrees.Finite.Low.swapLog_continuous

#check HeunSpectralTrees.Finite.edge
#print HeunSpectralTrees.Finite.edge
#print axioms HeunSpectralTrees.Finite.edge

#check HeunSpectralTrees.Finite.chord
#print HeunSpectralTrees.Finite.chord
#print axioms HeunSpectralTrees.Finite.chord

#check HeunSpectralTrees.Finite.side
#print HeunSpectralTrees.Finite.side
#print axioms HeunSpectralTrees.Finite.side

#check HeunSpectralTrees.Finite.side_one
#print HeunSpectralTrees.Finite.side_one
#print axioms HeunSpectralTrees.Finite.side_one

#check HeunSpectralTrees.Finite.side_end
#print HeunSpectralTrees.Finite.side_end
#print axioms HeunSpectralTrees.Finite.side_end

#check HeunSpectralTrees.Finite.side_step
#print HeunSpectralTrees.Finite.side_step
#print axioms HeunSpectralTrees.Finite.side_step

#check HeunSpectralTrees.Finite.Clockwise.cross
#print HeunSpectralTrees.Finite.Clockwise.cross
#print axioms HeunSpectralTrees.Finite.Clockwise.cross

#check HeunSpectralTrees.Finite.side_negative
#print HeunSpectralTrees.Finite.side_negative
#print axioms HeunSpectralTrees.Finite.side_negative

#check HeunSpectralTrees.Finite.regular_sum
#print HeunSpectralTrees.Finite.regular_sum
#print axioms HeunSpectralTrees.Finite.regular_sum

#check HeunSpectralTrees.Finite.total_turn
#print HeunSpectralTrees.Finite.total_turn
#print axioms HeunSpectralTrees.Finite.total_turn

#check HeunSpectralTrees.Finite.turns_scale
#print HeunSpectralTrees.Finite.turns_scale
#print axioms HeunSpectralTrees.Finite.turns_scale

#check HeunSpectralTrees.Finite.seam_turns
#print HeunSpectralTrees.Finite.seam_turns
#print axioms HeunSpectralTrees.Finite.seam_turns

#check HeunSpectralTrees.Phase.split_mass
#print HeunSpectralTrees.Phase.split_mass
#print axioms HeunSpectralTrees.Phase.split_mass

#check HeunSpectralTrees.Phase.mass_bound
#print HeunSpectralTrees.Phase.mass_bound
#print axioms HeunSpectralTrees.Phase.mass_bound

#check HeunSpectralTrees.Phase.wave_diameter
#print HeunSpectralTrees.Phase.wave_diameter
#print axioms HeunSpectralTrees.Phase.wave_diameter

#check HeunSpectralTrees.Phase.wave_origin
#print HeunSpectralTrees.Phase.wave_origin
#print axioms HeunSpectralTrees.Phase.wave_origin

#check HeunSpectralTrees.Phase.inhomogeneous
#print HeunSpectralTrees.Phase.inhomogeneous
#print axioms HeunSpectralTrees.Phase.inhomogeneous

#check HeunSpectralTrees.Phase.LinearArc
#print HeunSpectralTrees.Phase.LinearArc
#print axioms HeunSpectralTrees.Phase.LinearArc

#check HeunSpectralTrees.Phase.Slabs
#print HeunSpectralTrees.Phase.Slabs
#print axioms HeunSpectralTrees.Phase.Slabs

#check HeunSpectralTrees.Phase.segment_area
#print HeunSpectralTrees.Phase.segment_area
#print axioms HeunSpectralTrees.Phase.segment_area

#check HeunSpectralTrees.Phase.endpoints
#print HeunSpectralTrees.Phase.endpoints
#print axioms HeunSpectralTrees.Phase.endpoints

#check HeunSpectralTrees.Phase.segment_velocity
#print HeunSpectralTrees.Phase.segment_velocity
#print axioms HeunSpectralTrees.Phase.segment_velocity

#check HeunSpectralTrees.Phase.transport_endpoints
#print HeunSpectralTrees.Phase.transport_endpoints
#print axioms HeunSpectralTrees.Phase.transport_endpoints

#check HeunSpectralTrees.Phase.wave_sinc
#print HeunSpectralTrees.Phase.wave_sinc
#print axioms HeunSpectralTrees.Phase.wave_sinc

#check HeunSpectralTrees.Phase.wave_conj
#print HeunSpectralTrees.Phase.wave_conj
#print axioms HeunSpectralTrees.Phase.wave_conj

#check HeunSpectralTrees.Phase.wave_deriv
#print HeunSpectralTrees.Phase.wave_deriv
#print axioms HeunSpectralTrees.Phase.wave_deriv

#check HeunSpectralTrees.Velocity.cut
#print HeunSpectralTrees.Velocity.cut
#print axioms HeunSpectralTrees.Velocity.cut

#check HeunSpectralTrees.Velocity.cut_zero
#print HeunSpectralTrees.Velocity.cut_zero
#print axioms HeunSpectralTrees.Velocity.cut_zero

#check HeunSpectralTrees.Velocity.cut_next
#print HeunSpectralTrees.Velocity.cut_next
#print axioms HeunSpectralTrees.Velocity.cut_next

#check HeunSpectralTrees.Velocity.cut_last
#print HeunSpectralTrees.Velocity.cut_last
#print axioms HeunSpectralTrees.Velocity.cut_last

#check HeunSpectralTrees.Velocity.cut_nonneg
#print HeunSpectralTrees.Velocity.cut_nonneg
#print axioms HeunSpectralTrees.Velocity.cut_nonneg

#check HeunSpectralTrees.Velocity.cut_le_sum
#print HeunSpectralTrees.Velocity.cut_le_sum
#print axioms HeunSpectralTrees.Velocity.cut_le_sum

#check HeunSpectralTrees.Velocity.cut_le_cut
#print HeunSpectralTrees.Velocity.cut_le_cut
#print axioms HeunSpectralTrees.Velocity.cut_le_cut

#check HeunSpectralTrees.Velocity.cover
#print HeunSpectralTrees.Velocity.cover
#print axioms HeunSpectralTrees.Velocity.cover

#check HeunSpectralTrees.Velocity.turn_pos
#print HeunSpectralTrees.Velocity.turn_pos
#print axioms HeunSpectralTrees.Velocity.turn_pos

#check HeunSpectralTrees.Velocity.wrap
#print HeunSpectralTrees.Velocity.wrap
#print axioms HeunSpectralTrees.Velocity.wrap

#check HeunSpectralTrees.Velocity.wrap_period
#print HeunSpectralTrees.Velocity.wrap_period
#print axioms HeunSpectralTrees.Velocity.wrap_period

#check HeunSpectralTrees.Velocity.wrap_cont
#print HeunSpectralTrees.Velocity.wrap_cont
#print axioms HeunSpectralTrees.Velocity.wrap_cont

#check HeunSpectralTrees.Velocity.wrap_apply
#print HeunSpectralTrees.Velocity.wrap_apply
#print axioms HeunSpectralTrees.Velocity.wrap_apply

#check HeunSpectralTrees.Velocity.shift_right
#print HeunSpectralTrees.Velocity.shift_right
#print axioms HeunSpectralTrees.Velocity.shift_right

#check HeunSpectralTrees.Velocity.compare
#print HeunSpectralTrees.Velocity.compare
#print axioms HeunSpectralTrees.Velocity.compare

#check HeunSpectralTrees.Velocity.gap
#print HeunSpectralTrees.Velocity.gap
#print axioms HeunSpectralTrees.Velocity.gap

#check HeunSpectralTrees.Velocity.primitive
#print HeunSpectralTrees.Velocity.primitive
#print axioms HeunSpectralTrees.Velocity.primitive

#check HeunSpectralTrees.Velocity.dprimitive
#print HeunSpectralTrees.Velocity.dprimitive
#print axioms HeunSpectralTrees.Velocity.dprimitive

#check HeunSpectralTrees.Velocity.range_points
#print HeunSpectralTrees.Velocity.range_points
#print axioms HeunSpectralTrees.Velocity.range_points

#check HeunSpectralTrees.Velocity.occupancy
#print HeunSpectralTrees.Velocity.occupancy
#print axioms HeunSpectralTrees.Velocity.occupancy

#check HeunSpectralTrees.Velocity.turn
#print HeunSpectralTrees.Velocity.turn
#print axioms HeunSpectralTrees.Velocity.turn

#check HeunSpectralTrees.Velocity.Regular
#print HeunSpectralTrees.Velocity.Regular
#print axioms HeunSpectralTrees.Velocity.Regular

#check HeunSpectralTrees.Velocity.cont
#print HeunSpectralTrees.Velocity.cont
#print axioms HeunSpectralTrees.Velocity.cont

#check HeunSpectralTrees.Velocity.mem_turn
#print HeunSpectralTrees.Velocity.mem_turn
#print axioms HeunSpectralTrees.Velocity.mem_turn

#check HeunSpectralTrees.Velocity.int_angle
#print HeunSpectralTrees.Velocity.int_angle
#print axioms HeunSpectralTrees.Velocity.int_angle

#check HeunSpectralTrees.Velocity.mean_turn
#print HeunSpectralTrees.Velocity.mean_turn
#print axioms HeunSpectralTrees.Velocity.mean_turn

#check HeunSpectralTrees.LowRadial.Arm.integrable_eval
#print HeunSpectralTrees.LowRadial.Arm.integrable_eval
#print axioms HeunSpectralTrees.LowRadial.Arm.integrable_eval

#check HeunSpectralTrees.LowRadial.Arm.eval_partialSum
#print HeunSpectralTrees.LowRadial.Arm.eval_partialSum
#print axioms HeunSpectralTrees.LowRadial.Arm.eval_partialSum

#check HeunSpectralTrees.LowRadial.Arm.eval_uniform
#print HeunSpectralTrees.LowRadial.Arm.eval_uniform
#print axioms HeunSpectralTrees.LowRadial.Arm.eval_uniform

#check HeunSpectralTrees.LowRadial.Vanishes
#print HeunSpectralTrees.LowRadial.Vanishes
#print axioms HeunSpectralTrees.LowRadial.Vanishes

#check HeunSpectralTrees.LowRadial.holomorphic_tests
#print HeunSpectralTrees.LowRadial.holomorphic_tests
#print axioms HeunSpectralTrees.LowRadial.holomorphic_tests

#check HeunSpectralTrees.LowRadial.Arm.response
#print HeunSpectralTrees.LowRadial.Arm.response
#print axioms HeunSpectralTrees.LowRadial.Arm.response

#check HeunSpectralTrees.LowRadial.armDerivative
#print HeunSpectralTrees.LowRadial.armDerivative
#print axioms HeunSpectralTrees.LowRadial.armDerivative

#check HeunSpectralTrees.LowRadial.armDerivative_spec
#print HeunSpectralTrees.LowRadial.armDerivative_spec
#print axioms HeunSpectralTrees.LowRadial.armDerivative_spec

#check HeunSpectralTrees.LowRadial.Arm.variation
#print HeunSpectralTrees.LowRadial.Arm.variation
#print axioms HeunSpectralTrees.LowRadial.Arm.variation

#check HeunSpectralTrees.LowRadial.weighted_growth
#print HeunSpectralTrees.LowRadial.weighted_growth
#print axioms HeunSpectralTrees.LowRadial.weighted_growth

#check HeunSpectralTrees.LowRadial.chart_power_bound
#print HeunSpectralTrees.LowRadial.chart_power_bound
#print axioms HeunSpectralTrees.LowRadial.chart_power_bound

#check HeunSpectralTrees.LowRadial.chartRegion
#print HeunSpectralTrees.LowRadial.chartRegion
#print axioms HeunSpectralTrees.LowRadial.chartRegion

#check HeunSpectralTrees.LowRadial.crossed
#print HeunSpectralTrees.LowRadial.crossed
#print axioms HeunSpectralTrees.LowRadial.crossed

#check HeunSpectralTrees.LowRadial.crossed_open
#print HeunSpectralTrees.LowRadial.crossed_open
#print axioms HeunSpectralTrees.LowRadial.crossed_open

#check HeunSpectralTrees.LowRadial.crossed_convex
#print HeunSpectralTrees.LowRadial.crossed_convex
#print axioms HeunSpectralTrees.LowRadial.crossed_convex

#check HeunSpectralTrees.LowRadial.crossed_closed
#print HeunSpectralTrees.LowRadial.crossed_closed
#print axioms HeunSpectralTrees.LowRadial.crossed_closed

#check HeunSpectralTrees.LowRadial.chart_axis
#print HeunSpectralTrees.LowRadial.chart_axis
#print axioms HeunSpectralTrees.LowRadial.chart_axis

#check HeunSpectralTrees.LowRadial.pos_of_side
#print HeunSpectralTrees.LowRadial.pos_of_side
#print axioms HeunSpectralTrees.LowRadial.pos_of_side

#check HeunSpectralTrees.LowRadial.enter_region
#print HeunSpectralTrees.LowRadial.enter_region
#print axioms HeunSpectralTrees.LowRadial.enter_region

#check HeunSpectralTrees.LowRadial.origin_strip
#print HeunSpectralTrees.LowRadial.origin_strip
#print axioms HeunSpectralTrees.LowRadial.origin_strip

#check HeunSpectralTrees.LowRadial.slide_bounds
#print HeunSpectralTrees.LowRadial.slide_bounds
#print axioms HeunSpectralTrees.LowRadial.slide_bounds

#check HeunSpectralTrees.LowRadial.fixed_gaps
#print HeunSpectralTrees.LowRadial.fixed_gaps
#print axioms HeunSpectralTrees.LowRadial.fixed_gaps

#check HeunSpectralTrees.LowRadial.open_gaps
#print HeunSpectralTrees.LowRadial.open_gaps
#print axioms HeunSpectralTrees.LowRadial.open_gaps

#check HeunSpectralTrees.LowRadial.fewer_free
#print HeunSpectralTrees.LowRadial.fewer_free
#print axioms HeunSpectralTrees.LowRadial.fewer_free

#check HeunSpectralTrees.LowRadial.add_above
#print HeunSpectralTrees.LowRadial.add_above
#print axioms HeunSpectralTrees.LowRadial.add_above

#check HeunSpectralTrees.LowRadial.erase_perturbation
#print HeunSpectralTrees.LowRadial.erase_perturbation
#print axioms HeunSpectralTrees.LowRadial.erase_perturbation

#check HeunSpectralTrees.LowRadial.growth
#print HeunSpectralTrees.LowRadial.growth
#print axioms HeunSpectralTrees.LowRadial.growth

#check HeunSpectralTrees.LowRadial.growth_bound
#print HeunSpectralTrees.LowRadial.growth_bound
#print axioms HeunSpectralTrees.LowRadial.growth_bound

#check HeunSpectralTrees.LowRadial.no_exceptions
#print HeunSpectralTrees.LowRadial.no_exceptions
#print axioms HeunSpectralTrees.LowRadial.no_exceptions

#check HeunSpectralTrees.LowRadial.probe_away
#print HeunSpectralTrees.LowRadial.probe_away
#print axioms HeunSpectralTrees.LowRadial.probe_away

#check HeunSpectralTrees.LowRadial.pair_limit
#print HeunSpectralTrees.LowRadial.pair_limit
#print axioms HeunSpectralTrees.LowRadial.pair_limit

#check HeunSpectralTrees.LowRadial.small_probe
#print HeunSpectralTrees.LowRadial.small_probe
#print axioms HeunSpectralTrees.LowRadial.small_probe

#check HeunSpectralTrees.LowRadial.probe_integral
#print HeunSpectralTrees.LowRadial.probe_integral
#print axioms HeunSpectralTrees.LowRadial.probe_integral

#check HeunSpectralTrees.LowRadial.local_chart
#print HeunSpectralTrees.LowRadial.local_chart
#print axioms HeunSpectralTrees.LowRadial.local_chart

#check HeunSpectralTrees.LowRadial.scalar_analytic
#print HeunSpectralTrees.LowRadial.scalar_analytic
#print axioms HeunSpectralTrees.LowRadial.scalar_analytic

#check HeunSpectralTrees.LowRadial.patch_interval
#print HeunSpectralTrees.LowRadial.patch_interval
#print axioms HeunSpectralTrees.LowRadial.patch_interval

#check HeunSpectralTrees.LowRadial.move_expansion
#print HeunSpectralTrees.LowRadial.move_expansion
#print axioms HeunSpectralTrees.LowRadial.move_expansion

#check HeunSpectralTrees.LowRadial.move_sub
#print HeunSpectralTrees.LowRadial.move_sub
#print axioms HeunSpectralTrees.LowRadial.move_sub

#check HeunSpectralTrees.LowRadial.move_deriv
#print HeunSpectralTrees.LowRadial.move_deriv
#print axioms HeunSpectralTrees.LowRadial.move_deriv

#check HeunSpectralTrees.LowRadial.multiplier_pow
#print HeunSpectralTrees.LowRadial.multiplier_pow
#print axioms HeunSpectralTrees.LowRadial.multiplier_pow

#check HeunSpectralTrees.LowRadial.move_continuous
#print HeunSpectralTrees.LowRadial.move_continuous
#print axioms HeunSpectralTrees.LowRadial.move_continuous

#check HeunSpectralTrees.LowRadial.speed_continuous
#print HeunSpectralTrees.LowRadial.speed_continuous
#print axioms HeunSpectralTrees.LowRadial.speed_continuous

#check HeunSpectralTrees.LowRadial.zero_move
#print HeunSpectralTrees.LowRadial.zero_move
#print axioms HeunSpectralTrees.LowRadial.zero_move

#check HeunSpectralTrees.LowRadial.zero_multiplier
#print HeunSpectralTrees.LowRadial.zero_multiplier
#print axioms HeunSpectralTrees.LowRadial.zero_multiplier

#check HeunSpectralTrees.LowRadial.zero_change
#print HeunSpectralTrees.LowRadial.zero_change
#print axioms HeunSpectralTrees.LowRadial.zero_change

#check HeunSpectralTrees.LowRadial.lifts_mono
#print HeunSpectralTrees.LowRadial.lifts_mono
#print axioms HeunSpectralTrees.LowRadial.lifts_mono

#check HeunSpectralTrees.LowRadial.strict_step
#print HeunSpectralTrees.LowRadial.strict_step
#print axioms HeunSpectralTrees.LowRadial.strict_step

#check HeunSpectralTrees.LowRadial.full_turn
#print HeunSpectralTrees.LowRadial.full_turn
#print axioms HeunSpectralTrees.LowRadial.full_turn

#check HeunSpectralTrees.LowRadial.before_end
#print HeunSpectralTrees.LowRadial.before_end
#print axioms HeunSpectralTrees.LowRadial.before_end

#check HeunSpectralTrees.LowRadial.exp_ne_lift
#print HeunSpectralTrees.LowRadial.exp_ne_lift
#print axioms HeunSpectralTrees.LowRadial.exp_ne_lift

#check HeunSpectralTrees.LowRadial.Vertex
#print HeunSpectralTrees.LowRadial.Vertex
#print axioms HeunSpectralTrees.LowRadial.Vertex

#check HeunSpectralTrees.LowRadial.straight
#print HeunSpectralTrees.LowRadial.straight
#print axioms HeunSpectralTrees.LowRadial.straight

#check HeunSpectralTrees.LowRadial.gap_count
#print HeunSpectralTrees.LowRadial.gap_count
#print axioms HeunSpectralTrees.LowRadial.gap_count

#check HeunSpectralTrees.LowRadial.vertex_of_empty
#print HeunSpectralTrees.LowRadial.vertex_of_empty
#print axioms HeunSpectralTrees.LowRadial.vertex_of_empty

#check HeunSpectralTrees.LowRadial.two_free
#print HeunSpectralTrees.LowRadial.two_free
#print axioms HeunSpectralTrees.LowRadial.two_free

#check HeunSpectralTrees.Spatial.differenceCertificate
#print HeunSpectralTrees.Spatial.differenceCertificate
#print axioms HeunSpectralTrees.Spatial.differenceCertificate

#check HeunSpectralTrees.Spatial.difference_nonneg
#print HeunSpectralTrees.Spatial.difference_nonneg
#print axioms HeunSpectralTrees.Spatial.difference_nonneg

#check HeunSpectralTrees.Spatial.difference_identity
#print HeunSpectralTrees.Spatial.difference_identity
#print axioms HeunSpectralTrees.Spatial.difference_identity

#check HeunSpectralTrees.Spatial.difference_poly
#print HeunSpectralTrees.Spatial.difference_poly
#print axioms HeunSpectralTrees.Spatial.difference_poly

#check HeunSpectralTrees.Spatial.curvature_poly
#print HeunSpectralTrees.Spatial.curvature_poly
#print axioms HeunSpectralTrees.Spatial.curvature_poly

#check HeunSpectralTrees.Spatial.Circle.period
#print HeunSpectralTrees.Spatial.Circle.period
#print axioms HeunSpectralTrees.Spatial.Circle.period

#check HeunSpectralTrees.Spatial.Circle.fourier_angle
#print HeunSpectralTrees.Spatial.Circle.fourier_angle
#print axioms HeunSpectralTrees.Spatial.Circle.fourier_angle

#check HeunSpectralTrees.Spatial.Circle.coeff_eq
#print HeunSpectralTrees.Spatial.Circle.coeff_eq
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_eq

#check HeunSpectralTrees.Spatial.Circle.lift_eq
#print HeunSpectralTrees.Spatial.Circle.lift_eq
#print axioms HeunSpectralTrees.Spatial.Circle.lift_eq

#check HeunSpectralTrees.Spatial.Circle.parseval_sq
#print HeunSpectralTrees.Spatial.Circle.parseval_sq
#print axioms HeunSpectralTrees.Spatial.Circle.parseval_sq

#check HeunSpectralTrees.Spatial.Circle.parseval
#print HeunSpectralTrees.Spatial.Circle.parseval
#print axioms HeunSpectralTrees.Spatial.Circle.parseval

#check HeunSpectralTrees.Spatial.Circle.fundamental
#print HeunSpectralTrees.Spatial.Circle.fundamental
#print axioms HeunSpectralTrees.Spatial.Circle.fundamental

#check HeunSpectralTrees.Spatial.Circle.coeff_derivative
#print HeunSpectralTrees.Spatial.Circle.coeff_derivative
#print axioms HeunSpectralTrees.Spatial.Circle.coeff_derivative

#check HeunSpectralTrees.Spatial.curveCheck
#print HeunSpectralTrees.Spatial.curveCheck
#print axioms HeunSpectralTrees.Spatial.curveCheck

#check HeunSpectralTrees.Spatial.raw_curve
#print HeunSpectralTrees.Spatial.raw_curve
#print axioms HeunSpectralTrees.Spatial.raw_curve

#check HeunSpectralTrees.Spatial.scale_envelope
#print HeunSpectralTrees.Spatial.scale_envelope
#print axioms HeunSpectralTrees.Spatial.scale_envelope

#check HeunSpectralTrees.Spatial.curve_sound
#print HeunSpectralTrees.Spatial.curve_sound
#print axioms HeunSpectralTrees.Spatial.curve_sound

#check HeunSpectralTrees.Spatial.scale_spike_integral
#print HeunSpectralTrees.Spatial.scale_spike_integral
#print axioms HeunSpectralTrees.Spatial.scale_spike_integral

#check HeunSpectralTrees.Spatial.spike_single
#print HeunSpectralTrees.Spatial.spike_single
#print axioms HeunSpectralTrees.Spatial.spike_single

#check HeunSpectralTrees.Spatial.spike_double
#print HeunSpectralTrees.Spatial.spike_double
#print axioms HeunSpectralTrees.Spatial.spike_double

#check HeunSpectralTrees.Spatial.coord
#print HeunSpectralTrees.Spatial.coord
#print axioms HeunSpectralTrees.Spatial.coord

#check HeunSpectralTrees.Spatial.cubicAt
#print HeunSpectralTrees.Spatial.cubicAt
#print axioms HeunSpectralTrees.Spatial.cubicAt

#check HeunSpectralTrees.Spatial.majorant
#print HeunSpectralTrees.Spatial.majorant
#print axioms HeunSpectralTrees.Spatial.majorant

#check HeunSpectralTrees.Spatial.coord_spec
#print HeunSpectralTrees.Spatial.coord_spec
#print axioms HeunSpectralTrees.Spatial.coord_spec

#check HeunSpectralTrees.Spatial.cubic_left
#print HeunSpectralTrees.Spatial.cubic_left
#print axioms HeunSpectralTrees.Spatial.cubic_left

#check HeunSpectralTrees.Spatial.cubic_right
#print HeunSpectralTrees.Spatial.cubic_right
#print axioms HeunSpectralTrees.Spatial.cubic_right

#check HeunSpectralTrees.Spatial.neg_cube_deriv
#print HeunSpectralTrees.Spatial.neg_cube_deriv
#print axioms HeunSpectralTrees.Spatial.neg_cube_deriv

#check HeunSpectralTrees.Spatial.cubic_deriv
#print HeunSpectralTrees.Spatial.cubic_deriv
#print axioms HeunSpectralTrees.Spatial.cubic_deriv

#check HeunSpectralTrees.Spatial.majorant_integrable
#print HeunSpectralTrees.Spatial.majorant_integrable
#print axioms HeunSpectralTrees.Spatial.majorant_integrable

#check HeunSpectralTrees.Spatial.cell_integral
#print HeunSpectralTrees.Spatial.cell_integral
#print axioms HeunSpectralTrees.Spatial.cell_integral

#check HeunSpectralTrees.Spatial.wave_sq
#print HeunSpectralTrees.Spatial.wave_sq
#print axioms HeunSpectralTrees.Spatial.wave_sq

#check HeunSpectralTrees.Spatial.wave_neg_sq
#print HeunSpectralTrees.Spatial.wave_neg_sq
#print axioms HeunSpectralTrees.Spatial.wave_neg_sq

#check HeunSpectralTrees.Spatial.wave_join
#print HeunSpectralTrees.Spatial.wave_join
#print axioms HeunSpectralTrees.Spatial.wave_join

#check HeunSpectralTrees.Spatial.wave_join_sq
#print HeunSpectralTrees.Spatial.wave_join_sq
#print axioms HeunSpectralTrees.Spatial.wave_join_sq

#check HeunSpectralTrees.Spatial.wave_integral
#print HeunSpectralTrees.Spatial.wave_integral
#print axioms HeunSpectralTrees.Spatial.wave_integral

#check HeunSpectralTrees.LowContact.Between
#print HeunSpectralTrees.LowContact.Between
#print axioms HeunSpectralTrees.LowContact.Between

#check HeunSpectralTrees.LowContact.Between.compare
#print HeunSpectralTrees.LowContact.Between.compare
#print axioms HeunSpectralTrees.LowContact.Between.compare

#check HeunSpectralTrees.LowContact.rotated_im
#print HeunSpectralTrees.LowContact.rotated_im
#print axioms HeunSpectralTrees.LowContact.rotated_im

#check HeunSpectralTrees.LowContact.rotated_re
#print HeunSpectralTrees.LowContact.rotated_re
#print axioms HeunSpectralTrees.LowContact.rotated_re

#check HeunSpectralTrees.LowContact.phase_of_integral
#print HeunSpectralTrees.LowContact.phase_of_integral
#print axioms HeunSpectralTrees.LowContact.phase_of_integral

#check HeunSpectralTrees.LowContact.Phase.add
#print HeunSpectralTrees.LowContact.Phase.add
#print axioms HeunSpectralTrees.LowContact.Phase.add

#check HeunSpectralTrees.LowContact.Phase.sum_lt
#print HeunSpectralTrees.LowContact.Phase.sum_lt
#print axioms HeunSpectralTrees.LowContact.Phase.sum_lt

#check HeunSpectralTrees.LowContact.Phase.inv
#print HeunSpectralTrees.LowContact.Phase.inv
#print axioms HeunSpectralTrees.LowContact.Phase.inv

#check HeunSpectralTrees.LowContact.Phase.div
#print HeunSpectralTrees.LowContact.Phase.div
#print axioms HeunSpectralTrees.LowContact.Phase.div

#check HeunSpectralTrees.LowContact.Phase.plus_two
#print HeunSpectralTrees.LowContact.Phase.plus_two
#print axioms HeunSpectralTrees.LowContact.Phase.plus_two

#check HeunSpectralTrees.LowContact.Phase.minus_two
#print HeunSpectralTrees.LowContact.Phase.minus_two
#print axioms HeunSpectralTrees.LowContact.Phase.minus_two

#check HeunSpectralTrees.LowContact.Phase.arg_eq
#print HeunSpectralTrees.LowContact.Phase.arg_eq
#print axioms HeunSpectralTrees.LowContact.Phase.arg_eq

#check HeunSpectralTrees.LowContact.Phase.im_pos
#print HeunSpectralTrees.LowContact.Phase.im_pos
#print axioms HeunSpectralTrees.LowContact.Phase.im_pos

#check HeunSpectralTrees.LowContact.Phase.im_neg
#print HeunSpectralTrees.LowContact.Phase.im_neg
#print axioms HeunSpectralTrees.LowContact.Phase.im_neg

#check HeunSpectralTrees.LowContact.Phase.re_nonpos
#print HeunSpectralTrees.LowContact.Phase.re_nonpos
#print axioms HeunSpectralTrees.LowContact.Phase.re_nonpos

#check HeunSpectralTrees.LowContact.Phase.delta_pos
#print HeunSpectralTrees.LowContact.Phase.delta_pos
#print axioms HeunSpectralTrees.LowContact.Phase.delta_pos

#check HeunSpectralTrees.LowContact.Phase.delta_neg
#print HeunSpectralTrees.LowContact.Phase.delta_neg
#print axioms HeunSpectralTrees.LowContact.Phase.delta_neg

#check HeunSpectralTrees.LowContact.Hull.apexTip
#print HeunSpectralTrees.LowContact.Hull.apexTip
#print axioms HeunSpectralTrees.LowContact.Hull.apexTip

#check HeunSpectralTrees.LowContact.Hull.apexTip_re
#print HeunSpectralTrees.LowContact.Hull.apexTip_re
#print axioms HeunSpectralTrees.LowContact.Hull.apexTip_re

#check HeunSpectralTrees.LowContact.Hull.apexTip_im
#print HeunSpectralTrees.LowContact.Hull.apexTip_im
#print axioms HeunSpectralTrees.LowContact.Hull.apexTip_im

#check HeunSpectralTrees.LowContact.Hull.apexTip_gap
#print HeunSpectralTrees.LowContact.Hull.apexTip_gap
#print axioms HeunSpectralTrees.LowContact.Hull.apexTip_gap

#check HeunSpectralTrees.LowContact.Hull.W_lower
#print HeunSpectralTrees.LowContact.Hull.W_lower
#print axioms HeunSpectralTrees.LowContact.Hull.W_lower

#check HeunSpectralTrees.LowContact.Hull.tip_sine
#print HeunSpectralTrees.LowContact.Hull.tip_sine
#print axioms HeunSpectralTrees.LowContact.Hull.tip_sine

#check HeunSpectralTrees.LowContact.Hull.tip_chart
#print HeunSpectralTrees.LowContact.Hull.tip_chart
#print axioms HeunSpectralTrees.LowContact.Hull.tip_chart

#check HeunSpectralTrees.Geometry.sample_competitor
#print HeunSpectralTrees.Geometry.sample_competitor
#print axioms HeunSpectralTrees.Geometry.sample_competitor

#check HeunSpectralTrees.Geometry.splice
#print HeunSpectralTrees.Geometry.splice
#print axioms HeunSpectralTrees.Geometry.splice

#check HeunSpectralTrees.Geometry.splice_initial
#print HeunSpectralTrees.Geometry.splice_initial
#print axioms HeunSpectralTrees.Geometry.splice_initial

#check HeunSpectralTrees.Geometry.splice_parts
#print HeunSpectralTrees.Geometry.splice_parts
#print axioms HeunSpectralTrees.Geometry.splice_parts

#check HeunSpectralTrees.Geometry.splice_terminal
#print HeunSpectralTrees.Geometry.splice_terminal
#print axioms HeunSpectralTrees.Geometry.splice_terminal

#check HeunSpectralTrees.Geometry.concat_cost
#print HeunSpectralTrees.Geometry.concat_cost
#print axioms HeunSpectralTrees.Geometry.concat_cost

#check HeunSpectralTrees.Geometry.distanceTo_triangle
#print HeunSpectralTrees.Geometry.distanceTo_triangle
#print axioms HeunSpectralTrees.Geometry.distanceTo_triangle

#check HeunSpectralTrees.Geometry.heightCorrection
#print HeunSpectralTrees.Geometry.heightCorrection
#print axioms HeunSpectralTrees.Geometry.heightCorrection

#check HeunSpectralTrees.Geometry.endHeight_formula
#print HeunSpectralTrees.Geometry.endHeight_formula
#print axioms HeunSpectralTrees.Geometry.endHeight_formula

#check HeunSpectralTrees.Geometry.endFactor_regular
#print HeunSpectralTrees.Geometry.endFactor_regular
#print axioms HeunSpectralTrees.Geometry.endFactor_regular

#check HeunSpectralTrees.Geometry.correction_bound
#print HeunSpectralTrees.Geometry.correction_bound
#print axioms HeunSpectralTrees.Geometry.correction_bound

#check HeunSpectralTrees.Geometry.continuous_endHeight_outside
#print HeunSpectralTrees.Geometry.continuous_endHeight_outside
#print axioms HeunSpectralTrees.Geometry.continuous_endHeight_outside

#check HeunSpectralTrees.Geometry.turnLift
#print HeunSpectralTrees.Geometry.turnLift
#print axioms HeunSpectralTrees.Geometry.turnLift

#check HeunSpectralTrees.Geometry.turnGap
#print HeunSpectralTrees.Geometry.turnGap
#print axioms HeunSpectralTrees.Geometry.turnGap

#check HeunSpectralTrees.Geometry.turnGap_singleton
#print HeunSpectralTrees.Geometry.turnGap_singleton
#print axioms HeunSpectralTrees.Geometry.turnGap_singleton

#check HeunSpectralTrees.Geometry.winding_of_order
#print HeunSpectralTrees.Geometry.winding_of_order
#print axioms HeunSpectralTrees.Geometry.winding_of_order

#check HeunSpectralTrees.Geometry.edge_gap_limits
#print HeunSpectralTrees.Geometry.edge_gap_limits
#print axioms HeunSpectralTrees.Geometry.edge_gap_limits

#check HeunSpectralTrees.Geometry.support_tree_of_angles
#print HeunSpectralTrees.Geometry.support_tree_of_angles
#print axioms HeunSpectralTrees.Geometry.support_tree_of_angles

#check HeunSpectralTrees.Geometry.bypass_vertex
#print HeunSpectralTrees.Geometry.bypass_vertex
#print axioms HeunSpectralTrees.Geometry.bypass_vertex

#check HeunSpectralTrees.Geometry.bypass_speed
#print HeunSpectralTrees.Geometry.bypass_speed
#print axioms HeunSpectralTrees.Geometry.bypass_speed

#check HeunSpectralTrees.Geometry.bypass_leg
#print HeunSpectralTrees.Geometry.bypass_leg
#print axioms HeunSpectralTrees.Geometry.bypass_leg

#check HeunSpectralTrees.Geometry.slidingMean
#print HeunSpectralTrees.Geometry.slidingMean
#print axioms HeunSpectralTrees.Geometry.slidingMean

#check HeunSpectralTrees.Geometry.slidingMoment
#print HeunSpectralTrees.Geometry.slidingMoment
#print axioms HeunSpectralTrees.Geometry.slidingMoment

#check HeunSpectralTrees.Geometry.slidingMean_deriv
#print HeunSpectralTrees.Geometry.slidingMean_deriv
#print axioms HeunSpectralTrees.Geometry.slidingMean_deriv

#check HeunSpectralTrees.Geometry.slidingMoment_deriv
#print HeunSpectralTrees.Geometry.slidingMoment_deriv
#print axioms HeunSpectralTrees.Geometry.slidingMoment_deriv

#check HeunSpectralTrees.Geometry.positive_exit_cost
#print HeunSpectralTrees.Geometry.positive_exit_cost
#print axioms HeunSpectralTrees.Geometry.positive_exit_cost

#check HeunSpectralTrees.Geometry.distanceTo_pos
#print HeunSpectralTrees.Geometry.distanceTo_pos
#print axioms HeunSpectralTrees.Geometry.distanceTo_pos

#check HeunSpectralTrees.Periods.beta_absolute
#print HeunSpectralTrees.Periods.beta_absolute
#print axioms HeunSpectralTrees.Periods.beta_absolute

#check HeunSpectralTrees.Periods.blend_ae_iff
#print HeunSpectralTrees.Periods.blend_ae_iff
#print axioms HeunSpectralTrees.Periods.blend_ae_iff

#check HeunSpectralTrees.Periods.blend_ae_rev
#print HeunSpectralTrees.Periods.blend_ae_rev
#print axioms HeunSpectralTrees.Periods.blend_ae_rev

#check HeunSpectralTrees.Periods.blend_absolute
#print HeunSpectralTrees.Periods.blend_absolute
#print axioms HeunSpectralTrees.Periods.blend_absolute

#check HeunSpectralTrees.Periods.beta_affine_null
#print HeunSpectralTrees.Periods.beta_affine_null
#print axioms HeunSpectralTrees.Periods.beta_affine_null

#check HeunSpectralTrees.Periods.blend_real_linear
#print HeunSpectralTrees.Periods.blend_real_linear
#print axioms HeunSpectralTrees.Periods.blend_real_linear

#check HeunSpectralTrees.Periods.blend_level_zero
#print HeunSpectralTrees.Periods.blend_level_zero
#print axioms HeunSpectralTrees.Periods.blend_level_zero

#check HeunSpectralTrees.Periods.pf_leading_limit
#print HeunSpectralTrees.Periods.pf_leading_limit
#print axioms HeunSpectralTrees.Periods.pf_leading_limit

#check HeunSpectralTrees.Periods.meromorphic_homogeneous
#print HeunSpectralTrees.Periods.meromorphic_homogeneous
#print axioms HeunSpectralTrees.Periods.meromorphic_homogeneous

#check HeunSpectralTrees.Periods.reciprocalCoeff
#print HeunSpectralTrees.Periods.reciprocalCoeff
#print axioms HeunSpectralTrees.Periods.reciprocalCoeff

#check HeunSpectralTrees.Periods.scaledJet
#print HeunSpectralTrees.Periods.scaledJet
#print axioms HeunSpectralTrees.Periods.scaledJet

#check HeunSpectralTrees.Periods.lowerJet
#print HeunSpectralTrees.Periods.lowerJet
#print axioms HeunSpectralTrees.Periods.lowerJet

#check HeunSpectralTrees.Periods.pf_scaled
#print HeunSpectralTrees.Periods.pf_scaled
#print axioms HeunSpectralTrees.Periods.pf_scaled

#check HeunSpectralTrees.Periods.lower_weights_bounded
#print HeunSpectralTrees.Periods.lower_weights_bounded
#print axioms HeunSpectralTrees.Periods.lower_weights_bounded

#check HeunSpectralTrees.Periods.highest_jet_bound
#print HeunSpectralTrees.Periods.highest_jet_bound
#print axioms HeunSpectralTrees.Periods.highest_jet_bound

#check HeunSpectralTrees.Periods.log_potential_asymptotic
#print HeunSpectralTrees.Periods.log_potential_asymptotic
#print axioms HeunSpectralTrees.Periods.log_potential_asymptotic

#check HeunSpectralTrees.Periods.potential_eq_of_germ
#print HeunSpectralTrees.Periods.potential_eq_of_germ
#print axioms HeunSpectralTrees.Periods.potential_eq_of_germ

#check HeunSpectralTrees.Periods.bandProjection
#print HeunSpectralTrees.Periods.bandProjection
#print axioms HeunSpectralTrees.Periods.bandProjection

#check HeunSpectralTrees.Periods.bandProjection_analytic
#print HeunSpectralTrees.Periods.bandProjection_analytic
#print axioms HeunSpectralTrees.Periods.bandProjection_analytic

#check HeunSpectralTrees.Periods.bandProjection_fderiv
#print HeunSpectralTrees.Periods.bandProjection_fderiv
#print axioms HeunSpectralTrees.Periods.bandProjection_fderiv

#check HeunSpectralTrees.Periods.bandProjection_inverse
#print HeunSpectralTrees.Periods.bandProjection_inverse
#print axioms HeunSpectralTrees.Periods.bandProjection_inverse

#check HeunSpectralTrees.Periods.small_root_local
#print HeunSpectralTrees.Periods.small_root_local
#print axioms HeunSpectralTrees.Periods.small_root_local

#check HeunSpectralTrees.Periods.bandArgs
#print HeunSpectralTrees.Periods.bandArgs
#print axioms HeunSpectralTrees.Periods.bandArgs

#check HeunSpectralTrees.Periods.uniform_bandArgs
#print HeunSpectralTrees.Periods.uniform_bandArgs
#print axioms HeunSpectralTrees.Periods.uniform_bandArgs

#check HeunSpectralTrees.Periods.bandArgs_equation
#print HeunSpectralTrees.Periods.bandArgs_equation
#print axioms HeunSpectralTrees.Periods.bandArgs_equation

#check HeunSpectralTrees.Periods.pathMeasure
#print HeunSpectralTrees.Periods.pathMeasure
#print axioms HeunSpectralTrees.Periods.pathMeasure

#check HeunSpectralTrees.Periods.transportFactor
#print HeunSpectralTrees.Periods.transportFactor
#print axioms HeunSpectralTrees.Periods.transportFactor

#check HeunSpectralTrees.Periods.transportTerm
#print HeunSpectralTrees.Periods.transportTerm
#print axioms HeunSpectralTrees.Periods.transportTerm

#check HeunSpectralTrees.Periods.transportIntegral
#print HeunSpectralTrees.Periods.transportIntegral
#print axioms HeunSpectralTrees.Periods.transportIntegral

#check HeunSpectralTrees.Periods.transport_slit
#print HeunSpectralTrees.Periods.transport_slit
#print axioms HeunSpectralTrees.Periods.transport_slit

#check HeunSpectralTrees.Periods.transportFactor_derivative
#print HeunSpectralTrees.Periods.transportFactor_derivative
#print axioms HeunSpectralTrees.Periods.transportFactor_derivative

#check HeunSpectralTrees.Periods.transportFactor_bound
#print HeunSpectralTrees.Periods.transportFactor_bound
#print axioms HeunSpectralTrees.Periods.transportFactor_bound

#check HeunSpectralTrees.Periods.transportTerm_measurable
#print HeunSpectralTrees.Periods.transportTerm_measurable
#print axioms HeunSpectralTrees.Periods.transportTerm_measurable

#check HeunSpectralTrees.Periods.transportTerm_bound
#print HeunSpectralTrees.Periods.transportTerm_bound
#print axioms HeunSpectralTrees.Periods.transportTerm_bound

#check HeunSpectralTrees.Operator.falling_step
#print HeunSpectralTrees.Operator.falling_step
#print axioms HeunSpectralTrees.Operator.falling_step

#check HeunSpectralTrees.Operator.falling_tendsto
#print HeunSpectralTrees.Operator.falling_tendsto
#print axioms HeunSpectralTrees.Operator.falling_tendsto

#check HeunSpectralTrees.Operator.falling_tendsto_of_lt
#print HeunSpectralTrees.Operator.falling_tendsto_of_lt
#print axioms HeunSpectralTrees.Operator.falling_tendsto_of_lt

#check HeunSpectralTrees.Operator.lambda_tendsto
#print HeunSpectralTrees.Operator.lambda_tendsto
#print axioms HeunSpectralTrees.Operator.lambda_tendsto

#check HeunSpectralTrees.Operator.symbolEntry
#print HeunSpectralTrees.Operator.symbolEntry
#print axioms HeunSpectralTrees.Operator.symbolEntry

#check HeunSpectralTrees.Operator.symbol
#print HeunSpectralTrees.Operator.symbol
#print axioms HeunSpectralTrees.Operator.symbol

#check HeunSpectralTrees.Operator.symbolEntry_off_band
#print HeunSpectralTrees.Operator.symbolEntry_off_band
#print axioms HeunSpectralTrees.Operator.symbolEntry_off_band

#check HeunSpectralTrees.Operator.symbol_coeff
#print HeunSpectralTrees.Operator.symbol_coeff
#print axioms HeunSpectralTrees.Operator.symbol_coeff

#check HeunSpectralTrees.Operator.symbol_pow_coeff_succ
#print HeunSpectralTrees.Operator.symbol_pow_coeff_succ
#print axioms HeunSpectralTrees.Operator.symbol_pow_coeff_succ

#check HeunSpectralTrees.Operator.restriction_pow_apply
#print HeunSpectralTrees.Operator.restriction_pow_apply
#print axioms HeunSpectralTrees.Operator.restriction_pow_apply

#check HeunSpectralTrees.Operator.matrix_pow_entry
#print HeunSpectralTrees.Operator.matrix_pow_entry
#print axioms HeunSpectralTrees.Operator.matrix_pow_entry

#check HeunSpectralTrees.Selection.smoothField_bounds
#print HeunSpectralTrees.Selection.smoothField_bounds
#print axioms HeunSpectralTrees.Selection.smoothField_bounds

#check HeunSpectralTrees.Selection.chart_weight_integrable
#print HeunSpectralTrees.Selection.chart_weight_integrable
#print axioms HeunSpectralTrees.Selection.chart_weight_integrable

#check HeunSpectralTrees.Selection.chart_fubini
#print HeunSpectralTrees.Selection.chart_fubini
#print axioms HeunSpectralTrees.Selection.chart_fubini

#check HeunSpectralTrees.Selection.chart_weight_fubini
#print HeunSpectralTrees.Selection.chart_weight_fubini
#print axioms HeunSpectralTrees.Selection.chart_weight_fubini

#check HeunSpectralTrees.Selection.smoothAverage_norm_fderiv
#print HeunSpectralTrees.Selection.smoothAverage_norm_fderiv
#print axioms HeunSpectralTrees.Selection.smoothAverage_norm_fderiv

#check HeunSpectralTrees.Selection.chart_representative
#print HeunSpectralTrees.Selection.chart_representative
#print axioms HeunSpectralTrees.Selection.chart_representative

#check HeunSpectralTrees.Selection.clippedLog
#print HeunSpectralTrees.Selection.clippedLog
#print axioms HeunSpectralTrees.Selection.clippedLog

#check HeunSpectralTrees.Selection.continuous_clippedLog
#print HeunSpectralTrees.Selection.continuous_clippedLog
#print axioms HeunSpectralTrees.Selection.continuous_clippedLog

#check HeunSpectralTrees.Selection.scalar_circle_mean
#print HeunSpectralTrees.Selection.scalar_circle_mean
#print axioms HeunSpectralTrees.Selection.scalar_circle_mean

#check HeunSpectralTrees.Selection.circle_mean_logKernel
#print HeunSpectralTrees.Selection.circle_mean_logKernel
#print axioms HeunSpectralTrees.Selection.circle_mean_logKernel

#check HeunSpectralTrees.Selection.ae_circle_mean_congr
#print HeunSpectralTrees.Selection.ae_circle_mean_congr
#print axioms HeunSpectralTrees.Selection.ae_circle_mean_congr

#check HeunSpectralTrees.Selection.ae_average_clippedLog_eq
#print HeunSpectralTrees.Selection.ae_average_clippedLog_eq
#print axioms HeunSpectralTrees.Selection.ae_average_clippedLog_eq

#check HeunSpectralTrees.Selection.pointMasses_count
#print HeunSpectralTrees.Selection.pointMasses_count
#print axioms HeunSpectralTrees.Selection.pointMasses_count

#check HeunSpectralTrees.Selection.zeroMeasure_jet_count
#print HeunSpectralTrees.Selection.zeroMeasure_jet_count
#print axioms HeunSpectralTrees.Selection.zeroMeasure_jet_count

#check HeunSpectralTrees.Selection.tendsto_jet_counts_moving
#print HeunSpectralTrees.Selection.tendsto_jet_counts_moving
#print axioms HeunSpectralTrees.Selection.tendsto_jet_counts_moving

#check HeunSpectralTrees.Selection.tendsto_jet_counts
#print HeunSpectralTrees.Selection.tendsto_jet_counts
#print axioms HeunSpectralTrees.Selection.tendsto_jet_counts

#check HeunSpectralTrees.Selection.normalized_log_eval_bound
#print HeunSpectralTrees.Selection.normalized_log_eval_bound
#print axioms HeunSpectralTrees.Selection.normalized_log_eval_bound

#check HeunSpectralTrees.Selection.normalized_log_charpoly_bound
#print HeunSpectralTrees.Selection.normalized_log_charpoly_bound
#print axioms HeunSpectralTrees.Selection.normalized_log_charpoly_bound

#check HeunSpectralTrees.Selection.OneLowerSide.of_chart
#print HeunSpectralTrees.Selection.OneLowerSide.of_chart
#print axioms HeunSpectralTrees.Selection.OneLowerSide.of_chart

#check HeunSpectralTrees.Selection.closure_convex_slice
#print HeunSpectralTrees.Selection.closure_convex_slice
#print axioms HeunSpectralTrees.Selection.closure_convex_slice

#check HeunSpectralTrees.Selection.hasDerivAt_cauchy
#print HeunSpectralTrees.Selection.hasDerivAt_cauchy
#print axioms HeunSpectralTrees.Selection.hasDerivAt_cauchy

#check HeunSpectralTrees.Selection.moving_zero_mem_support
#print HeunSpectralTrees.Selection.moving_zero_mem_support
#print axioms HeunSpectralTrees.Selection.moving_zero_mem_support

#check HeunSpectralTrees.Selection.JointPoint
#print HeunSpectralTrees.Selection.JointPoint
#print axioms HeunSpectralTrees.Selection.JointPoint

#check HeunSpectralTrees.Selection.monicPolynomial
#print HeunSpectralTrees.Selection.monicPolynomial
#print axioms HeunSpectralTrees.Selection.monicPolynomial

#check HeunSpectralTrees.Selection.monicPolynomial_coeff
#print HeunSpectralTrees.Selection.monicPolynomial_coeff
#print axioms HeunSpectralTrees.Selection.monicPolynomial_coeff

#check HeunSpectralTrees.Selection.monicPolynomial_degree
#print HeunSpectralTrees.Selection.monicPolynomial_degree
#print axioms HeunSpectralTrees.Selection.monicPolynomial_degree

#check HeunSpectralTrees.Selection.monicPolynomial_monic
#print HeunSpectralTrees.Selection.monicPolynomial_monic
#print axioms HeunSpectralTrees.Selection.monicPolynomial_monic

#check HeunSpectralTrees.Selection.withLeading
#print HeunSpectralTrees.Selection.withLeading
#print axioms HeunSpectralTrees.Selection.withLeading

#check HeunSpectralTrees.Selection.withLeading_top
#print HeunSpectralTrees.Selection.withLeading_top
#print axioms HeunSpectralTrees.Selection.withLeading_top

#check HeunSpectralTrees.Selection.monicPolynomial_of_coeff
#print HeunSpectralTrees.Selection.monicPolynomial_of_coeff
#print axioms HeunSpectralTrees.Selection.monicPolynomial_of_coeff

#check HeunSpectralTrees.Selection.recover_monicPolynomial
#print HeunSpectralTrees.Selection.recover_monicPolynomial
#print axioms HeunSpectralTrees.Selection.recover_monicPolynomial

#check HeunSpectralTrees.Selection.recover_operator
#print HeunSpectralTrees.Selection.recover_operator
#print axioms HeunSpectralTrees.Selection.recover_operator

#check HeunSpectralTrees.Selection.leading_line
#print HeunSpectralTrees.Selection.leading_line
#print axioms HeunSpectralTrees.Selection.leading_line

#check HeunSpectralTrees.Selection.continuous_leading_coeff
#print HeunSpectralTrees.Selection.continuous_leading_coeff
#print axioms HeunSpectralTrees.Selection.continuous_leading_coeff

#check HeunSpectralTrees.Selection.tendsto_zeroTransform_of_cauchy
#print HeunSpectralTrees.Selection.tendsto_zeroTransform_of_cauchy
#print axioms HeunSpectralTrees.Selection.tendsto_zeroTransform_of_cauchy

#check HeunSpectralTrees.Selection.tendsto_zeroLog_of_logKernel
#print HeunSpectralTrees.Selection.tendsto_zeroLog_of_logKernel
#print axioms HeunSpectralTrees.Selection.tendsto_zeroLog_of_logKernel

#check HeunSpectralTrees.Selection.ae_product_and_logKernel_eq
#print HeunSpectralTrees.Selection.ae_product_and_logKernel_eq
#print axioms HeunSpectralTrees.Selection.ae_product_and_logKernel_eq

#check HeunSpectralTrees.Selection.ae_power_of_ae_product
#print HeunSpectralTrees.Selection.ae_power_of_ae_product
#print axioms HeunSpectralTrees.Selection.ae_power_of_ae_product

#check HeunSpectralTrees.Selection.barDiff_ofReal
#print HeunSpectralTrees.Selection.barDiff_ofReal
#print axioms HeunSpectralTrees.Selection.barDiff_ofReal

#check HeunSpectralTrees.Selection.contDiff_ofReal_test
#print HeunSpectralTrees.Selection.contDiff_ofReal_test
#print axioms HeunSpectralTrees.Selection.contDiff_ofReal_test

#check HeunSpectralTrees.Selection.tsupport_ofReal_test
#print HeunSpectralTrees.Selection.tsupport_ofReal_test
#print axioms HeunSpectralTrees.Selection.tsupport_ofReal_test

#check HeunSpectralTrees.Selection.real_test_of_complex
#print HeunSpectralTrees.Selection.real_test_of_complex
#print axioms HeunSpectralTrees.Selection.real_test_of_complex

#check HeunSpectralTrees.Selection.reciprocal_eval
#print HeunSpectralTrees.Selection.reciprocal_eval
#print axioms HeunSpectralTrees.Selection.reciprocal_eval

#check HeunSpectralTrees.Selection.reciprocal_degree
#print HeunSpectralTrees.Selection.reciprocal_degree
#print axioms HeunSpectralTrees.Selection.reciprocal_degree

#check HeunSpectralTrees.Selection.reciprocal_leading
#print HeunSpectralTrees.Selection.reciprocal_leading
#print axioms HeunSpectralTrees.Selection.reciprocal_leading

#check HeunSpectralTrees.Selection.reciprocal_roots_subset
#print HeunSpectralTrees.Selection.reciprocal_roots_subset
#print axioms HeunSpectralTrees.Selection.reciprocal_roots_subset

#check HeunSpectralTrees.Selection.reciprocal_log_difference
#print HeunSpectralTrees.Selection.reciprocal_log_difference
#print axioms HeunSpectralTrees.Selection.reciprocal_log_difference

#check HeunSpectralTrees.Selection.rootCost
#print HeunSpectralTrees.Selection.rootCost
#print axioms HeunSpectralTrees.Selection.rootCost

#check HeunSpectralTrees.Selection.rootCost_mul_pow
#print HeunSpectralTrees.Selection.rootCost_mul_pow
#print axioms HeunSpectralTrees.Selection.rootCost_mul_pow

#check HeunSpectralTrees.Selection.tendsto_rootCost
#print HeunSpectralTrees.Selection.tendsto_rootCost
#print axioms HeunSpectralTrees.Selection.tendsto_rootCost

#check HeunSpectralTrees.Selection.tendsto_scaled_eval
#print HeunSpectralTrees.Selection.tendsto_scaled_eval
#print axioms HeunSpectralTrees.Selection.tendsto_scaled_eval

#check HeunSpectralTrees.Selection.extremal_scaled_bound
#print HeunSpectralTrees.Selection.extremal_scaled_bound
#print axioms HeunSpectralTrees.Selection.extremal_scaled_bound

#check HeunSpectralTrees.Selection.bounded_slopeLog
#print HeunSpectralTrees.Selection.bounded_slopeLog
#print axioms HeunSpectralTrees.Selection.bounded_slopeLog

#check HeunSpectralTrees.Selection.slopeLog_test_limit
#print HeunSpectralTrees.Selection.slopeLog_test_limit
#print axioms HeunSpectralTrees.Selection.slopeLog_test_limit

#check HeunSpectralTrees.Selection.slope_indicator_test
#print HeunSpectralTrees.Selection.slope_indicator_test
#print axioms HeunSpectralTrees.Selection.slope_indicator_test

#check HeunSpectralTrees.Finite.Low.block_02
#print HeunSpectralTrees.Finite.Low.block_02
#print axioms HeunSpectralTrees.Finite.Low.block_02

#check HeunSpectralTrees.Finite.High.P
#print HeunSpectralTrees.Finite.High.P
#print axioms HeunSpectralTrees.Finite.High.P

#check HeunSpectralTrees.Finite.High.invN
#print HeunSpectralTrees.Finite.High.invN
#print axioms HeunSpectralTrees.Finite.High.invN

#check HeunSpectralTrees.Finite.High.Domain
#print HeunSpectralTrees.Finite.High.Domain
#print axioms HeunSpectralTrees.Finite.High.Domain

#check HeunSpectralTrees.Finite.High.Coefficients.HasOrder
#print HeunSpectralTrees.Finite.High.Coefficients.HasOrder
#print axioms HeunSpectralTrees.Finite.High.Coefficients.HasOrder

#check HeunSpectralTrees.Finite.High.Coefficients.cover_orders
#print HeunSpectralTrees.Finite.High.Coefficients.cover_orders
#print axioms HeunSpectralTrees.Finite.High.Coefficients.cover_orders

#check HeunSpectralTrees.Finite.High.Coefficients.constants_bounds
#print HeunSpectralTrees.Finite.High.Coefficients.constants_bounds
#print axioms HeunSpectralTrees.Finite.High.Coefficients.constants_bounds

#check HeunSpectralTrees.Finite.High.Coefficients.HasOrder.ranges
#print HeunSpectralTrees.Finite.High.Coefficients.HasOrder.ranges
#print axioms HeunSpectralTrees.Finite.High.Coefficients.HasOrder.ranges

#check HeunSpectralTrees.Finite.High.Coefficients.HasOrder.initial_covers
#print HeunSpectralTrees.Finite.High.Coefficients.HasOrder.initial_covers
#print axioms HeunSpectralTrees.Finite.High.Coefficients.HasOrder.initial_covers

#check HeunSpectralTrees.Finite.Low.next_ne
#print HeunSpectralTrees.Finite.Low.next_ne
#print axioms HeunSpectralTrees.Finite.Low.next_ne

#check HeunSpectralTrees.Finite.Low.swapLog_twice
#print HeunSpectralTrees.Finite.Low.swapLog_twice
#print axioms HeunSpectralTrees.Finite.Low.swapLog_twice

#check HeunSpectralTrees.Finite.Low.jump_im
#print HeunSpectralTrees.Finite.Low.jump_im
#print axioms HeunSpectralTrees.Finite.Low.jump_im

#check HeunSpectralTrees.Finite.Low.gap_flip
#print HeunSpectralTrees.Finite.Low.gap_flip
#print axioms HeunSpectralTrees.Finite.Low.gap_flip

#check HeunSpectralTrees.Finite.Low.swapLog_im
#print HeunSpectralTrees.Finite.Low.swapLog_im
#print axioms HeunSpectralTrees.Finite.Low.swapLog_im

#check HeunSpectralTrees.Finite.Low.gap_at_contact
#print HeunSpectralTrees.Finite.Low.gap_at_contact
#print axioms HeunSpectralTrees.Finite.Low.gap_at_contact

#check HeunSpectralTrees.Finite.Low.contact_of_gap
#print HeunSpectralTrees.Finite.Low.contact_of_gap
#print axioms HeunSpectralTrees.Finite.Low.contact_of_gap

#check HeunSpectralTrees.Finite.Low.phase_add
#print HeunSpectralTrees.Finite.Low.phase_add
#print axioms HeunSpectralTrees.Finite.Low.phase_add

#check HeunSpectralTrees.Finite.Low.phase_zero
#print HeunSpectralTrees.Finite.Low.phase_zero
#print axioms HeunSpectralTrees.Finite.Low.phase_zero

#check HeunSpectralTrees.Finite.Low.phase_pi
#print HeunSpectralTrees.Finite.Low.phase_pi
#print axioms HeunSpectralTrees.Finite.Low.phase_pi

#check HeunSpectralTrees.Finite.Low.phase_opposite
#print HeunSpectralTrees.Finite.Low.phase_opposite
#print axioms HeunSpectralTrees.Finite.Low.phase_opposite

#check HeunSpectralTrees.Finite.Low.phase_rev
#print HeunSpectralTrees.Finite.Low.phase_rev
#print axioms HeunSpectralTrees.Finite.Low.phase_rev

#check HeunSpectralTrees.Finite.Low.sineRatio
#print HeunSpectralTrees.Finite.Low.sineRatio
#print axioms HeunSpectralTrees.Finite.Low.sineRatio

#check HeunSpectralTrees.Finite.Low.weight
#print HeunSpectralTrees.Finite.Low.weight
#print axioms HeunSpectralTrees.Finite.Low.weight

#check HeunSpectralTrees.Finite.Low.evalRay
#print HeunSpectralTrees.Finite.Low.evalRay
#print axioms HeunSpectralTrees.Finite.Low.evalRay

#check HeunSpectralTrees.Finite.Low.rayPeriods
#print HeunSpectralTrees.Finite.Low.rayPeriods
#print axioms HeunSpectralTrees.Finite.Low.rayPeriods

#check HeunSpectralTrees.Finite.Low.exchange
#print HeunSpectralTrees.Finite.Low.exchange
#print axioms HeunSpectralTrees.Finite.Low.exchange

#check HeunSpectralTrees.Finite.Low.eval_append
#print HeunSpectralTrees.Finite.Low.eval_append
#print axioms HeunSpectralTrees.Finite.Low.eval_append

#check HeunSpectralTrees.Finite.Low.period_add
#print HeunSpectralTrees.Finite.Low.period_add
#print axioms HeunSpectralTrees.Finite.Low.period_add

#check HeunSpectralTrees.Finite.Low.eval_shift
#print HeunSpectralTrees.Finite.Low.eval_shift
#print axioms HeunSpectralTrees.Finite.Low.eval_shift

#check HeunSpectralTrees.Finite.Low.period_shift
#print HeunSpectralTrees.Finite.Low.period_shift
#print axioms HeunSpectralTrees.Finite.Low.period_shift

#check HeunSpectralTrees.Finite.Low.exchange_eval
#print HeunSpectralTrees.Finite.Low.exchange_eval
#print axioms HeunSpectralTrees.Finite.Low.exchange_eval

#check HeunSpectralTrees.Finite.Low.intervalRow
#print HeunSpectralTrees.Finite.Low.intervalRow
#print axioms HeunSpectralTrees.Finite.Low.intervalRow

#check HeunSpectralTrees.Finite.Low.interval_eval
#print HeunSpectralTrees.Finite.Low.interval_eval
#print axioms HeunSpectralTrees.Finite.Low.interval_eval

#check HeunSpectralTrees.Finite.Low.collect_eval
#print HeunSpectralTrees.Finite.Low.collect_eval
#print axioms HeunSpectralTrees.Finite.Low.collect_eval

#check HeunSpectralTrees.Finite.Low.radial_eval
#print HeunSpectralTrees.Finite.Low.radial_eval
#print axioms HeunSpectralTrees.Finite.Low.radial_eval

#check HeunSpectralTrees.Finite.StrictPolygon
#print HeunSpectralTrees.Finite.StrictPolygon
#print axioms HeunSpectralTrees.Finite.StrictPolygon

#check HeunSpectralTrees.Finite.ray_trans
#print HeunSpectralTrees.Finite.ray_trans
#print axioms HeunSpectralTrees.Finite.ray_trans

#check HeunSpectralTrees.Finite.chord_step
#print HeunSpectralTrees.Finite.chord_step
#print axioms HeunSpectralTrees.Finite.chord_step

#check HeunSpectralTrees.Finite.chords
#print HeunSpectralTrees.Finite.chords
#print axioms HeunSpectralTrees.Finite.chords

#check HeunSpectralTrees.Finite.polygon
#print HeunSpectralTrees.Finite.polygon
#print axioms HeunSpectralTrees.Finite.polygon

#check HeunSpectralTrees.Finite.seam_polygon
#print HeunSpectralTrees.Finite.seam_polygon
#print axioms HeunSpectralTrees.Finite.seam_polygon

#check HeunSpectralTrees.Phase.support
#print HeunSpectralTrees.Phase.support
#print axioms HeunSpectralTrees.Phase.support

#check HeunSpectralTrees.Phase.outer_face
#print HeunSpectralTrees.Phase.outer_face
#print axioms HeunSpectralTrees.Phase.outer_face

#check HeunSpectralTrees.Phase.seam_face
#print HeunSpectralTrees.Phase.seam_face
#print axioms HeunSpectralTrees.Phase.seam_face

#check HeunSpectralTrees.Velocity.affine
#print HeunSpectralTrees.Velocity.affine
#print axioms HeunSpectralTrees.Velocity.affine

#check HeunSpectralTrees.Velocity.affine_cont
#print HeunSpectralTrees.Velocity.affine_cont
#print axioms HeunSpectralTrees.Velocity.affine_cont

#check HeunSpectralTrees.Velocity.affine_at
#print HeunSpectralTrees.Velocity.affine_at
#print axioms HeunSpectralTrees.Velocity.affine_at

#check HeunSpectralTrees.Velocity.affine_zero
#print HeunSpectralTrees.Velocity.affine_zero
#print axioms HeunSpectralTrees.Velocity.affine_zero

#check HeunSpectralTrees.Velocity.affine_sum
#print HeunSpectralTrees.Velocity.affine_sum
#print axioms HeunSpectralTrees.Velocity.affine_sum

#check HeunSpectralTrees.Velocity.limit_mean
#print HeunSpectralTrees.Velocity.limit_mean
#print axioms HeunSpectralTrees.Velocity.limit_mean

#check HeunSpectralTrees.Velocity.qbound
#print HeunSpectralTrees.Velocity.qbound
#print axioms HeunSpectralTrees.Velocity.qbound

#check HeunSpectralTrees.Velocity.time_quotient
#print HeunSpectralTrees.Velocity.time_quotient
#print axioms HeunSpectralTrees.Velocity.time_quotient

#check HeunSpectralTrees.Velocity.dmean
#print HeunSpectralTrees.Velocity.dmean
#print axioms HeunSpectralTrees.Velocity.dmean

#check HeunSpectralTrees.Velocity.angle_deriv
#print HeunSpectralTrees.Velocity.angle_deriv
#print axioms HeunSpectralTrees.Velocity.angle_deriv

#check HeunSpectralTrees.Velocity.angle_abs
#print HeunSpectralTrees.Velocity.angle_abs
#print axioms HeunSpectralTrees.Velocity.angle_abs

#check HeunSpectralTrees.Velocity.angle_meas
#print HeunSpectralTrees.Velocity.angle_meas
#print axioms HeunSpectralTrees.Velocity.angle_meas

#check HeunSpectralTrees.Velocity.angle_bdd
#print HeunSpectralTrees.Velocity.angle_bdd
#print axioms HeunSpectralTrees.Velocity.angle_bdd

#check HeunSpectralTrees.Velocity.angleInt
#print HeunSpectralTrees.Velocity.angleInt
#print axioms HeunSpectralTrees.Velocity.angleInt

#check HeunSpectralTrees.Velocity.productInt
#print HeunSpectralTrees.Velocity.productInt
#print axioms HeunSpectralTrees.Velocity.productInt

#check HeunSpectralTrees.Velocity.angle_zero
#print HeunSpectralTrees.Velocity.angle_zero
#print axioms HeunSpectralTrees.Velocity.angle_zero

#check HeunSpectralTrees.Velocity.parts
#print HeunSpectralTrees.Velocity.parts
#print axioms HeunSpectralTrees.Velocity.parts

#check HeunSpectralTrees.Velocity.centered
#print HeunSpectralTrees.Velocity.centered
#print axioms HeunSpectralTrees.Velocity.centered

#check HeunSpectralTrees.Velocity.variance
#print HeunSpectralTrees.Velocity.variance
#print axioms HeunSpectralTrees.Velocity.variance

#check HeunSpectralTrees.Velocity.velocity_variance
#print HeunSpectralTrees.Velocity.velocity_variance
#print axioms HeunSpectralTrees.Velocity.velocity_variance

#check HeunSpectralTrees.LowRadial.chart_real
#print HeunSpectralTrees.LowRadial.chart_real
#print axioms HeunSpectralTrees.LowRadial.chart_real

#check HeunSpectralTrees.LowRadial.chart_unique
#print HeunSpectralTrees.LowRadial.chart_unique
#print axioms HeunSpectralTrees.LowRadial.chart_unique

#check HeunSpectralTrees.LowRadial.vertex_lifts
#print HeunSpectralTrees.LowRadial.vertex_lifts
#print axioms HeunSpectralTrees.LowRadial.vertex_lifts

#check HeunSpectralTrees.LowRadial.vertex_exp
#print HeunSpectralTrees.LowRadial.vertex_exp
#print axioms HeunSpectralTrees.LowRadial.vertex_exp

#check HeunSpectralTrees.LowRadial.strip_nonneg
#print HeunSpectralTrees.LowRadial.strip_nonneg
#print axioms HeunSpectralTrees.LowRadial.strip_nonneg

#check HeunSpectralTrees.LowRadial.base_neBot
#print HeunSpectralTrees.LowRadial.base_neBot
#print axioms HeunSpectralTrees.LowRadial.base_neBot

#check HeunSpectralTrees.LowRadial.strip_positive
#print HeunSpectralTrees.LowRadial.strip_positive
#print axioms HeunSpectralTrees.LowRadial.strip_positive

#check HeunSpectralTrees.LowRadial.Safe
#print HeunSpectralTrees.LowRadial.Safe
#print axioms HeunSpectralTrees.LowRadial.Safe

#check HeunSpectralTrees.LowRadial.safe_open
#print HeunSpectralTrees.LowRadial.safe_open
#print axioms HeunSpectralTrees.LowRadial.safe_open

#check HeunSpectralTrees.LowRadial.eventually_safe
#print HeunSpectralTrees.LowRadial.eventually_safe
#print axioms HeunSpectralTrees.LowRadial.eventually_safe

#check HeunSpectralTrees.LowRadial.analytic_coordinate
#print HeunSpectralTrees.LowRadial.analytic_coordinate
#print axioms HeunSpectralTrees.LowRadial.analytic_coordinate

#check HeunSpectralTrees.LowRadial.multiplier_analytic
#print HeunSpectralTrees.LowRadial.multiplier_analytic
#print axioms HeunSpectralTrees.LowRadial.multiplier_analytic

#check HeunSpectralTrees.LowRadial.change_analytic
#print HeunSpectralTrees.LowRadial.change_analytic
#print axioms HeunSpectralTrees.LowRadial.change_analytic

#check HeunSpectralTrees.LowRadial.move_analytic
#print HeunSpectralTrees.LowRadial.move_analytic
#print axioms HeunSpectralTrees.LowRadial.move_analytic

#check HeunSpectralTrees.LowRadial.split_ne
#print HeunSpectralTrees.LowRadial.split_ne
#print axioms HeunSpectralTrees.LowRadial.split_ne

#check HeunSpectralTrees.LowRadial.distinct_of_split
#print HeunSpectralTrees.LowRadial.distinct_of_split
#print axioms HeunSpectralTrees.LowRadial.distinct_of_split

#check HeunSpectralTrees.LowRadial.good_inside
#print HeunSpectralTrees.LowRadial.good_inside
#print axioms HeunSpectralTrees.LowRadial.good_inside

#check HeunSpectralTrees.LowRadial.exceptions
#print HeunSpectralTrees.LowRadial.exceptions
#print axioms HeunSpectralTrees.LowRadial.exceptions

#check HeunSpectralTrees.LowRadial.good_edge
#print HeunSpectralTrees.LowRadial.good_edge
#print axioms HeunSpectralTrees.LowRadial.good_edge

#check HeunSpectralTrees.LowRadial.PositiveTips
#print HeunSpectralTrees.LowRadial.PositiveTips
#print axioms HeunSpectralTrees.LowRadial.PositiveTips

#check HeunSpectralTrees.LowRadial.lower_lifts
#print HeunSpectralTrees.LowRadial.lower_lifts
#print axioms HeunSpectralTrees.LowRadial.lower_lifts

#check HeunSpectralTrees.LowRadial.sine_nonpos
#print HeunSpectralTrees.LowRadial.sine_nonpos
#print axioms HeunSpectralTrees.LowRadial.sine_nonpos

#check HeunSpectralTrees.LowRadial.positive_gap
#print HeunSpectralTrees.LowRadial.positive_gap
#print axioms HeunSpectralTrees.LowRadial.positive_gap

#check HeunSpectralTrees.LowRadial.tube
#print HeunSpectralTrees.LowRadial.tube
#print axioms HeunSpectralTrees.LowRadial.tube

#check HeunSpectralTrees.LowRadial.regular
#print HeunSpectralTrees.LowRadial.regular
#print axioms HeunSpectralTrees.LowRadial.regular

#check HeunSpectralTrees.LowRadial.moveIn
#print HeunSpectralTrees.LowRadial.moveIn
#print axioms HeunSpectralTrees.LowRadial.moveIn

#check HeunSpectralTrees.LowRadial.gap_regular
#print HeunSpectralTrees.LowRadial.gap_regular
#print axioms HeunSpectralTrees.LowRadial.gap_regular

#check HeunSpectralTrees.LowRadial.gap_move
#print HeunSpectralTrees.LowRadial.gap_move
#print axioms HeunSpectralTrees.LowRadial.gap_move

#check HeunSpectralTrees.LowRadial.in_tube
#print HeunSpectralTrees.LowRadial.in_tube
#print axioms HeunSpectralTrees.LowRadial.in_tube

#check HeunSpectralTrees.LowRadial.tube_good
#print HeunSpectralTrees.LowRadial.tube_good
#print axioms HeunSpectralTrees.LowRadial.tube_good

#check HeunSpectralTrees.LowRadial.displacement
#print HeunSpectralTrees.LowRadial.displacement
#print axioms HeunSpectralTrees.LowRadial.displacement

#check HeunSpectralTrees.LowRadial.move_displacement
#print HeunSpectralTrees.LowRadial.move_displacement
#print axioms HeunSpectralTrees.LowRadial.move_displacement

#check HeunSpectralTrees.LowRadial.displace_injective
#print HeunSpectralTrees.LowRadial.displace_injective
#print axioms HeunSpectralTrees.LowRadial.displace_injective

#check HeunSpectralTrees.LowRadial.motion_chart
#print HeunSpectralTrees.LowRadial.motion_chart
#print axioms HeunSpectralTrees.LowRadial.motion_chart

#check HeunSpectralTrees.LowRadial.chart_apply
#print HeunSpectralTrees.LowRadial.chart_apply
#print axioms HeunSpectralTrees.LowRadial.chart_apply

#check HeunSpectralTrees.LowRadial.nearby_motion
#print HeunSpectralTrees.LowRadial.nearby_motion
#print axioms HeunSpectralTrees.LowRadial.nearby_motion

#check HeunSpectralTrees.LowRadial.WedgeTrace
#print HeunSpectralTrees.LowRadial.WedgeTrace
#print axioms HeunSpectralTrees.LowRadial.WedgeTrace

#check HeunSpectralTrees.LowRadial.WedgeTrace.smooth
#print HeunSpectralTrees.LowRadial.WedgeTrace.smooth
#print axioms HeunSpectralTrees.LowRadial.WedgeTrace.smooth

#check HeunSpectralTrees.LowRadial.WedgeTrace.approach
#print HeunSpectralTrees.LowRadial.WedgeTrace.approach
#print axioms HeunSpectralTrees.LowRadial.WedgeTrace.approach

#check HeunSpectralTrees.Spatial.arcEnergy
#print HeunSpectralTrees.Spatial.arcEnergy
#print axioms HeunSpectralTrees.Spatial.arcEnergy

#check HeunSpectralTrees.Spatial.modeEnergy
#print HeunSpectralTrees.Spatial.modeEnergy
#print axioms HeunSpectralTrees.Spatial.modeEnergy

#check HeunSpectralTrees.Spatial.mode_integral
#print HeunSpectralTrees.Spatial.mode_integral
#print axioms HeunSpectralTrees.Spatial.mode_integral

#check HeunSpectralTrees.Spatial.mode_dom
#print HeunSpectralTrees.Spatial.mode_dom
#print axioms HeunSpectralTrees.Spatial.mode_dom

#check HeunSpectralTrees.Spatial.arc_sum
#print HeunSpectralTrees.Spatial.arc_sum
#print axioms HeunSpectralTrees.Spatial.arc_sum

#check HeunSpectralTrees.Spatial.arc_bounds
#print HeunSpectralTrees.Spatial.arc_bounds
#print axioms HeunSpectralTrees.Spatial.arc_bounds

#check HeunSpectralTrees.Spatial.Parameters
#print HeunSpectralTrees.Spatial.Parameters
#print axioms HeunSpectralTrees.Spatial.Parameters

#check HeunSpectralTrees.Spatial.Knot
#print HeunSpectralTrees.Spatial.Knot
#print axioms HeunSpectralTrees.Spatial.Knot

#check HeunSpectralTrees.Spatial.Piece
#print HeunSpectralTrees.Spatial.Piece
#print axioms HeunSpectralTrees.Spatial.Piece

#check HeunSpectralTrees.Spatial.Parameters.ok
#print HeunSpectralTrees.Spatial.Parameters.ok
#print axioms HeunSpectralTrees.Spatial.Parameters.ok

#check HeunSpectralTrees.Spatial.Knot.ok
#print HeunSpectralTrees.Spatial.Knot.ok
#print axioms HeunSpectralTrees.Spatial.Knot.ok

#check HeunSpectralTrees.Spatial.Piece.ok
#print HeunSpectralTrees.Spatial.Piece.ok
#print axioms HeunSpectralTrees.Spatial.Piece.ok

#check HeunSpectralTrees.Spatial.checkFrom
#print HeunSpectralTrees.Spatial.checkFrom
#print axioms HeunSpectralTrees.Spatial.checkFrom

#check HeunSpectralTrees.Spatial.Certificate
#print HeunSpectralTrees.Spatial.Certificate
#print axioms HeunSpectralTrees.Spatial.Certificate

#check HeunSpectralTrees.Spatial.Certificate.ok
#print HeunSpectralTrees.Spatial.Certificate.ok
#print axioms HeunSpectralTrees.Spatial.Certificate.ok

#check HeunSpectralTrees.Spatial.Circle.absolute
#print HeunSpectralTrees.Spatial.Circle.absolute
#print axioms HeunSpectralTrees.Spatial.Circle.absolute

#check HeunSpectralTrees.Spatial.Circle.period_lift
#print HeunSpectralTrees.Spatial.Circle.period_lift
#print axioms HeunSpectralTrees.Spatial.Circle.period_lift

#check HeunSpectralTrees.Spatial.Circle.expansion_of_summable
#print HeunSpectralTrees.Spatial.Circle.expansion_of_summable
#print axioms HeunSpectralTrees.Spatial.Circle.expansion_of_summable

#check HeunSpectralTrees.Spatial.Circle.expansion
#print HeunSpectralTrees.Spatial.Circle.expansion
#print axioms HeunSpectralTrees.Spatial.Circle.expansion

#check HeunSpectralTrees.Spatial.scaleZ
#print HeunSpectralTrees.Spatial.scaleZ
#print axioms HeunSpectralTrees.Spatial.scaleZ

#check HeunSpectralTrees.Spatial.scaleZ_value
#print HeunSpectralTrees.Spatial.scaleZ_value
#print axioms HeunSpectralTrees.Spatial.scaleZ_value

#check HeunSpectralTrees.Spatial.centeredCoefficient
#print HeunSpectralTrees.Spatial.centeredCoefficient
#print axioms HeunSpectralTrees.Spatial.centeredCoefficient

#check HeunSpectralTrees.Spatial.coefficient_list
#print HeunSpectralTrees.Spatial.coefficient_list
#print axioms HeunSpectralTrees.Spatial.coefficient_list

#check HeunSpectralTrees.Spatial.pairWeight
#print HeunSpectralTrees.Spatial.pairWeight
#print axioms HeunSpectralTrees.Spatial.pairWeight

#check HeunSpectralTrees.Spatial.binomialData
#print HeunSpectralTrees.Spatial.binomialData
#print axioms HeunSpectralTrees.Spatial.binomialData

#check HeunSpectralTrees.Spatial.all_pairs
#print HeunSpectralTrees.Spatial.all_pairs
#print axioms HeunSpectralTrees.Spatial.all_pairs

#check HeunSpectralTrees.LowContact.Bounds
#print HeunSpectralTrees.LowContact.Bounds
#print axioms HeunSpectralTrees.LowContact.Bounds

#check HeunSpectralTrees.LowContact.Bounds.compare
#print HeunSpectralTrees.LowContact.Bounds.compare
#print axioms HeunSpectralTrees.LowContact.Bounds.compare

#check HeunSpectralTrees.LowContact.integral_bounds
#print HeunSpectralTrees.LowContact.integral_bounds
#print axioms HeunSpectralTrees.LowContact.integral_bounds

#check HeunSpectralTrees.LowContact.prefix_lt
#print HeunSpectralTrees.LowContact.prefix_lt
#print axioms HeunSpectralTrees.LowContact.prefix_lt

#check HeunSpectralTrees.LowContact.delta_phase
#print HeunSpectralTrees.LowContact.delta_phase
#print axioms HeunSpectralTrees.LowContact.delta_phase

#check HeunSpectralTrees.LowContact.chord_endpoint
#print HeunSpectralTrees.LowContact.chord_endpoint
#print axioms HeunSpectralTrees.LowContact.chord_endpoint

#check HeunSpectralTrees.LowContact.joint
#print HeunSpectralTrees.LowContact.joint
#print axioms HeunSpectralTrees.LowContact.joint

#check HeunSpectralTrees.LowContact.minus_arg
#print HeunSpectralTrees.LowContact.minus_arg
#print axioms HeunSpectralTrees.LowContact.minus_arg

#check HeunSpectralTrees.LowContact.clockwise
#print HeunSpectralTrees.LowContact.clockwise
#print axioms HeunSpectralTrees.LowContact.clockwise

#check HeunSpectralTrees.LowContact.chord_Z
#print HeunSpectralTrees.LowContact.chord_Z
#print axioms HeunSpectralTrees.LowContact.chord_Z

#check HeunSpectralTrees.Geometry.normalized_primitive
#print HeunSpectralTrees.Geometry.normalized_primitive
#print axioms HeunSpectralTrees.Geometry.normalized_primitive

#check HeunSpectralTrees.Geometry.regular_part_deriv
#print HeunSpectralTrees.Geometry.regular_part_deriv
#print axioms HeunSpectralTrees.Geometry.regular_part_deriv

#check HeunSpectralTrees.Geometry.correction_deriv
#print HeunSpectralTrees.Geometry.correction_deriv
#print axioms HeunSpectralTrees.Geometry.correction_deriv

#check HeunSpectralTrees.Geometry.endHeight_primitive
#print HeunSpectralTrees.Geometry.endHeight_primitive
#print axioms HeunSpectralTrees.Geometry.endHeight_primitive

#check HeunSpectralTrees.Geometry.chord_exponent_pos
#print HeunSpectralTrees.Geometry.chord_exponent_pos
#print axioms HeunSpectralTrees.Geometry.chord_exponent_pos

#check HeunSpectralTrees.Geometry.local_distance_bound
#print HeunSpectralTrees.Geometry.local_distance_bound
#print axioms HeunSpectralTrees.Geometry.local_distance_bound

#check HeunSpectralTrees.Geometry.distanceTo_tendsto_zero
#print HeunSpectralTrees.Geometry.distanceTo_tendsto_zero
#print axioms HeunSpectralTrees.Geometry.distanceTo_tendsto_zero

#check HeunSpectralTrees.Geometry.distanceTo_tendsto_iff
#print HeunSpectralTrees.Geometry.distanceTo_tendsto_iff
#print axioms HeunSpectralTrees.Geometry.distanceTo_tendsto_iff

#check HeunSpectralTrees.Geometry.distanceTo_change
#print HeunSpectralTrees.Geometry.distanceTo_change
#print axioms HeunSpectralTrees.Geometry.distanceTo_change

#check HeunSpectralTrees.Geometry.continuous_distanceTo
#print HeunSpectralTrees.Geometry.continuous_distanceTo
#print axioms HeunSpectralTrees.Geometry.continuous_distanceTo

#check HeunSpectralTrees.Periods.transportTerm_integrable
#print HeunSpectralTrees.Periods.transportTerm_integrable
#print axioms HeunSpectralTrees.Periods.transportTerm_integrable

#check HeunSpectralTrees.Periods.transportTerm_integral_derivative
#print HeunSpectralTrees.Periods.transportTerm_integral_derivative
#print axioms HeunSpectralTrees.Periods.transportTerm_integral_derivative

#check HeunSpectralTrees.Periods.transport_analytic
#print HeunSpectralTrees.Periods.transport_analytic
#print axioms HeunSpectralTrees.Periods.transport_analytic

#check HeunSpectralTrees.Periods.transport_jet
#print HeunSpectralTrees.Periods.transport_jet
#print axioms HeunSpectralTrees.Periods.transport_jet

#check HeunSpectralTrees.Periods.transport_derivative_at_center
#print HeunSpectralTrees.Periods.transport_derivative_at_center
#print axioms HeunSpectralTrees.Periods.transport_derivative_at_center

#check HeunSpectralTrees.Periods.plane_null
#print HeunSpectralTrees.Periods.plane_null
#print axioms HeunSpectralTrees.Periods.plane_null

#check HeunSpectralTrees.Periods.triangle_null
#print HeunSpectralTrees.Periods.triangle_null
#print axioms HeunSpectralTrees.Periods.triangle_null

#check HeunSpectralTrees.Periods.two_splits_absolute
#print HeunSpectralTrees.Periods.two_splits_absolute
#print axioms HeunSpectralTrees.Periods.two_splits_absolute

#check HeunSpectralTrees.Periods.scaled_jet_derivative
#print HeunSpectralTrees.Periods.scaled_jet_derivative
#print axioms HeunSpectralTrees.Periods.scaled_jet_derivative

#check HeunSpectralTrees.Periods.lower_jet_differential_bound
#print HeunSpectralTrees.Periods.lower_jet_differential_bound
#print axioms HeunSpectralTrees.Periods.lower_jet_differential_bound

#check HeunSpectralTrees.Periods.pf_meromorphic
#print HeunSpectralTrees.Periods.pf_meromorphic
#print axioms HeunSpectralTrees.Periods.pf_meromorphic

#check HeunSpectralTrees.Periods.pf_homogeneous_zero
#print HeunSpectralTrees.Periods.pf_homogeneous_zero
#print axioms HeunSpectralTrees.Periods.pf_homogeneous_zero

#check HeunSpectralTrees.Periods.pf_sub
#print HeunSpectralTrees.Periods.pf_sub
#print axioms HeunSpectralTrees.Periods.pf_sub

#check HeunSpectralTrees.Periods.pf_unique
#print HeunSpectralTrees.Periods.pf_unique
#print axioms HeunSpectralTrees.Periods.pf_unique

#check HeunSpectralTrees.Periods.eval_zero_reverse
#print HeunSpectralTrees.Periods.eval_zero_reverse
#print axioms HeunSpectralTrees.Periods.eval_zero_reverse

#check HeunSpectralTrees.Periods.bandPole
#print HeunSpectralTrees.Periods.bandPole
#print axioms HeunSpectralTrees.Periods.bandPole

#check HeunSpectralTrees.Periods.uniform_band_pole
#print HeunSpectralTrees.Periods.uniform_band_pole
#print axioms HeunSpectralTrees.Periods.uniform_band_pole

#check HeunSpectralTrees.Periods.bandPole.zero_iff
#print HeunSpectralTrees.Periods.bandPole.zero_iff
#print axioms HeunSpectralTrees.Periods.bandPole.zero_iff

#check HeunSpectralTrees.Periods.bandPole.at_one
#print HeunSpectralTrees.Periods.bandPole.at_one
#print axioms HeunSpectralTrees.Periods.bandPole.at_one

#check HeunSpectralTrees.Periods.bandPole.pullback
#print HeunSpectralTrees.Periods.bandPole.pullback
#print axioms HeunSpectralTrees.Periods.bandPole.pullback

#check HeunSpectralTrees.Operator.signed_toLaurent
#print HeunSpectralTrees.Operator.signed_toLaurent
#print axioms HeunSpectralTrees.Operator.signed_toLaurent

#check HeunSpectralTrees.Operator.symbol_invert
#print HeunSpectralTrees.Operator.symbol_invert
#print axioms HeunSpectralTrees.Operator.symbol_invert

#check HeunSpectralTrees.Operator.symbol_reverse
#print HeunSpectralTrees.Operator.symbol_reverse
#print axioms HeunSpectralTrees.Operator.symbol_reverse

#check HeunSpectralTrees.Operator.CoefficientsTendsto
#print HeunSpectralTrees.Operator.CoefficientsTendsto
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto

#check HeunSpectralTrees.Operator.CoefficientsTendsto.signedCoeff
#print HeunSpectralTrees.Operator.CoefficientsTendsto.signedCoeff
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.signedCoeff

#check HeunSpectralTrees.Operator.CoefficientsTendsto.lambda
#print HeunSpectralTrees.Operator.CoefficientsTendsto.lambda
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.lambda

#check HeunSpectralTrees.Operator.CoefficientsTendsto.separated
#print HeunSpectralTrees.Operator.CoefficientsTendsto.separated
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.separated

#check HeunSpectralTrees.Operator.shifted_site
#print HeunSpectralTrees.Operator.shifted_site
#print axioms HeunSpectralTrees.Operator.shifted_site

#check HeunSpectralTrees.Operator.CoefficientsTendsto.entry
#print HeunSpectralTrees.Operator.CoefficientsTendsto.entry
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.entry

#check HeunSpectralTrees.Operator.CoefficientsTendsto.iterates
#print HeunSpectralTrees.Operator.CoefficientsTendsto.iterates
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.iterates

#check HeunSpectralTrees.Operator.CoefficientsTendsto.diagonal
#print HeunSpectralTrees.Operator.CoefficientsTendsto.diagonal
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.diagonal

#check HeunSpectralTrees.Operator.site_norm_le
#print HeunSpectralTrees.Operator.site_norm_le
#print axioms HeunSpectralTrees.Operator.site_norm_le

#check HeunSpectralTrees.Operator.normalized_falling_le
#print HeunSpectralTrees.Operator.normalized_falling_le
#print axioms HeunSpectralTrees.Operator.normalized_falling_le

#check HeunSpectralTrees.Operator.lower_falling_le
#print HeunSpectralTrees.Operator.lower_falling_le
#print axioms HeunSpectralTrees.Operator.lower_falling_le

#check HeunSpectralTrees.Operator.falling_error
#print HeunSpectralTrees.Operator.falling_error
#print axioms HeunSpectralTrees.Operator.falling_error

#check HeunSpectralTrees.Operator.rate
#print HeunSpectralTrees.Operator.rate
#print axioms HeunSpectralTrees.Operator.rate

#check HeunSpectralTrees.Operator.combination_error
#print HeunSpectralTrees.Operator.combination_error
#print axioms HeunSpectralTrees.Operator.combination_error

#check HeunSpectralTrees.Operator.frozen
#print HeunSpectralTrees.Operator.frozen
#print axioms HeunSpectralTrees.Operator.frozen

#check HeunSpectralTrees.Operator.truncateSite
#print HeunSpectralTrees.Operator.truncateSite
#print axioms HeunSpectralTrees.Operator.truncateSite

#check HeunSpectralTrees.Operator.truncateSite_apply
#print HeunSpectralTrees.Operator.truncateSite_apply
#print axioms HeunSpectralTrees.Operator.truncateSite_apply

#check HeunSpectralTrees.Operator.frozen_row
#print HeunSpectralTrees.Operator.frozen_row
#print axioms HeunSpectralTrees.Operator.frozen_row

#check HeunSpectralTrees.Operator.frozen_power_interior
#print HeunSpectralTrees.Operator.frozen_power_interior
#print axioms HeunSpectralTrees.Operator.frozen_power_interior

#check HeunSpectralTrees.Operator.rowBound
#print HeunSpectralTrees.Operator.rowBound
#print axioms HeunSpectralTrees.Operator.rowBound

#check HeunSpectralTrees.Operator.frozen_power_bound
#print HeunSpectralTrees.Operator.frozen_power_bound
#print axioms HeunSpectralTrees.Operator.frozen_power_bound

#check HeunSpectralTrees.Selection.continuous_circle_center
#print HeunSpectralTrees.Selection.continuous_circle_center
#print axioms HeunSpectralTrees.Selection.continuous_circle_center

#check HeunSpectralTrees.Selection.circle_center_logKernel
#print HeunSpectralTrees.Selection.circle_center_logKernel
#print axioms HeunSpectralTrees.Selection.circle_center_logKernel

#check HeunSpectralTrees.Selection.barTest
#print HeunSpectralTrees.Selection.barTest
#print axioms HeunSpectralTrees.Selection.barTest

#check HeunSpectralTrees.Selection.barTest_ofReal
#print HeunSpectralTrees.Selection.barTest_ofReal
#print axioms HeunSpectralTrees.Selection.barTest_ofReal

#check HeunSpectralTrees.Selection.chartField_test
#print HeunSpectralTrees.Selection.chartField_test
#print axioms HeunSpectralTrees.Selection.chartField_test

#check HeunSpectralTrees.Selection.chartPotential_test
#print HeunSpectralTrees.Selection.chartPotential_test
#print axioms HeunSpectralTrees.Selection.chartPotential_test

#check HeunSpectralTrees.Selection.separable_add_constant
#print HeunSpectralTrees.Selection.separable_add_constant
#print axioms HeunSpectralTrees.Selection.separable_add_constant

#check HeunSpectralTrees.Selection.perturbConstant
#print HeunSpectralTrees.Selection.perturbConstant
#print axioms HeunSpectralTrees.Selection.perturbConstant

#check HeunSpectralTrees.Selection.perturbConstant_monicPolynomial
#print HeunSpectralTrees.Selection.perturbConstant_monicPolynomial
#print axioms HeunSpectralTrees.Selection.perturbConstant_monicPolynomial

#check HeunSpectralTrees.Selection.separable_dense_open
#print HeunSpectralTrees.Selection.separable_dense_open
#print axioms HeunSpectralTrees.Selection.separable_dense_open

#check HeunSpectralTrees.Selection.joint_preconnected
#print HeunSpectralTrees.Selection.joint_preconnected
#print axioms HeunSpectralTrees.Selection.joint_preconnected

#check HeunSpectralTrees.Selection.diskPrimitive
#print HeunSpectralTrees.Selection.diskPrimitive
#print axioms HeunSpectralTrees.Selection.diskPrimitive

#check HeunSpectralTrees.Selection.disk_slit
#print HeunSpectralTrees.Selection.disk_slit
#print axioms HeunSpectralTrees.Selection.disk_slit

#check HeunSpectralTrees.Selection.continuousOn_diskLog
#print HeunSpectralTrees.Selection.continuousOn_diskLog
#print axioms HeunSpectralTrees.Selection.continuousOn_diskLog

#check HeunSpectralTrees.Selection.integrable_diskLog
#print HeunSpectralTrees.Selection.integrable_diskLog
#print axioms HeunSpectralTrees.Selection.integrable_diskLog

#check HeunSpectralTrees.Selection.hasDerivAt_diskPrimitive
#print HeunSpectralTrees.Selection.hasDerivAt_diskPrimitive
#print axioms HeunSpectralTrees.Selection.hasDerivAt_diskPrimitive

#check HeunSpectralTrees.Selection.analytic_diskPrimitive
#print HeunSpectralTrees.Selection.analytic_diskPrimitive
#print axioms HeunSpectralTrees.Selection.analytic_diskPrimitive

#check HeunSpectralTrees.Selection.analytic_re_diskPrimitive
#print HeunSpectralTrees.Selection.analytic_re_diskPrimitive
#print axioms HeunSpectralTrees.Selection.analytic_re_diskPrimitive

#check HeunSpectralTrees.Selection.re_diskPrimitive
#print HeunSpectralTrees.Selection.re_diskPrimitive
#print axioms HeunSpectralTrees.Selection.re_diskPrimitive

#check HeunSpectralTrees.Selection.tendsto_separationCost
#print HeunSpectralTrees.Selection.tendsto_separationCost
#print axioms HeunSpectralTrees.Selection.tendsto_separationCost

#check HeunSpectralTrees.Selection.eventually_exact
#print HeunSpectralTrees.Selection.eventually_exact
#print axioms HeunSpectralTrees.Selection.eventually_exact

#check HeunSpectralTrees.Selection.exists_eigen_sequence
#print HeunSpectralTrees.Selection.exists_eigen_sequence
#print axioms HeunSpectralTrees.Selection.exists_eigen_sequence

#check HeunSpectralTrees.Selection.lambda_normalized
#print HeunSpectralTrees.Selection.lambda_normalized
#print axioms HeunSpectralTrees.Selection.lambda_normalized

#check HeunSpectralTrees.Selection.support_spectralMeasure
#print HeunSpectralTrees.Selection.support_spectralMeasure
#print axioms HeunSpectralTrees.Selection.support_spectralMeasure

#check HeunSpectralTrees.Selection.eventually_hit_support
#print HeunSpectralTrees.Selection.eventually_hit_support
#print axioms HeunSpectralTrees.Selection.eventually_hit_support

#check HeunSpectralTrees.Selection.lower_inclusion
#print HeunSpectralTrees.Selection.lower_inclusion
#print axioms HeunSpectralTrees.Selection.lower_inclusion

#check HeunSpectralTrees.Selection.upper_inclusion
#print HeunSpectralTrees.Selection.upper_inclusion
#print axioms HeunSpectralTrees.Selection.upper_inclusion

#check HeunSpectralTrees.Selection.tendsto_hausdorffDist_of_exclusion
#print HeunSpectralTrees.Selection.tendsto_hausdorffDist_of_exclusion
#print axioms HeunSpectralTrees.Selection.tendsto_hausdorffDist_of_exclusion

#check HeunSpectralTrees.Selection.tendsto_moving_eval
#print HeunSpectralTrees.Selection.tendsto_moving_eval
#print axioms HeunSpectralTrees.Selection.tendsto_moving_eval

#check HeunSpectralTrees.Selection.tendsto_lower_sum
#print HeunSpectralTrees.Selection.tendsto_lower_sum
#print axioms HeunSpectralTrees.Selection.tendsto_lower_sum

#check HeunSpectralTrees.Selection.extremal_no_escape
#print HeunSpectralTrees.Selection.extremal_no_escape
#print axioms HeunSpectralTrees.Selection.extremal_no_escape

#check HeunSpectralTrees.Selection.roots_eventually_bounded
#print HeunSpectralTrees.Selection.roots_eventually_bounded
#print axioms HeunSpectralTrees.Selection.roots_eventually_bounded

#check HeunSpectralTrees.Selection.extremal_limit_root
#print HeunSpectralTrees.Selection.extremal_limit_root
#print axioms HeunSpectralTrees.Selection.extremal_limit_root

#check HeunSpectralTrees.Selection.logBump
#print HeunSpectralTrees.Selection.logBump
#print axioms HeunSpectralTrees.Selection.logBump

#check HeunSpectralTrees.Selection.continuous_logBump
#print HeunSpectralTrees.Selection.continuous_logBump
#print axioms HeunSpectralTrees.Selection.continuous_logBump

#check HeunSpectralTrees.Selection.logBump_zero
#print HeunSpectralTrees.Selection.logBump_zero
#print axioms HeunSpectralTrees.Selection.logBump_zero

#check HeunSpectralTrees.Selection.logBump_nonneg
#print HeunSpectralTrees.Selection.logBump_nonneg
#print axioms HeunSpectralTrees.Selection.logBump_nonneg

#check HeunSpectralTrees.Selection.logBump_integrable
#print HeunSpectralTrees.Selection.logBump_integrable
#print axioms HeunSpectralTrees.Selection.logBump_integrable

#check HeunSpectralTrees.Selection.integral_logBump_pos
#print HeunSpectralTrees.Selection.integral_logBump_pos
#print axioms HeunSpectralTrees.Selection.integral_logBump_pos

#check HeunSpectralTrees.Selection.average_logBump
#print HeunSpectralTrees.Selection.average_logBump
#print axioms HeunSpectralTrees.Selection.average_logBump

#check HeunSpectralTrees.Selection.eq_of_ae_logKernel_eq
#print HeunSpectralTrees.Selection.eq_of_ae_logKernel_eq
#print axioms HeunSpectralTrees.Selection.eq_of_ae_logKernel_eq

#check HeunSpectralTrees.Selection.coefficientsOfRoots
#print HeunSpectralTrees.Selection.coefficientsOfRoots
#print axioms HeunSpectralTrees.Selection.coefficientsOfRoots

#check HeunSpectralTrees.Selection.monicPolynomial_coefficientsOfRoots
#print HeunSpectralTrees.Selection.monicPolynomial_coefficientsOfRoots
#print axioms HeunSpectralTrees.Selection.monicPolynomial_coefficientsOfRoots

#check HeunSpectralTrees.Selection.coefficientsOfRoots_surjective
#print HeunSpectralTrees.Selection.coefficientsOfRoots_surjective
#print axioms HeunSpectralTrees.Selection.coefficientsOfRoots_surjective

#check HeunSpectralTrees.Selection.analyticAt_coefficientsOfRoots
#print HeunSpectralTrees.Selection.analyticAt_coefficientsOfRoots
#print axioms HeunSpectralTrees.Selection.analyticAt_coefficientsOfRoots

#check HeunSpectralTrees.Selection.continuous_coefficientsOfRoots
#print HeunSpectralTrees.Selection.continuous_coefficientsOfRoots
#print axioms HeunSpectralTrees.Selection.continuous_coefficientsOfRoots

#check HeunSpectralTrees.Selection.jointOfRoots
#print HeunSpectralTrees.Selection.jointOfRoots
#print axioms HeunSpectralTrees.Selection.jointOfRoots

#check HeunSpectralTrees.Selection.analyticAt_jointOfRoots
#print HeunSpectralTrees.Selection.analyticAt_jointOfRoots
#print axioms HeunSpectralTrees.Selection.analyticAt_jointOfRoots

#check HeunSpectralTrees.Selection.slopeCone
#print HeunSpectralTrees.Selection.slopeCone
#print axioms HeunSpectralTrees.Selection.slopeCone

#check HeunSpectralTrees.Selection.slopeIndicator
#print HeunSpectralTrees.Selection.slopeIndicator
#print axioms HeunSpectralTrees.Selection.slopeIndicator

#check HeunSpectralTrees.Selection.locallyIntegrable_slopeIndicator
#print HeunSpectralTrees.Selection.locallyIntegrable_slopeIndicator
#print axioms HeunSpectralTrees.Selection.locallyIntegrable_slopeIndicator

#check HeunSpectralTrees.Selection.increasing_slopeIndicator
#print HeunSpectralTrees.Selection.increasing_slopeIndicator
#print axioms HeunSpectralTrees.Selection.increasing_slopeIndicator

#check HeunSpectralTrees.Finite.Low.block_03
#print HeunSpectralTrees.Finite.Low.block_03
#print axioms HeunSpectralTrees.Finite.Low.block_03

#check HeunSpectralTrees.Finite.High.Datum
#print HeunSpectralTrees.Finite.High.Datum
#print axioms HeunSpectralTrees.Finite.High.Datum

#check HeunSpectralTrees.Finite.High.hatπ
#print HeunSpectralTrees.Finite.High.hatπ
#print axioms HeunSpectralTrees.Finite.High.hatπ

#check HeunSpectralTrees.Finite.High.aLo
#print HeunSpectralTrees.Finite.High.aLo
#print axioms HeunSpectralTrees.Finite.High.aLo

#check HeunSpectralTrees.Finite.High.Datum.c
#print HeunSpectralTrees.Finite.High.Datum.c
#print axioms HeunSpectralTrees.Finite.High.Datum.c

#check HeunSpectralTrees.Finite.High.Datum.d
#print HeunSpectralTrees.Finite.High.Datum.d
#print axioms HeunSpectralTrees.Finite.High.Datum.d

#check HeunSpectralTrees.Finite.High.Datum.y
#print HeunSpectralTrees.Finite.High.Datum.y
#print axioms HeunSpectralTrees.Finite.High.Datum.y

#check HeunSpectralTrees.Finite.High.Datum.r
#print HeunSpectralTrees.Finite.High.Datum.r
#print axioms HeunSpectralTrees.Finite.High.Datum.r

#check HeunSpectralTrees.Finite.High.Datum.ρ
#print HeunSpectralTrees.Finite.High.Datum.ρ
#print axioms HeunSpectralTrees.Finite.High.Datum.ρ

#check HeunSpectralTrees.Finite.High.Datum.t
#print HeunSpectralTrees.Finite.High.Datum.t
#print axioms HeunSpectralTrees.Finite.High.Datum.t

#check HeunSpectralTrees.Finite.High.Datum.R
#print HeunSpectralTrees.Finite.High.Datum.R
#print axioms HeunSpectralTrees.Finite.High.Datum.R

#check HeunSpectralTrees.Finite.High.Datum.G
#print HeunSpectralTrees.Finite.High.Datum.G
#print axioms HeunSpectralTrees.Finite.High.Datum.G

#check HeunSpectralTrees.Finite.High.Datum.H
#print HeunSpectralTrees.Finite.High.Datum.H
#print axioms HeunSpectralTrees.Finite.High.Datum.H

#check HeunSpectralTrees.Finite.High.Datum.u
#print HeunSpectralTrees.Finite.High.Datum.u
#print axioms HeunSpectralTrees.Finite.High.Datum.u

#check HeunSpectralTrees.Finite.High.Datum.F
#print HeunSpectralTrees.Finite.High.Datum.F
#print axioms HeunSpectralTrees.Finite.High.Datum.F

#check HeunSpectralTrees.Finite.High.Datum.b
#print HeunSpectralTrees.Finite.High.Datum.b
#print axioms HeunSpectralTrees.Finite.High.Datum.b

#check HeunSpectralTrees.Finite.High.Datum.g
#print HeunSpectralTrees.Finite.High.Datum.g
#print axioms HeunSpectralTrees.Finite.High.Datum.g

#check HeunSpectralTrees.Finite.High.Datum.Y
#print HeunSpectralTrees.Finite.High.Datum.Y
#print axioms HeunSpectralTrees.Finite.High.Datum.Y

#check HeunSpectralTrees.Finite.High.Datum.W
#print HeunSpectralTrees.Finite.High.Datum.W
#print axioms HeunSpectralTrees.Finite.High.Datum.W

#check HeunSpectralTrees.Finite.High.Datum.V
#print HeunSpectralTrees.Finite.High.Datum.V
#print axioms HeunSpectralTrees.Finite.High.Datum.V

#check HeunSpectralTrees.Finite.High.Datum.U
#print HeunSpectralTrees.Finite.High.Datum.U
#print axioms HeunSpectralTrees.Finite.High.Datum.U

#check HeunSpectralTrees.Finite.High.Datum.L
#print HeunSpectralTrees.Finite.High.Datum.L
#print axioms HeunSpectralTrees.Finite.High.Datum.L

#check HeunSpectralTrees.Finite.High.Datum.M
#print HeunSpectralTrees.Finite.High.Datum.M
#print axioms HeunSpectralTrees.Finite.High.Datum.M

#check HeunSpectralTrees.Finite.High.Datum.Lstar
#print HeunSpectralTrees.Finite.High.Datum.Lstar
#print axioms HeunSpectralTrees.Finite.High.Datum.Lstar

#check HeunSpectralTrees.Finite.High.Datum.Lambda
#print HeunSpectralTrees.Finite.High.Datum.Lambda
#print axioms HeunSpectralTrees.Finite.High.Datum.Lambda

#check HeunSpectralTrees.Finite.High.Datum.r2
#print HeunSpectralTrees.Finite.High.Datum.r2
#print axioms HeunSpectralTrees.Finite.High.Datum.r2

#check HeunSpectralTrees.Finite.High.Datum.cost
#print HeunSpectralTrees.Finite.High.Datum.cost
#print axioms HeunSpectralTrees.Finite.High.Datum.cost

#check HeunSpectralTrees.Finite.High.Datum.f₁
#print HeunSpectralTrees.Finite.High.Datum.f₁
#print axioms HeunSpectralTrees.Finite.High.Datum.f₁

#check HeunSpectralTrees.Finite.High.Datum.f₂
#print HeunSpectralTrees.Finite.High.Datum.f₂
#print axioms HeunSpectralTrees.Finite.High.Datum.f₂

#check HeunSpectralTrees.Finite.High.Datum.f₁'
#print HeunSpectralTrees.Finite.High.Datum.f₁'
#print axioms HeunSpectralTrees.Finite.High.Datum.f₁'

#check HeunSpectralTrees.Finite.High.Datum.f₂'
#print HeunSpectralTrees.Finite.High.Datum.f₂'
#print axioms HeunSpectralTrees.Finite.High.Datum.f₂'

#check HeunSpectralTrees.Finite.High.Datum.poly
#print HeunSpectralTrees.Finite.High.Datum.poly
#print axioms HeunSpectralTrees.Finite.High.Datum.poly

#check HeunSpectralTrees.Finite.High.Datum.Estimate
#print HeunSpectralTrees.Finite.High.Datum.Estimate
#print axioms HeunSpectralTrees.Finite.High.Datum.Estimate

#check HeunSpectralTrees.Finite.High.Datum.Bounds
#print HeunSpectralTrees.Finite.High.Datum.Bounds
#print axioms HeunSpectralTrees.Finite.High.Datum.Bounds

#check HeunSpectralTrees.Finite.High.Datum.bounds
#print HeunSpectralTrees.Finite.High.Datum.bounds
#print axioms HeunSpectralTrees.Finite.High.Datum.bounds

#check HeunSpectralTrees.Finite.High.Datum.r2_lt
#print HeunSpectralTrees.Finite.High.Datum.r2_lt
#print axioms HeunSpectralTrees.Finite.High.Datum.r2_lt

#check HeunSpectralTrees.Finite.High.Datum.lambda_nonneg
#print HeunSpectralTrees.Finite.High.Datum.lambda_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.lambda_nonneg

#check HeunSpectralTrees.Finite.High.piLower
#print HeunSpectralTrees.Finite.High.piLower
#print axioms HeunSpectralTrees.Finite.High.piLower

#check HeunSpectralTrees.Finite.High.piUpper
#print HeunSpectralTrees.Finite.High.piUpper
#print axioms HeunSpectralTrees.Finite.High.piUpper

#check HeunSpectralTrees.Finite.High.argument
#print HeunSpectralTrees.Finite.High.argument
#print axioms HeunSpectralTrees.Finite.High.argument

#check HeunSpectralTrees.Finite.High.argumentUpper
#print HeunSpectralTrees.Finite.High.argumentUpper
#print axioms HeunSpectralTrees.Finite.High.argumentUpper

#check HeunSpectralTrees.Finite.High.target
#print HeunSpectralTrees.Finite.High.target
#print axioms HeunSpectralTrees.Finite.High.target

#check HeunSpectralTrees.Finite.High.targetLower
#print HeunSpectralTrees.Finite.High.targetLower
#print axioms HeunSpectralTrees.Finite.High.targetLower

#check HeunSpectralTrees.Finite.High.pi_bounds
#print HeunSpectralTrees.Finite.High.pi_bounds
#print axioms HeunSpectralTrees.Finite.High.pi_bounds

#check HeunSpectralTrees.Finite.High.sincLower_nonneg
#print HeunSpectralTrees.Finite.High.sincLower_nonneg
#print axioms HeunSpectralTrees.Finite.High.sincLower_nonneg

#check HeunSpectralTrees.Finite.High.sincLower_anti
#print HeunSpectralTrees.Finite.High.sincLower_anti
#print axioms HeunSpectralTrees.Finite.High.sincLower_anti

#check HeunSpectralTrees.Finite.High.argument_pos
#print HeunSpectralTrees.Finite.High.argument_pos
#print axioms HeunSpectralTrees.Finite.High.argument_pos

#check HeunSpectralTrees.Finite.High.argument_bound
#print HeunSpectralTrees.Finite.High.argument_bound
#print axioms HeunSpectralTrees.Finite.High.argument_bound

#check HeunSpectralTrees.Finite.High.argumentUpper_bound
#print HeunSpectralTrees.Finite.High.argumentUpper_bound
#print axioms HeunSpectralTrees.Finite.High.argumentUpper_bound

#check HeunSpectralTrees.Finite.High.target_identity
#print HeunSpectralTrees.Finite.High.target_identity
#print axioms HeunSpectralTrees.Finite.High.target_identity

#check HeunSpectralTrees.Finite.High.target_lower
#print HeunSpectralTrees.Finite.High.target_lower
#print axioms HeunSpectralTrees.Finite.High.target_lower

#check HeunSpectralTrees.Finite.Low.contour
#print HeunSpectralTrees.Finite.Low.contour
#print axioms HeunSpectralTrees.Finite.Low.contour

#check HeunSpectralTrees.Finite.Low.project_contour
#print HeunSpectralTrees.Finite.Low.project_contour
#print axioms HeunSpectralTrees.Finite.Low.project_contour

#check HeunSpectralTrees.Finite.Low.phase_ne
#print HeunSpectralTrees.Finite.Low.phase_ne
#print axioms HeunSpectralTrees.Finite.Low.phase_ne

#check HeunSpectralTrees.Finite.Low.phase_one
#print HeunSpectralTrees.Finite.Low.phase_one
#print axioms HeunSpectralTrees.Finite.Low.phase_one

#check HeunSpectralTrees.Finite.Low.phase_conj
#print HeunSpectralTrees.Finite.Low.phase_conj
#print axioms HeunSpectralTrees.Finite.Low.phase_conj

#check HeunSpectralTrees.Finite.Low.phase_turn
#print HeunSpectralTrees.Finite.Low.phase_turn
#print axioms HeunSpectralTrees.Finite.Low.phase_turn

#check HeunSpectralTrees.Finite.Low.cuts_forward_inverse
#print HeunSpectralTrees.Finite.Low.cuts_forward_inverse
#print axioms HeunSpectralTrees.Finite.Low.cuts_forward_inverse

#check HeunSpectralTrees.Finite.Low.cuts_inverse_forward
#print HeunSpectralTrees.Finite.Low.cuts_inverse_forward
#print axioms HeunSpectralTrees.Finite.Low.cuts_inverse_forward

#check HeunSpectralTrees.Finite.Low.cuts_sum
#print HeunSpectralTrees.Finite.Low.cuts_sum
#print axioms HeunSpectralTrees.Finite.Low.cuts_sum

#check HeunSpectralTrees.Finite.Low.cuts_halfplane
#print HeunSpectralTrees.Finite.Low.cuts_halfplane
#print axioms HeunSpectralTrees.Finite.Low.cuts_halfplane

#check HeunSpectralTrees.Finite.Low.cuts_forward_area
#print HeunSpectralTrees.Finite.Low.cuts_forward_area
#print axioms HeunSpectralTrees.Finite.Low.cuts_forward_area

#check HeunSpectralTrees.Finite.Low.cuts_inverse_area
#print HeunSpectralTrees.Finite.Low.cuts_inverse_area
#print axioms HeunSpectralTrees.Finite.Low.cuts_inverse_area

#check HeunSpectralTrees.Finite.Low.area_append
#print HeunSpectralTrees.Finite.Low.area_append
#print axioms HeunSpectralTrees.Finite.Low.area_append

#check HeunSpectralTrees.Finite.Low.area_cyclic
#print HeunSpectralTrees.Finite.Low.area_cyclic
#print axioms HeunSpectralTrees.Finite.Low.area_cyclic

#check HeunSpectralTrees.Finite.Low.log_path
#print HeunSpectralTrees.Finite.Low.log_path
#print axioms HeunSpectralTrees.Finite.Low.log_path

#check HeunSpectralTrees.Finite.Low.gap_continuous
#print HeunSpectralTrees.Finite.Low.gap_continuous
#print axioms HeunSpectralTrees.Finite.Low.gap_continuous

#check HeunSpectralTrees.Phase.Test
#print HeunSpectralTrees.Phase.Test
#print axioms HeunSpectralTrees.Phase.Test

#check HeunSpectralTrees.Phase.Tested
#print HeunSpectralTrees.Phase.Tested
#print axioms HeunSpectralTrees.Phase.Tested

#check HeunSpectralTrees.Phase.Tested.cap
#print HeunSpectralTrees.Phase.Tested.cap
#print axioms HeunSpectralTrees.Phase.Tested.cap

#check HeunSpectralTrees.Phase.Tested.seam
#print HeunSpectralTrees.Phase.Tested.seam
#print axioms HeunSpectralTrees.Phase.Tested.seam

#check HeunSpectralTrees.Phase.Tested.first
#print HeunSpectralTrees.Phase.Tested.first
#print axioms HeunSpectralTrees.Phase.Tested.first

#check HeunSpectralTrees.Phase.Tested.second
#print HeunSpectralTrees.Phase.Tested.second
#print axioms HeunSpectralTrees.Phase.Tested.second

#check HeunSpectralTrees.Phase.Tested.negative
#print HeunSpectralTrees.Phase.Tested.negative
#print axioms HeunSpectralTrees.Phase.Tested.negative

#check HeunSpectralTrees.Phase.Slabs.neg
#print HeunSpectralTrees.Phase.Slabs.neg
#print axioms HeunSpectralTrees.Phase.Slabs.neg

#check HeunSpectralTrees.Phase.Tested.le
#print HeunSpectralTrees.Phase.Tested.le
#print axioms HeunSpectralTrees.Phase.Tested.le

#check HeunSpectralTrees.Velocity.quotient
#print HeunSpectralTrees.Velocity.quotient
#print axioms HeunSpectralTrees.Velocity.quotient

#check HeunSpectralTrees.Velocity.diff
#print HeunSpectralTrees.Velocity.diff
#print axioms HeunSpectralTrees.Velocity.diff

#check HeunSpectralTrees.Velocity.diffInt
#print HeunSpectralTrees.Velocity.diffInt
#print axioms HeunSpectralTrees.Velocity.diffInt

#check HeunSpectralTrees.Velocity.slope_parts
#print HeunSpectralTrees.Velocity.slope_parts
#print axioms HeunSpectralTrees.Velocity.slope_parts

#check HeunSpectralTrees.Velocity.diff_limit
#print HeunSpectralTrees.Velocity.diff_limit
#print axioms HeunSpectralTrees.Velocity.diff_limit

#check HeunSpectralTrees.Velocity.speed
#print HeunSpectralTrees.Velocity.speed
#print axioms HeunSpectralTrees.Velocity.speed

#check HeunSpectralTrees.Velocity.balance
#print HeunSpectralTrees.Velocity.balance
#print axioms HeunSpectralTrees.Velocity.balance

#check HeunSpectralTrees.Velocity.speed_at
#print HeunSpectralTrees.Velocity.speed_at
#print axioms HeunSpectralTrees.Velocity.speed_at

#check HeunSpectralTrees.Velocity.speed_right
#print HeunSpectralTrees.Velocity.speed_right
#print axioms HeunSpectralTrees.Velocity.speed_right

#check HeunSpectralTrees.Velocity.transport
#print HeunSpectralTrees.Velocity.transport
#print axioms HeunSpectralTrees.Velocity.transport

#check HeunSpectralTrees.LowRadial.moveIn_slide
#print HeunSpectralTrees.LowRadial.moveIn_slide
#print axioms HeunSpectralTrees.LowRadial.moveIn_slide

#check HeunSpectralTrees.LowRadial.local_limit
#print HeunSpectralTrees.LowRadial.local_limit
#print axioms HeunSpectralTrees.LowRadial.local_limit

#check HeunSpectralTrees.LowRadial.analytic_slide
#print HeunSpectralTrees.LowRadial.analytic_slide
#print axioms HeunSpectralTrees.LowRadial.analytic_slide

#check HeunSpectralTrees.LowRadial.axisDensity
#print HeunSpectralTrees.LowRadial.axisDensity
#print axioms HeunSpectralTrees.LowRadial.axisDensity

#check HeunSpectralTrees.LowRadial.positiveCount
#print HeunSpectralTrees.LowRadial.positiveCount
#print axioms HeunSpectralTrees.LowRadial.positiveCount

#check HeunSpectralTrees.LowRadial.negativeCount
#print HeunSpectralTrees.LowRadial.negativeCount
#print axioms HeunSpectralTrees.LowRadial.negativeCount

#check HeunSpectralTrees.LowRadial.AxisIdentity
#print HeunSpectralTrees.LowRadial.AxisIdentity
#print axioms HeunSpectralTrees.LowRadial.AxisIdentity

#check HeunSpectralTrees.LowRadial.AxisData
#print HeunSpectralTrees.LowRadial.AxisData
#print axioms HeunSpectralTrees.LowRadial.AxisData

#check HeunSpectralTrees.LowRadial.chart_joint
#print HeunSpectralTrees.LowRadial.chart_joint
#print axioms HeunSpectralTrees.LowRadial.chart_joint

#check HeunSpectralTrees.LowRadial.outside_projection
#print HeunSpectralTrees.LowRadial.outside_projection
#print axioms HeunSpectralTrees.LowRadial.outside_projection

#check HeunSpectralTrees.LowRadial.tips_interior
#print HeunSpectralTrees.LowRadial.tips_interior
#print axioms HeunSpectralTrees.LowRadial.tips_interior

#check HeunSpectralTrees.LowRadial.positive_of_interior
#print HeunSpectralTrees.LowRadial.positive_of_interior
#print axioms HeunSpectralTrees.LowRadial.positive_of_interior

#check HeunSpectralTrees.LowRadial.slide_above
#print HeunSpectralTrees.LowRadial.slide_above
#print axioms HeunSpectralTrees.LowRadial.slide_above

#check HeunSpectralTrees.LowRadial.OnStrips
#print HeunSpectralTrees.LowRadial.OnStrips
#print axioms HeunSpectralTrees.LowRadial.OnStrips

#check HeunSpectralTrees.LowRadial.transfer
#print HeunSpectralTrees.LowRadial.transfer
#print axioms HeunSpectralTrees.LowRadial.transfer

#check HeunSpectralTrees.LowRadial.RadialStart
#print HeunSpectralTrees.LowRadial.RadialStart
#print axioms HeunSpectralTrees.LowRadial.RadialStart

#check HeunSpectralTrees.LowRadial.radius_moment_pos
#print HeunSpectralTrees.LowRadial.radius_moment_pos
#print axioms HeunSpectralTrees.LowRadial.radius_moment_pos

#check HeunSpectralTrees.LowRadial.radial_moments
#print HeunSpectralTrees.LowRadial.radial_moments
#print axioms HeunSpectralTrees.LowRadial.radial_moments

#check HeunSpectralTrees.LowRadial.expand_linear
#print HeunSpectralTrees.LowRadial.expand_linear
#print axioms HeunSpectralTrees.LowRadial.expand_linear

#check HeunSpectralTrees.LowRadial.initial_rank
#print HeunSpectralTrees.LowRadial.initial_rank
#print axioms HeunSpectralTrees.LowRadial.initial_rank

#check HeunSpectralTrees.LowRadial.integrand
#print HeunSpectralTrees.LowRadial.integrand
#print axioms HeunSpectralTrees.LowRadial.integrand

#check HeunSpectralTrees.LowRadial.integrand_analytic
#print HeunSpectralTrees.LowRadial.integrand_analytic
#print axioms HeunSpectralTrees.LowRadial.integrand_analytic

#check HeunSpectralTrees.LowRadial.moment_response
#print HeunSpectralTrees.LowRadial.moment_response
#print axioms HeunSpectralTrees.LowRadial.moment_response

#check HeunSpectralTrees.LowRadial.arm_radius
#print HeunSpectralTrees.LowRadial.arm_radius
#print axioms HeunSpectralTrees.LowRadial.arm_radius

#check HeunSpectralTrees.LowRadial.vanishes_transport
#print HeunSpectralTrees.LowRadial.vanishes_transport
#print axioms HeunSpectralTrees.LowRadial.vanishes_transport

#check HeunSpectralTrees.LowRadial.cyclic_run
#print HeunSpectralTrees.LowRadial.cyclic_run
#print axioms HeunSpectralTrees.LowRadial.cyclic_run

#check HeunSpectralTrees.LowRadial.Rays
#print HeunSpectralTrees.LowRadial.Rays
#print axioms HeunSpectralTrees.LowRadial.Rays

#check HeunSpectralTrees.LowRadial.vertex_rays
#print HeunSpectralTrees.LowRadial.vertex_rays
#print axioms HeunSpectralTrees.LowRadial.vertex_rays

#check HeunSpectralTrees.LowRadial.radii_distinct
#print HeunSpectralTrees.LowRadial.radii_distinct
#print axioms HeunSpectralTrees.LowRadial.radii_distinct

#check HeunSpectralTrees.Spatial.Parameters.within
#print HeunSpectralTrees.Spatial.Parameters.within
#print axioms HeunSpectralTrees.Spatial.Parameters.within

#check HeunSpectralTrees.Spatial.Certificate.row
#print HeunSpectralTrees.Spatial.Certificate.row
#print axioms HeunSpectralTrees.Spatial.Certificate.row

#check HeunSpectralTrees.Spatial.Circle.product_series
#print HeunSpectralTrees.Spatial.Circle.product_series
#print axioms HeunSpectralTrees.Spatial.Circle.product_series

#check HeunSpectralTrees.Spatial.Circle.product_coeff
#print HeunSpectralTrees.Spatial.Circle.product_coeff
#print axioms HeunSpectralTrees.Spatial.Circle.product_coeff

#check HeunSpectralTrees.Spatial.compact_deriv
#print HeunSpectralTrees.Spatial.compact_deriv
#print axioms HeunSpectralTrees.Spatial.compact_deriv

#check HeunSpectralTrees.Spatial.turnK
#print HeunSpectralTrees.Spatial.turnK
#print axioms HeunSpectralTrees.Spatial.turnK

#check HeunSpectralTrees.Spatial.turnD
#print HeunSpectralTrees.Spatial.turnD
#print axioms HeunSpectralTrees.Spatial.turnD

#check HeunSpectralTrees.Spatial.turnDD
#print HeunSpectralTrees.Spatial.turnDD
#print axioms HeunSpectralTrees.Spatial.turnDD

#check HeunSpectralTrees.Spatial.mean
#print HeunSpectralTrees.Spatial.mean
#print axioms HeunSpectralTrees.Spatial.mean

#check HeunSpectralTrees.Spatial.meanD
#print HeunSpectralTrees.Spatial.meanD
#print axioms HeunSpectralTrees.Spatial.meanD

#check HeunSpectralTrees.Spatial.meanDD
#print HeunSpectralTrees.Spatial.meanDD
#print axioms HeunSpectralTrees.Spatial.meanDD

#check HeunSpectralTrees.Spatial.turnDeriv
#print HeunSpectralTrees.Spatial.turnDeriv
#print axioms HeunSpectralTrees.Spatial.turnDeriv

#check HeunSpectralTrees.Spatial.turnSecond
#print HeunSpectralTrees.Spatial.turnSecond
#print axioms HeunSpectralTrees.Spatial.turnSecond

#check HeunSpectralTrees.Spatial.mean_int
#print HeunSpectralTrees.Spatial.mean_int
#print axioms HeunSpectralTrees.Spatial.mean_int

#check HeunSpectralTrees.Spatial.meanDeriv
#print HeunSpectralTrees.Spatial.meanDeriv
#print axioms HeunSpectralTrees.Spatial.meanDeriv

#check HeunSpectralTrees.Spatial.meanSecond
#print HeunSpectralTrees.Spatial.meanSecond
#print axioms HeunSpectralTrees.Spatial.meanSecond

#check HeunSpectralTrees.LowContact.Jump
#print HeunSpectralTrees.LowContact.Jump
#print axioms HeunSpectralTrees.LowContact.Jump

#check HeunSpectralTrees.LowContact.Jump.witness
#print HeunSpectralTrees.LowContact.Jump.witness
#print axioms HeunSpectralTrees.LowContact.Jump.witness

#check HeunSpectralTrees.LowContact.Jump.witness_neg
#print HeunSpectralTrees.LowContact.Jump.witness_neg
#print axioms HeunSpectralTrees.LowContact.Jump.witness_neg

#check HeunSpectralTrees.LowContact.Motion.Broken.injective_near_zero
#print HeunSpectralTrees.LowContact.Motion.Broken.injective_near_zero
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.injective_near_zero

#check HeunSpectralTrees.LowContact.Phase.scale
#print HeunSpectralTrees.LowContact.Phase.scale
#print axioms HeunSpectralTrees.LowContact.Phase.scale

#check HeunSpectralTrees.LowContact.Phase.re_eq
#print HeunSpectralTrees.LowContact.Phase.re_eq
#print axioms HeunSpectralTrees.LowContact.Phase.re_eq

#check HeunSpectralTrees.LowContact.Phase.im_eq
#print HeunSpectralTrees.LowContact.Phase.im_eq
#print axioms HeunSpectralTrees.LowContact.Phase.im_eq

#check HeunSpectralTrees.LowContact.Phase.re_nonneg
#print HeunSpectralTrees.LowContact.Phase.re_nonneg
#print axioms HeunSpectralTrees.LowContact.Phase.re_nonneg

#check HeunSpectralTrees.LowContact.norm_chord
#print HeunSpectralTrees.LowContact.norm_chord
#print axioms HeunSpectralTrees.LowContact.norm_chord

#check HeunSpectralTrees.LowContact.chord_farther
#print HeunSpectralTrees.LowContact.chord_farther
#print axioms HeunSpectralTrees.LowContact.chord_farther

#check HeunSpectralTrees.LowContact.chord_angle
#print HeunSpectralTrees.LowContact.chord_angle
#print axioms HeunSpectralTrees.LowContact.chord_angle

#check HeunSpectralTrees.LowContact.chord_point
#print HeunSpectralTrees.LowContact.chord_point
#print axioms HeunSpectralTrees.LowContact.chord_point

#check HeunSpectralTrees.LowContact.chord_remainder
#print HeunSpectralTrees.LowContact.chord_remainder
#print axioms HeunSpectralTrees.LowContact.chord_remainder

#check HeunSpectralTrees.LowContact.Z_compare
#print HeunSpectralTrees.LowContact.Z_compare
#print axioms HeunSpectralTrees.LowContact.Z_compare

#check HeunSpectralTrees.Geometry.plane_pathCosts_nonempty
#print HeunSpectralTrees.Geometry.plane_pathCosts_nonempty
#print axioms HeunSpectralTrees.Geometry.plane_pathCosts_nonempty

#check HeunSpectralTrees.Geometry.plane_distanceTo_triangle
#print HeunSpectralTrees.Geometry.plane_distanceTo_triangle
#print axioms HeunSpectralTrees.Geometry.plane_distanceTo_triangle

#check HeunSpectralTrees.Geometry.plane_distanceTo_tendsto_iff
#print HeunSpectralTrees.Geometry.plane_distanceTo_tendsto_iff
#print axioms HeunSpectralTrees.Geometry.plane_distanceTo_tendsto_iff

#check HeunSpectralTrees.Geometry.plane_distanceTo_change
#print HeunSpectralTrees.Geometry.plane_distanceTo_change
#print axioms HeunSpectralTrees.Geometry.plane_distanceTo_change

#check HeunSpectralTrees.Geometry.plane_continuous_distanceTo
#print HeunSpectralTrees.Geometry.plane_continuous_distanceTo
#print axioms HeunSpectralTrees.Geometry.plane_continuous_distanceTo

#check HeunSpectralTrees.Geometry.norm_endFactor
#print HeunSpectralTrees.Geometry.norm_endFactor
#print axioms HeunSpectralTrees.Geometry.norm_endFactor

#check HeunSpectralTrees.Geometry.end_density_lower
#print HeunSpectralTrees.Geometry.end_density_lower
#print axioms HeunSpectralTrees.Geometry.end_density_lower

#check HeunSpectralTrees.Geometry.annular_step
#print HeunSpectralTrees.Geometry.annular_step
#print axioms HeunSpectralTrees.Geometry.annular_step

#check HeunSpectralTrees.Geometry.escape_cost
#print HeunSpectralTrees.Geometry.escape_cost
#print axioms HeunSpectralTrees.Geometry.escape_cost

#check HeunSpectralTrees.Geometry.compact_metric_ball
#print HeunSpectralTrees.Geometry.compact_metric_ball
#print axioms HeunSpectralTrees.Geometry.compact_metric_ball

#check HeunSpectralTrees.Periods.pfCoeff
#print HeunSpectralTrees.Periods.pfCoeff
#print axioms HeunSpectralTrees.Periods.pfCoeff

#check HeunSpectralTrees.Periods.pfCoordinate
#print HeunSpectralTrees.Periods.pfCoordinate
#print axioms HeunSpectralTrees.Periods.pfCoordinate

#check HeunSpectralTrees.Periods.pfRest
#print HeunSpectralTrees.Periods.pfRest
#print axioms HeunSpectralTrees.Periods.pfRest

#check HeunSpectralTrees.Periods.pfSystem
#print HeunSpectralTrees.Periods.pfSystem
#print axioms HeunSpectralTrees.Periods.pfSystem

#check HeunSpectralTrees.Periods.pfJet
#print HeunSpectralTrees.Periods.pfJet
#print axioms HeunSpectralTrees.Periods.pfJet

#check HeunSpectralTrees.Periods.pf_leading
#print HeunSpectralTrees.Periods.pf_leading
#print axioms HeunSpectralTrees.Periods.pf_leading

#check HeunSpectralTrees.Periods.pf_rest_eq
#print HeunSpectralTrees.Periods.pf_rest_eq
#print axioms HeunSpectralTrees.Periods.pf_rest_eq

#check HeunSpectralTrees.Periods.pfJet_deriv
#print HeunSpectralTrees.Periods.pfJet_deriv
#print axioms HeunSpectralTrees.Periods.pfJet_deriv

#check HeunSpectralTrees.Periods.pathOperator
#print HeunSpectralTrees.Periods.pathOperator
#print axioms HeunSpectralTrees.Periods.pathOperator

#check HeunSpectralTrees.Periods.pfWeight
#print HeunSpectralTrees.Periods.pfWeight
#print axioms HeunSpectralTrees.Periods.pfWeight

#check HeunSpectralTrees.Periods.invGap
#print HeunSpectralTrees.Periods.invGap
#print axioms HeunSpectralTrees.Periods.invGap

#check HeunSpectralTrees.Periods.pathOperator_expansion
#print HeunSpectralTrees.Periods.pathOperator_expansion
#print axioms HeunSpectralTrees.Periods.pathOperator_expansion

#check HeunSpectralTrees.Periods.pathOperator_integral
#print HeunSpectralTrees.Periods.pathOperator_integral
#print axioms HeunSpectralTrees.Periods.pathOperator_integral

#check HeunSpectralTrees.Periods.pf_const_mul
#print HeunSpectralTrees.Periods.pf_const_mul
#print axioms HeunSpectralTrees.Periods.pf_const_mul

#check HeunSpectralTrees.Periods.simple_pole_integral
#print HeunSpectralTrees.Periods.simple_pole_integral
#print axioms HeunSpectralTrees.Periods.simple_pole_integral

#check HeunSpectralTrees.Periods.bandDenominator
#print HeunSpectralTrees.Periods.bandDenominator
#print axioms HeunSpectralTrees.Periods.bandDenominator

#check HeunSpectralTrees.Periods.bandDenominator_eval
#print HeunSpectralTrees.Periods.bandDenominator_eval
#print axioms HeunSpectralTrees.Periods.bandDenominator_eval

#check HeunSpectralTrees.Periods.bandDenominator_derivative
#print HeunSpectralTrees.Periods.bandDenominator_derivative
#print axioms HeunSpectralTrees.Periods.bandDenominator_derivative

#check HeunSpectralTrees.Periods.bandPole.contour
#print HeunSpectralTrees.Periods.bandPole.contour
#print axioms HeunSpectralTrees.Periods.bandPole.contour

#check HeunSpectralTrees.Periods.admitsAuxiliary
#print HeunSpectralTrees.Periods.admitsAuxiliary
#print axioms HeunSpectralTrees.Periods.admitsAuxiliary

#check HeunSpectralTrees.Periods.admissible
#print HeunSpectralTrees.Periods.admissible
#print axioms HeunSpectralTrees.Periods.admissible

#check HeunSpectralTrees.Periods.auxiliaryLocus
#print HeunSpectralTrees.Periods.auxiliaryLocus
#print axioms HeunSpectralTrees.Periods.auxiliaryLocus

#check HeunSpectralTrees.Periods.admissible_iff
#print HeunSpectralTrees.Periods.admissible_iff
#print axioms HeunSpectralTrees.Periods.admissible_iff

#check HeunSpectralTrees.Periods.auxiliary_iff_cleared
#print HeunSpectralTrees.Periods.auxiliary_iff_cleared
#print axioms HeunSpectralTrees.Periods.auxiliary_iff_cleared

#check HeunSpectralTrees.Periods.solvesExterior
#print HeunSpectralTrees.Periods.solvesExterior
#print axioms HeunSpectralTrees.Periods.solvesExterior

#check HeunSpectralTrees.Periods.solvesExterior_three
#print HeunSpectralTrees.Periods.solvesExterior_three
#print axioms HeunSpectralTrees.Periods.solvesExterior_three

#check HeunSpectralTrees.Periods.cauchy_exterior_eq
#print HeunSpectralTrees.Periods.cauchy_exterior_eq
#print axioms HeunSpectralTrees.Periods.cauchy_exterior_eq

#check HeunSpectralTrees.Periods.exterior_mass_eq
#print HeunSpectralTrees.Periods.exterior_mass_eq
#print axioms HeunSpectralTrees.Periods.exterior_mass_eq

#check HeunSpectralTrees.Periods.cauchy_ae_eq_on_common_support
#print HeunSpectralTrees.Periods.cauchy_ae_eq_on_common_support
#print axioms HeunSpectralTrees.Periods.cauchy_ae_eq_on_common_support

#check HeunSpectralTrees.Operator.CoefficientsTendsto.entry_bound
#print HeunSpectralTrees.Operator.CoefficientsTendsto.entry_bound
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.entry_bound

#check HeunSpectralTrees.Operator.eigenvalue_bound
#print HeunSpectralTrees.Operator.eigenvalue_bound
#print axioms HeunSpectralTrees.Operator.eigenvalue_bound

#check HeunSpectralTrees.Operator.CoefficientsTendsto.spectra_bounded
#print HeunSpectralTrees.Operator.CoefficientsTendsto.spectra_bounded
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.spectra_bounded

#check HeunSpectralTrees.Operator.continuous_symbolEntry
#print HeunSpectralTrees.Operator.continuous_symbolEntry
#print axioms HeunSpectralTrees.Operator.continuous_symbolEntry

#check HeunSpectralTrees.Operator.continuous_symbol_pow_coeff
#print HeunSpectralTrees.Operator.continuous_symbol_pow_coeff
#print axioms HeunSpectralTrees.Operator.continuous_symbol_pow_coeff

#check HeunSpectralTrees.Operator.moment
#print HeunSpectralTrees.Operator.moment
#print axioms HeunSpectralTrees.Operator.moment

#check HeunSpectralTrees.Operator.CoefficientsTendsto.moments
#print HeunSpectralTrees.Operator.CoefficientsTendsto.moments
#print axioms HeunSpectralTrees.Operator.CoefficientsTendsto.moments

#check HeunSpectralTrees.Operator.moments
#print HeunSpectralTrees.Operator.moments
#print axioms HeunSpectralTrees.Operator.moments

#check HeunSpectralTrees.Operator.CoefficientsBounded
#print HeunSpectralTrees.Operator.CoefficientsBounded
#print axioms HeunSpectralTrees.Operator.CoefficientsBounded

#check HeunSpectralTrees.Operator.CoefficientsBounded.one_le
#print HeunSpectralTrees.Operator.CoefficientsBounded.one_le
#print axioms HeunSpectralTrees.Operator.CoefficientsBounded.one_le

#check HeunSpectralTrees.Operator.CoefficientsBounded.coeff
#print HeunSpectralTrees.Operator.CoefficientsBounded.coeff
#print axioms HeunSpectralTrees.Operator.CoefficientsBounded.coeff

#check HeunSpectralTrees.Operator.CoefficientsBounded.lambda_error
#print HeunSpectralTrees.Operator.CoefficientsBounded.lambda_error
#print axioms HeunSpectralTrees.Operator.CoefficientsBounded.lambda_error

#check HeunSpectralTrees.Operator.denominator_lower
#print HeunSpectralTrees.Operator.denominator_lower
#print axioms HeunSpectralTrees.Operator.denominator_lower

#check HeunSpectralTrees.Operator.ratio_error
#print HeunSpectralTrees.Operator.ratio_error
#print axioms HeunSpectralTrees.Operator.ratio_error

#check HeunSpectralTrees.Operator.CoefficientsBounded.entry_error
#print HeunSpectralTrees.Operator.CoefficientsBounded.entry_error
#print axioms HeunSpectralTrees.Operator.CoefficientsBounded.entry_error

#check HeunSpectralTrees.Selection.logKernel_integrable_identity
#print HeunSpectralTrees.Selection.logKernel_integrable_identity
#print axioms HeunSpectralTrees.Selection.logKernel_integrable_identity

#check HeunSpectralTrees.Selection.chartPotential_limit
#print HeunSpectralTrees.Selection.chartPotential_limit
#print axioms HeunSpectralTrees.Selection.chartPotential_limit

#check HeunSpectralTrees.Selection.chartField_limit
#print HeunSpectralTrees.Selection.chartField_limit
#print axioms HeunSpectralTrees.Selection.chartField_limit

#check HeunSpectralTrees.Selection.convex_slopeCone
#print HeunSpectralTrees.Selection.convex_slopeCone
#print axioms HeunSpectralTrees.Selection.convex_slopeCone

#check HeunSpectralTrees.Selection.strict_slope_interior
#print HeunSpectralTrees.Selection.strict_slope_interior
#print axioms HeunSpectralTrees.Selection.strict_slope_interior

#check HeunSpectralTrees.Selection.axial_strict
#print HeunSpectralTrees.Selection.axial_strict
#print axioms HeunSpectralTrees.Selection.axial_strict

#check HeunSpectralTrees.Selection.slope_shift_interior
#print HeunSpectralTrees.Selection.slope_shift_interior
#print axioms HeunSpectralTrees.Selection.slope_shift_interior

#check HeunSpectralTrees.Selection.convex_slope_region
#print HeunSpectralTrees.Selection.convex_slope_region
#print axioms HeunSpectralTrees.Selection.convex_slope_region

#check HeunSpectralTrees.Selection.slope_region_closure
#print HeunSpectralTrees.Selection.slope_region_closure
#print axioms HeunSpectralTrees.Selection.slope_region_closure

#check HeunSpectralTrees.Selection.roots_eventually_in_disk
#print HeunSpectralTrees.Selection.roots_eventually_in_disk
#print axioms HeunSpectralTrees.Selection.roots_eventually_in_disk

#check HeunSpectralTrees.Selection.zeroMeasure_compl_eq_zero
#print HeunSpectralTrees.Selection.zeroMeasure_compl_eq_zero
#print axioms HeunSpectralTrees.Selection.zeroMeasure_compl_eq_zero

#check HeunSpectralTrees.Selection.support_of_eventually_closed
#print HeunSpectralTrees.Selection.support_of_eventually_closed
#print axioms HeunSpectralTrees.Selection.support_of_eventually_closed

#check HeunSpectralTrees.Selection.support_zeroMeasure_limit
#print HeunSpectralTrees.Selection.support_zeroMeasure_limit
#print axioms HeunSpectralTrees.Selection.support_zeroMeasure_limit

#check HeunSpectralTrees.Selection.integrable_log_off_support
#print HeunSpectralTrees.Selection.integrable_log_off_support
#print axioms HeunSpectralTrees.Selection.integrable_log_off_support

#check HeunSpectralTrees.Selection.analyticAt_logKernel
#print HeunSpectralTrees.Selection.analyticAt_logKernel
#print axioms HeunSpectralTrees.Selection.analyticAt_logKernel

#check HeunSpectralTrees.Selection.essentialSlope
#print HeunSpectralTrees.Selection.essentialSlope
#print axioms HeunSpectralTrees.Selection.essentialSlope

#check HeunSpectralTrees.Selection.constant_on_slope_cone
#print HeunSpectralTrees.Selection.constant_on_slope_cone
#print axioms HeunSpectralTrees.Selection.constant_on_slope_cone

#check HeunSpectralTrees.Finite.Low.block_04
#print HeunSpectralTrees.Finite.Low.block_04
#print axioms HeunSpectralTrees.Finite.Low.block_04

#check HeunSpectralTrees.Finite.High.Interval.one_covers
#print HeunSpectralTrees.Finite.High.Interval.one_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.one_covers

#check HeunSpectralTrees.Finite.High.Interval.two_covers
#print HeunSpectralTrees.Finite.High.Interval.two_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.two_covers

#check HeunSpectralTrees.Finite.High.Interval.four_covers
#print HeunSpectralTrees.Finite.High.Interval.four_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.four_covers

#check HeunSpectralTrees.Finite.High.Interval.mil
#print HeunSpectralTrees.Finite.High.Interval.mil
#print axioms HeunSpectralTrees.Finite.High.Interval.mil

#check HeunSpectralTrees.Finite.High.Interval.B_covers
#print HeunSpectralTrees.Finite.High.Interval.B_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.B_covers

#check HeunSpectralTrees.Finite.High.Interval.J_covers
#print HeunSpectralTrees.Finite.High.Interval.J_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.J_covers

#check HeunSpectralTrees.Finite.High.Interval.C_covers
#print HeunSpectralTrees.Finite.High.Interval.C_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.C_covers

#check HeunSpectralTrees.Finite.High.Interval.half_covers
#print HeunSpectralTrees.Finite.High.Interval.half_covers
#print axioms HeunSpectralTrees.Finite.High.Interval.half_covers

#check HeunSpectralTrees.Finite.High.Datum.InBox
#print HeunSpectralTrees.Finite.High.Datum.InBox
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox

#check HeunSpectralTrees.Finite.High.Datum.in_initial
#print HeunSpectralTrees.Finite.High.Datum.in_initial
#print axioms HeunSpectralTrees.Finite.High.Datum.in_initial

#check HeunSpectralTrees.Finite.High.Datum.InBox.hy
#print HeunSpectralTrees.Finite.High.Datum.InBox.hy
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hy

#check HeunSpectralTrees.Finite.High.Datum.InBox.hr'
#print HeunSpectralTrees.Finite.High.Datum.InBox.hr'
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hr'

#check HeunSpectralTrees.Finite.High.Datum.InBox.hr
#print HeunSpectralTrees.Finite.High.Datum.InBox.hr
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hr

#check HeunSpectralTrees.Finite.High.Datum.InBox.hρ'
#print HeunSpectralTrees.Finite.High.Datum.InBox.hρ'
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hρ'

#check HeunSpectralTrees.Finite.High.Datum.InBox.hρ
#print HeunSpectralTrees.Finite.High.Datum.InBox.hρ
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hρ

#check HeunSpectralTrees.Finite.High.Datum.InBox.ht
#print HeunSpectralTrees.Finite.High.Datum.InBox.ht
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.ht

#check HeunSpectralTrees.Finite.High.Datum.InBox.hu
#print HeunSpectralTrees.Finite.High.Datum.InBox.hu
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hu

#check HeunSpectralTrees.Finite.High.Datum.InBox.hb
#print HeunSpectralTrees.Finite.High.Datum.InBox.hb
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hb

#check HeunSpectralTrees.Finite.High.Datum.InBox.hW
#print HeunSpectralTrees.Finite.High.Datum.InBox.hW
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hW

#check HeunSpectralTrees.Finite.High.Datum.InBox.hg
#print HeunSpectralTrees.Finite.High.Datum.InBox.hg
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hg

#check HeunSpectralTrees.Finite.High.Datum.InBox.hH
#print HeunSpectralTrees.Finite.High.Datum.InBox.hH
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.hH

#check HeunSpectralTrees.Finite.High.Datum.InBox.guard
#print HeunSpectralTrees.Finite.High.Datum.InBox.guard
#print axioms HeunSpectralTrees.Finite.High.Datum.InBox.guard

#check HeunSpectralTrees.Finite.High.weighted
#print HeunSpectralTrees.Finite.High.weighted
#print axioms HeunSpectralTrees.Finite.High.weighted

#check HeunSpectralTrees.Finite.High.projection
#print HeunSpectralTrees.Finite.High.projection
#print axioms HeunSpectralTrees.Finite.High.projection

#check HeunSpectralTrees.Finite.High.Pair
#print HeunSpectralTrees.Finite.High.Pair
#print axioms HeunSpectralTrees.Finite.High.Pair

#check HeunSpectralTrees.Finite.High.Pair.plus
#print HeunSpectralTrees.Finite.High.Pair.plus
#print axioms HeunSpectralTrees.Finite.High.Pair.plus

#check HeunSpectralTrees.Finite.High.Pair.minus
#print HeunSpectralTrees.Finite.High.Pair.minus
#print axioms HeunSpectralTrees.Finite.High.Pair.minus

#check HeunSpectralTrees.Finite.High.Pair.goal
#print HeunSpectralTrees.Finite.High.Pair.goal
#print axioms HeunSpectralTrees.Finite.High.Pair.goal

#check HeunSpectralTrees.Finite.High.Pair.Close
#print HeunSpectralTrees.Finite.High.Pair.Close
#print axioms HeunSpectralTrees.Finite.High.Pair.Close

#check HeunSpectralTrees.Finite.High.Pair.goal_le
#print HeunSpectralTrees.Finite.High.Pair.goal_le
#print axioms HeunSpectralTrees.Finite.High.Pair.goal_le

#check HeunSpectralTrees.Finite.High.Pair.modulus_plus
#print HeunSpectralTrees.Finite.High.Pair.modulus_plus
#print axioms HeunSpectralTrees.Finite.High.Pair.modulus_plus

#check HeunSpectralTrees.Finite.High.Pair.modulus_minus
#print HeunSpectralTrees.Finite.High.Pair.modulus_minus
#print axioms HeunSpectralTrees.Finite.High.Pair.modulus_minus

#check HeunSpectralTrees.Finite.High.Pair.Close.one_axis
#print HeunSpectralTrees.Finite.High.Pair.Close.one_axis
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.one_axis

#check HeunSpectralTrees.Finite.High.Pair.Close.real_parts
#print HeunSpectralTrees.Finite.High.Pair.Close.real_parts
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.real_parts

#check HeunSpectralTrees.Finite.High.Pair.Close.projected
#print HeunSpectralTrees.Finite.High.Pair.Close.projected
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.projected

#check HeunSpectralTrees.Finite.High.Pair.Close.separation
#print HeunSpectralTrees.Finite.High.Pair.Close.separation
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.separation

#check HeunSpectralTrees.Finite.High.Pair.Close.clockwise
#print HeunSpectralTrees.Finite.High.Pair.Close.clockwise
#print axioms HeunSpectralTrees.Finite.High.Pair.Close.clockwise

#check HeunSpectralTrees.Finite.High.lambda₀
#print HeunSpectralTrees.Finite.High.lambda₀
#print axioms HeunSpectralTrees.Finite.High.lambda₀

#check HeunSpectralTrees.Finite.High.a₀
#print HeunSpectralTrees.Finite.High.a₀
#print axioms HeunSpectralTrees.Finite.High.a₀

#check HeunSpectralTrees.Finite.High.expPartial
#print HeunSpectralTrees.Finite.High.expPartial
#print axioms HeunSpectralTrees.Finite.High.expPartial

#check HeunSpectralTrees.Finite.High.lambda_bounds
#print HeunSpectralTrees.Finite.High.lambda_bounds
#print axioms HeunSpectralTrees.Finite.High.lambda_bounds

#check HeunSpectralTrees.Finite.High.aLo_lt
#print HeunSpectralTrees.Finite.High.aLo_lt
#print axioms HeunSpectralTrees.Finite.High.aLo_lt

#check HeunSpectralTrees.Finite.High.log_tangent
#print HeunSpectralTrees.Finite.High.log_tangent
#print axioms HeunSpectralTrees.Finite.High.log_tangent

#check HeunSpectralTrees.Finite.High.log_tangent_scaled
#print HeunSpectralTrees.Finite.High.log_tangent_scaled
#print axioms HeunSpectralTrees.Finite.High.log_tangent_scaled

#check HeunSpectralTrees.Finite.Low.bypass
#print HeunSpectralTrees.Finite.Low.bypass
#print axioms HeunSpectralTrees.Finite.Low.bypass

#check HeunSpectralTrees.Finite.Low.bypass_reflection
#print HeunSpectralTrees.Finite.Low.bypass_reflection
#print axioms HeunSpectralTrees.Finite.Low.bypass_reflection

#check HeunSpectralTrees.Finite.Low.bypass_reversed
#print HeunSpectralTrees.Finite.Low.bypass_reversed
#print axioms HeunSpectralTrees.Finite.Low.bypass_reversed

#check HeunSpectralTrees.Finite.Low.rephase
#print HeunSpectralTrees.Finite.Low.rephase
#print axioms HeunSpectralTrees.Finite.Low.rephase

#check HeunSpectralTrees.Finite.Low.rephase_next
#print HeunSpectralTrees.Finite.Low.rephase_next
#print axioms HeunSpectralTrees.Finite.Low.rephase_next

#check HeunSpectralTrees.Finite.Low.rephase_turn
#print HeunSpectralTrees.Finite.Low.rephase_turn
#print axioms HeunSpectralTrees.Finite.Low.rephase_turn

#check HeunSpectralTrees.Finite.Low.bypass_forward_pair
#print HeunSpectralTrees.Finite.Low.bypass_forward_pair
#print axioms HeunSpectralTrees.Finite.Low.bypass_forward_pair

#check HeunSpectralTrees.Finite.Low.bypass_inverse_pair
#print HeunSpectralTrees.Finite.Low.bypass_inverse_pair
#print axioms HeunSpectralTrees.Finite.Low.bypass_inverse_pair

#check HeunSpectralTrees.Finite.Low.upperForm
#print HeunSpectralTrees.Finite.Low.upperForm
#print axioms HeunSpectralTrees.Finite.Low.upperForm

#check HeunSpectralTrees.Finite.Low.outerFactor
#print HeunSpectralTrees.Finite.Low.outerFactor
#print axioms HeunSpectralTrees.Finite.Low.outerFactor

#check HeunSpectralTrees.Finite.Low.outer_nonneg
#print HeunSpectralTrees.Finite.Low.outer_nonneg
#print axioms HeunSpectralTrees.Finite.Low.outer_nonneg

#check HeunSpectralTrees.Finite.Low.upper_norm
#print HeunSpectralTrees.Finite.Low.upper_norm
#print axioms HeunSpectralTrees.Finite.Low.upper_norm

#check HeunSpectralTrees.Finite.Low.axis_norm
#print HeunSpectralTrees.Finite.Low.axis_norm
#print axioms HeunSpectralTrees.Finite.Low.axis_norm

#check HeunSpectralTrees.Finite.Low.upper_tail
#print HeunSpectralTrees.Finite.Low.upper_tail
#print axioms HeunSpectralTrees.Finite.Low.upper_tail

#check HeunSpectralTrees.Finite.Low.upper_decay
#print HeunSpectralTrees.Finite.Low.upper_decay
#print axioms HeunSpectralTrees.Finite.Low.upper_decay

#check HeunSpectralTrees.Finite.Low.edge_positive
#print HeunSpectralTrees.Finite.Low.edge_positive
#print axioms HeunSpectralTrees.Finite.Low.edge_positive

#check HeunSpectralTrees.Finite.Low.edge_log
#print HeunSpectralTrees.Finite.Low.edge_log
#print axioms HeunSpectralTrees.Finite.Low.edge_log

#check HeunSpectralTrees.Finite.Low.edge_upper
#print HeunSpectralTrees.Finite.Low.edge_upper
#print axioms HeunSpectralTrees.Finite.Low.edge_upper

#check HeunSpectralTrees.Finite.Low.edge_lower
#print HeunSpectralTrees.Finite.Low.edge_lower
#print axioms HeunSpectralTrees.Finite.Low.edge_lower

#check HeunSpectralTrees.Finite.Low.increment
#print HeunSpectralTrees.Finite.Low.increment
#print axioms HeunSpectralTrees.Finite.Low.increment

#check HeunSpectralTrees.Finite.Low.increment_conj
#print HeunSpectralTrees.Finite.Low.increment_conj
#print axioms HeunSpectralTrees.Finite.Low.increment_conj

#check HeunSpectralTrees.Finite.Low.increment_pairing
#print HeunSpectralTrees.Finite.Low.increment_pairing
#print axioms HeunSpectralTrees.Finite.Low.increment_pairing

#check HeunSpectralTrees.Finite.Low.increment_im
#print HeunSpectralTrees.Finite.Low.increment_im
#print axioms HeunSpectralTrees.Finite.Low.increment_im

#check HeunSpectralTrees.Finite.Low.increment_ne
#print HeunSpectralTrees.Finite.Low.increment_ne
#print axioms HeunSpectralTrees.Finite.Low.increment_ne

#check HeunSpectralTrees.Finite.Low.shoreEnd
#print HeunSpectralTrees.Finite.Low.shoreEnd
#print axioms HeunSpectralTrees.Finite.Low.shoreEnd

#check HeunSpectralTrees.Finite.Low.shoreSum
#print HeunSpectralTrees.Finite.Low.shoreSum
#print axioms HeunSpectralTrees.Finite.Low.shoreSum

#check HeunSpectralTrees.Finite.Low.shore_end
#print HeunSpectralTrees.Finite.Low.shore_end
#print axioms HeunSpectralTrees.Finite.Low.shore_end

#check HeunSpectralTrees.Finite.Low.shore_step
#print HeunSpectralTrees.Finite.Low.shore_step
#print axioms HeunSpectralTrees.Finite.Low.shore_step

#check HeunSpectralTrees.Finite.Low.shore_sum
#print HeunSpectralTrees.Finite.Low.shore_sum
#print axioms HeunSpectralTrees.Finite.Low.shore_sum

#check HeunSpectralTrees.Finite.Low.shore_area
#print HeunSpectralTrees.Finite.Low.shore_area
#print axioms HeunSpectralTrees.Finite.Low.shore_area

#check HeunSpectralTrees.Phase.kernel
#print HeunSpectralTrees.Phase.kernel
#print axioms HeunSpectralTrees.Phase.kernel

#check HeunSpectralTrees.Phase.B₀
#print HeunSpectralTrees.Phase.B₀
#print axioms HeunSpectralTrees.Phase.B₀

#check HeunSpectralTrees.Phase.B₁
#print HeunSpectralTrees.Phase.B₁
#print axioms HeunSpectralTrees.Phase.B₁

#check HeunSpectralTrees.Phase.response
#print HeunSpectralTrees.Phase.response
#print axioms HeunSpectralTrees.Phase.response

#check HeunSpectralTrees.Phase.contrast
#print HeunSpectralTrees.Phase.contrast
#print axioms HeunSpectralTrees.Phase.contrast

#check HeunSpectralTrees.Phase.TestedNorm
#print HeunSpectralTrees.Phase.TestedNorm
#print axioms HeunSpectralTrees.Phase.TestedNorm

#check HeunSpectralTrees.Phase.kernel_cont
#print HeunSpectralTrees.Phase.kernel_cont
#print axioms HeunSpectralTrees.Phase.kernel_cont

#check HeunSpectralTrees.Phase.kernel_norm
#print HeunSpectralTrees.Phase.kernel_norm
#print axioms HeunSpectralTrees.Phase.kernel_norm

#check HeunSpectralTrees.Phase.kernel_neg
#print HeunSpectralTrees.Phase.kernel_neg
#print axioms HeunSpectralTrees.Phase.kernel_neg

#check HeunSpectralTrees.Phase.response_eq
#print HeunSpectralTrees.Phase.response_eq
#print axioms HeunSpectralTrees.Phase.response_eq

#check HeunSpectralTrees.Phase.response_neg
#print HeunSpectralTrees.Phase.response_neg
#print axioms HeunSpectralTrees.Phase.response_neg

#check HeunSpectralTrees.Phase.contrast_mirror
#print HeunSpectralTrees.Phase.contrast_mirror
#print axioms HeunSpectralTrees.Phase.contrast_mirror

#check HeunSpectralTrees.Phase.project
#print HeunSpectralTrees.Phase.project
#print axioms HeunSpectralTrees.Phase.project

#check HeunSpectralTrees.Phase.TestedNorm.le
#print HeunSpectralTrees.Phase.TestedNorm.le
#print axioms HeunSpectralTrees.Phase.TestedNorm.le

#check HeunSpectralTrees.Phase.response_weight
#print HeunSpectralTrees.Phase.response_weight
#print axioms HeunSpectralTrees.Phase.response_weight

#check HeunSpectralTrees.Velocity.speed_first
#print HeunSpectralTrees.Velocity.speed_first
#print axioms HeunSpectralTrees.Velocity.speed_first

#check HeunSpectralTrees.Velocity.speed_last
#print HeunSpectralTrees.Velocity.speed_last
#print axioms HeunSpectralTrees.Velocity.speed_last

#check HeunSpectralTrees.Velocity.diff_bound
#print HeunSpectralTrees.Velocity.diff_bound
#print axioms HeunSpectralTrees.Velocity.diff_bound

#check HeunSpectralTrees.Velocity.jacobianInt
#print HeunSpectralTrees.Velocity.jacobianInt
#print axioms HeunSpectralTrees.Velocity.jacobianInt

#check HeunSpectralTrees.Velocity.jacobian
#print HeunSpectralTrees.Velocity.jacobian
#print axioms HeunSpectralTrees.Velocity.jacobian

#check HeunSpectralTrees.LowRadial.outside_disk
#print HeunSpectralTrees.LowRadial.outside_disk
#print axioms HeunSpectralTrees.LowRadial.outside_disk

#check HeunSpectralTrees.LowRadial.axisUnion
#print HeunSpectralTrees.LowRadial.axisUnion
#print axioms HeunSpectralTrees.LowRadial.axisUnion

#check HeunSpectralTrees.LowRadial.mem_axisUnion
#print HeunSpectralTrees.LowRadial.mem_axisUnion
#print axioms HeunSpectralTrees.LowRadial.mem_axisUnion

#check HeunSpectralTrees.LowRadial.compact_axisUnion
#print HeunSpectralTrees.LowRadial.compact_axisUnion
#print axioms HeunSpectralTrees.LowRadial.compact_axisUnion

#check HeunSpectralTrees.LowRadial.support_ineq
#print HeunSpectralTrees.LowRadial.support_ineq
#print axioms HeunSpectralTrees.LowRadial.support_ineq

#check HeunSpectralTrees.LowRadial.circle_contact
#print HeunSpectralTrees.LowRadial.circle_contact
#print axioms HeunSpectralTrees.LowRadial.circle_contact

#check HeunSpectralTrees.LowRadial.RayIdentity
#print HeunSpectralTrees.LowRadial.RayIdentity
#print axioms HeunSpectralTrees.LowRadial.RayIdentity

#check HeunSpectralTrees.LowRadial.joined
#print HeunSpectralTrees.LowRadial.joined
#print axioms HeunSpectralTrees.LowRadial.joined

#check HeunSpectralTrees.LowRadial.middle
#print HeunSpectralTrees.LowRadial.middle
#print axioms HeunSpectralTrees.LowRadial.middle

#check HeunSpectralTrees.LowRadial.join_pos
#print HeunSpectralTrees.LowRadial.join_pos
#print axioms HeunSpectralTrees.LowRadial.join_pos

#check HeunSpectralTrees.LowRadial.join_zero
#print HeunSpectralTrees.LowRadial.join_zero
#print axioms HeunSpectralTrees.LowRadial.join_zero

#check HeunSpectralTrees.LowRadial.join_last
#print HeunSpectralTrees.LowRadial.join_last
#print axioms HeunSpectralTrees.LowRadial.join_last

#check HeunSpectralTrees.LowRadial.truncated_sum
#print HeunSpectralTrees.LowRadial.truncated_sum
#print axioms HeunSpectralTrees.LowRadial.truncated_sum

#check HeunSpectralTrees.LowRadial.total_zero
#print HeunSpectralTrees.LowRadial.total_zero
#print axioms HeunSpectralTrees.LowRadial.total_zero

#check HeunSpectralTrees.LowRadial.contour_of_rays
#print HeunSpectralTrees.LowRadial.contour_of_rays
#print axioms HeunSpectralTrees.LowRadial.contour_of_rays

#check HeunSpectralTrees.LowRadial.continuous_from_powers
#print HeunSpectralTrees.LowRadial.continuous_from_powers
#print axioms HeunSpectralTrees.LowRadial.continuous_from_powers

#check HeunSpectralTrees.LowRadial.joint_of_equation
#print HeunSpectralTrees.LowRadial.joint_of_equation
#print axioms HeunSpectralTrees.LowRadial.joint_of_equation

#check HeunSpectralTrees.LowRadial.unitMode
#print HeunSpectralTrees.LowRadial.unitMode
#print axioms HeunSpectralTrees.LowRadial.unitMode

#check HeunSpectralTrees.LowRadial.modeDensity
#print HeunSpectralTrees.LowRadial.modeDensity
#print axioms HeunSpectralTrees.LowRadial.modeDensity

#check HeunSpectralTrees.LowRadial.move_mode
#print HeunSpectralTrees.LowRadial.move_mode
#print axioms HeunSpectralTrees.LowRadial.move_mode

#check HeunSpectralTrees.LowRadial.deriv_power_step
#print HeunSpectralTrees.LowRadial.deriv_power_step
#print axioms HeunSpectralTrees.LowRadial.deriv_power_step

#check HeunSpectralTrees.LowRadial.deriv_mode
#print HeunSpectralTrees.LowRadial.deriv_mode
#print axioms HeunSpectralTrees.LowRadial.deriv_mode

#check HeunSpectralTrees.LowRadial.mode_action
#print HeunSpectralTrees.LowRadial.mode_action
#print axioms HeunSpectralTrees.LowRadial.mode_action

#check HeunSpectralTrees.LowRadial.moment_mode
#print HeunSpectralTrees.LowRadial.moment_mode
#print axioms HeunSpectralTrees.LowRadial.moment_mode

#check HeunSpectralTrees.LowRadial.transport_zero
#print HeunSpectralTrees.LowRadial.transport_zero
#print axioms HeunSpectralTrees.LowRadial.transport_zero

#check HeunSpectralTrees.LowRadial.locally_vanishes
#print HeunSpectralTrees.LowRadial.locally_vanishes
#print axioms HeunSpectralTrees.LowRadial.locally_vanishes

#check HeunSpectralTrees.LowRadial.relation_at_zero
#print HeunSpectralTrees.LowRadial.relation_at_zero
#print axioms HeunSpectralTrees.LowRadial.relation_at_zero

#check HeunSpectralTrees.Spatial.appD
#print HeunSpectralTrees.Spatial.appD
#print axioms HeunSpectralTrees.Spatial.appD

#check HeunSpectralTrees.Spatial.appDD
#print HeunSpectralTrees.Spatial.appDD
#print axioms HeunSpectralTrees.Spatial.appDD

#check HeunSpectralTrees.Spatial.arg_shift
#print HeunSpectralTrees.Spatial.arg_shift
#print axioms HeunSpectralTrees.Spatial.arg_shift

#check HeunSpectralTrees.Spatial.scaled_cos
#print HeunSpectralTrees.Spatial.scaled_cos
#print axioms HeunSpectralTrees.Spatial.scaled_cos

#check HeunSpectralTrees.Spatial.scaled_sin
#print HeunSpectralTrees.Spatial.scaled_sin
#print axioms HeunSpectralTrees.Spatial.scaled_sin

#check HeunSpectralTrees.Spatial.turn_errors
#print HeunSpectralTrees.Spatial.turn_errors
#print axioms HeunSpectralTrees.Spatial.turn_errors

#check HeunSpectralTrees.Spatial.cert5
#print HeunSpectralTrees.Spatial.cert5
#print axioms HeunSpectralTrees.Spatial.cert5

#check HeunSpectralTrees.Spatial.cert5_checked
#print HeunSpectralTrees.Spatial.cert5_checked
#print axioms HeunSpectralTrees.Spatial.cert5_checked

#check HeunSpectralTrees.Spatial.cert6
#print HeunSpectralTrees.Spatial.cert6
#print axioms HeunSpectralTrees.Spatial.cert6

#check HeunSpectralTrees.Spatial.cert6_checked
#print HeunSpectralTrees.Spatial.cert6_checked
#print axioms HeunSpectralTrees.Spatial.cert6_checked

#check HeunSpectralTrees.Spatial.cert7
#print HeunSpectralTrees.Spatial.cert7
#print axioms HeunSpectralTrees.Spatial.cert7

#check HeunSpectralTrees.Spatial.cert7_checked
#print HeunSpectralTrees.Spatial.cert7_checked
#print axioms HeunSpectralTrees.Spatial.cert7_checked

#check HeunSpectralTrees.Spatial.cert8
#print HeunSpectralTrees.Spatial.cert8
#print axioms HeunSpectralTrees.Spatial.cert8

#check HeunSpectralTrees.Spatial.cert8_checked
#print HeunSpectralTrees.Spatial.cert8_checked
#print axioms HeunSpectralTrees.Spatial.cert8_checked

#check HeunSpectralTrees.Spatial.cert9
#print HeunSpectralTrees.Spatial.cert9
#print axioms HeunSpectralTrees.Spatial.cert9

#check HeunSpectralTrees.Spatial.cert9_checked
#print HeunSpectralTrees.Spatial.cert9_checked
#print axioms HeunSpectralTrees.Spatial.cert9_checked

#check HeunSpectralTrees.Spatial.cert10
#print HeunSpectralTrees.Spatial.cert10
#print axioms HeunSpectralTrees.Spatial.cert10

#check HeunSpectralTrees.Spatial.cert10_checked
#print HeunSpectralTrees.Spatial.cert10_checked
#print axioms HeunSpectralTrees.Spatial.cert10_checked

#check HeunSpectralTrees.Spatial.cert11
#print HeunSpectralTrees.Spatial.cert11
#print axioms HeunSpectralTrees.Spatial.cert11

#check HeunSpectralTrees.Spatial.cert11_checked
#print HeunSpectralTrees.Spatial.cert11_checked
#print axioms HeunSpectralTrees.Spatial.cert11_checked

#check HeunSpectralTrees.Spatial.cert12
#print HeunSpectralTrees.Spatial.cert12
#print axioms HeunSpectralTrees.Spatial.cert12

#check HeunSpectralTrees.Spatial.cert12_checked
#print HeunSpectralTrees.Spatial.cert12_checked
#print axioms HeunSpectralTrees.Spatial.cert12_checked

#check HeunSpectralTrees.Spatial.cert13
#print HeunSpectralTrees.Spatial.cert13
#print axioms HeunSpectralTrees.Spatial.cert13

#check HeunSpectralTrees.Spatial.cert13_checked
#print HeunSpectralTrees.Spatial.cert13_checked
#print axioms HeunSpectralTrees.Spatial.cert13_checked

#check HeunSpectralTrees.Spatial.cert14
#print HeunSpectralTrees.Spatial.cert14
#print axioms HeunSpectralTrees.Spatial.cert14

#check HeunSpectralTrees.Spatial.cert14_checked
#print HeunSpectralTrees.Spatial.cert14_checked
#print axioms HeunSpectralTrees.Spatial.cert14_checked

#check HeunSpectralTrees.Spatial.cert15
#print HeunSpectralTrees.Spatial.cert15
#print axioms HeunSpectralTrees.Spatial.cert15

#check HeunSpectralTrees.Spatial.cert15_checked
#print HeunSpectralTrees.Spatial.cert15_checked
#print axioms HeunSpectralTrees.Spatial.cert15_checked

#check HeunSpectralTrees.Spatial.cert16
#print HeunSpectralTrees.Spatial.cert16
#print axioms HeunSpectralTrees.Spatial.cert16

#check HeunSpectralTrees.Spatial.cert16_checked
#print HeunSpectralTrees.Spatial.cert16_checked
#print axioms HeunSpectralTrees.Spatial.cert16_checked

#check HeunSpectralTrees.Spatial.cert17
#print HeunSpectralTrees.Spatial.cert17
#print axioms HeunSpectralTrees.Spatial.cert17

#check HeunSpectralTrees.Spatial.cert17_checked
#print HeunSpectralTrees.Spatial.cert17_checked
#print axioms HeunSpectralTrees.Spatial.cert17_checked

#check HeunSpectralTrees.Spatial.cert18
#print HeunSpectralTrees.Spatial.cert18
#print axioms HeunSpectralTrees.Spatial.cert18

#check HeunSpectralTrees.Spatial.cert18_checked
#print HeunSpectralTrees.Spatial.cert18_checked
#print axioms HeunSpectralTrees.Spatial.cert18_checked

#check HeunSpectralTrees.Spatial.cert19
#print HeunSpectralTrees.Spatial.cert19
#print axioms HeunSpectralTrees.Spatial.cert19

#check HeunSpectralTrees.Spatial.cert19_checked
#print HeunSpectralTrees.Spatial.cert19_checked
#print axioms HeunSpectralTrees.Spatial.cert19_checked

#check HeunSpectralTrees.Spatial.cert20
#print HeunSpectralTrees.Spatial.cert20
#print axioms HeunSpectralTrees.Spatial.cert20

#check HeunSpectralTrees.Spatial.cert20_checked
#print HeunSpectralTrees.Spatial.cert20_checked
#print axioms HeunSpectralTrees.Spatial.cert20_checked

#check HeunSpectralTrees.Spatial.cert21
#print HeunSpectralTrees.Spatial.cert21
#print axioms HeunSpectralTrees.Spatial.cert21

#check HeunSpectralTrees.Spatial.cert21_checked
#print HeunSpectralTrees.Spatial.cert21_checked
#print axioms HeunSpectralTrees.Spatial.cert21_checked

#check HeunSpectralTrees.Spatial.cert22
#print HeunSpectralTrees.Spatial.cert22
#print axioms HeunSpectralTrees.Spatial.cert22

#check HeunSpectralTrees.Spatial.cert22_checked
#print HeunSpectralTrees.Spatial.cert22_checked
#print axioms HeunSpectralTrees.Spatial.cert22_checked

#check HeunSpectralTrees.Spatial.cert23
#print HeunSpectralTrees.Spatial.cert23
#print axioms HeunSpectralTrees.Spatial.cert23

#check HeunSpectralTrees.Spatial.cert23_checked
#print HeunSpectralTrees.Spatial.cert23_checked
#print axioms HeunSpectralTrees.Spatial.cert23_checked

#check HeunSpectralTrees.Spatial.cert24
#print HeunSpectralTrees.Spatial.cert24
#print axioms HeunSpectralTrees.Spatial.cert24

#check HeunSpectralTrees.Spatial.cert24_checked
#print HeunSpectralTrees.Spatial.cert24_checked
#print axioms HeunSpectralTrees.Spatial.cert24_checked

#check HeunSpectralTrees.Spatial.cert25
#print HeunSpectralTrees.Spatial.cert25
#print axioms HeunSpectralTrees.Spatial.cert25

#check HeunSpectralTrees.Spatial.cert25_checked
#print HeunSpectralTrees.Spatial.cert25_checked
#print axioms HeunSpectralTrees.Spatial.cert25_checked

#check HeunSpectralTrees.Spatial.cert26
#print HeunSpectralTrees.Spatial.cert26
#print axioms HeunSpectralTrees.Spatial.cert26

#check HeunSpectralTrees.Spatial.cert26_checked
#print HeunSpectralTrees.Spatial.cert26_checked
#print axioms HeunSpectralTrees.Spatial.cert26_checked

#check HeunSpectralTrees.Spatial.cert27
#print HeunSpectralTrees.Spatial.cert27
#print axioms HeunSpectralTrees.Spatial.cert27

#check HeunSpectralTrees.Spatial.cert27_checked
#print HeunSpectralTrees.Spatial.cert27_checked
#print axioms HeunSpectralTrees.Spatial.cert27_checked

#check HeunSpectralTrees.Spatial.cert28
#print HeunSpectralTrees.Spatial.cert28
#print axioms HeunSpectralTrees.Spatial.cert28

#check HeunSpectralTrees.Spatial.cert28_checked
#print HeunSpectralTrees.Spatial.cert28_checked
#print axioms HeunSpectralTrees.Spatial.cert28_checked

#check HeunSpectralTrees.Spatial.cert29
#print HeunSpectralTrees.Spatial.cert29
#print axioms HeunSpectralTrees.Spatial.cert29

#check HeunSpectralTrees.Spatial.cert29_checked
#print HeunSpectralTrees.Spatial.cert29_checked
#print axioms HeunSpectralTrees.Spatial.cert29_checked

#check HeunSpectralTrees.Spatial.cert30
#print HeunSpectralTrees.Spatial.cert30
#print axioms HeunSpectralTrees.Spatial.cert30

#check HeunSpectralTrees.Spatial.cert30_checked
#print HeunSpectralTrees.Spatial.cert30_checked
#print axioms HeunSpectralTrees.Spatial.cert30_checked

#check HeunSpectralTrees.Spatial.cert31
#print HeunSpectralTrees.Spatial.cert31
#print axioms HeunSpectralTrees.Spatial.cert31

#check HeunSpectralTrees.Spatial.cert31_checked
#print HeunSpectralTrees.Spatial.cert31_checked
#print axioms HeunSpectralTrees.Spatial.cert31_checked

#check HeunSpectralTrees.LowContact.Sector
#print HeunSpectralTrees.LowContact.Sector
#print axioms HeunSpectralTrees.LowContact.Sector

#check HeunSpectralTrees.LowContact.Phase.delta_upper
#print HeunSpectralTrees.LowContact.Phase.delta_upper
#print axioms HeunSpectralTrees.LowContact.Phase.delta_upper

#check HeunSpectralTrees.LowContact.Phase.delta_back
#print HeunSpectralTrees.LowContact.Phase.delta_back
#print axioms HeunSpectralTrees.LowContact.Phase.delta_back

#check HeunSpectralTrees.LowContact.Phase.delta_Z
#print HeunSpectralTrees.LowContact.Phase.delta_Z
#print axioms HeunSpectralTrees.LowContact.Phase.delta_Z

#check HeunSpectralTrees.LowContact.Sector.d_le
#print HeunSpectralTrees.LowContact.Sector.d_le
#print axioms HeunSpectralTrees.LowContact.Sector.d_le

#check HeunSpectralTrees.LowContact.Sector.x_le
#print HeunSpectralTrees.LowContact.Sector.x_le
#print axioms HeunSpectralTrees.LowContact.Sector.x_le

#check HeunSpectralTrees.LowContact.Sector.y_le
#print HeunSpectralTrees.LowContact.Sector.y_le
#print axioms HeunSpectralTrees.LowContact.Sector.y_le

#check HeunSpectralTrees.LowContact.Sector.pos_u
#print HeunSpectralTrees.LowContact.Sector.pos_u
#print axioms HeunSpectralTrees.LowContact.Sector.pos_u

#check HeunSpectralTrees.LowContact.Sector.angle_le
#print HeunSpectralTrees.LowContact.Sector.angle_le
#print axioms HeunSpectralTrees.LowContact.Sector.angle_le

#check HeunSpectralTrees.LowContact.Sector.chord
#print HeunSpectralTrees.LowContact.Sector.chord
#print axioms HeunSpectralTrees.LowContact.Sector.chord

#check HeunSpectralTrees.LowContact.Sector.radialA
#print HeunSpectralTrees.LowContact.Sector.radialA
#print axioms HeunSpectralTrees.LowContact.Sector.radialA

#check HeunSpectralTrees.LowContact.Sector.radialZ
#print HeunSpectralTrees.LowContact.Sector.radialZ
#print axioms HeunSpectralTrees.LowContact.Sector.radialZ

#check HeunSpectralTrees.LowContact.Sector.radial_nonneg
#print HeunSpectralTrees.LowContact.Sector.radial_nonneg
#print axioms HeunSpectralTrees.LowContact.Sector.radial_nonneg

#check HeunSpectralTrees.LowContact.Sector.radial_diff
#print HeunSpectralTrees.LowContact.Sector.radial_diff
#print axioms HeunSpectralTrees.LowContact.Sector.radial_diff

#check HeunSpectralTrees.LowContact.liftPow
#print HeunSpectralTrees.LowContact.liftPow
#print axioms HeunSpectralTrees.LowContact.liftPow

#check HeunSpectralTrees.LowContact.liftPow_phase
#print HeunSpectralTrees.LowContact.liftPow_phase
#print axioms HeunSpectralTrees.LowContact.liftPow_phase

#check HeunSpectralTrees.LowContact.liftPow_cpow
#print HeunSpectralTrees.LowContact.liftPow_cpow
#print axioms HeunSpectralTrees.LowContact.liftPow_cpow

#check HeunSpectralTrees.LowContact.factor_phase
#print HeunSpectralTrees.LowContact.factor_phase
#print axioms HeunSpectralTrees.LowContact.factor_phase

#check HeunSpectralTrees.LowContact.factor_prod
#print HeunSpectralTrees.LowContact.factor_prod
#print axioms HeunSpectralTrees.LowContact.factor_prod

#check HeunSpectralTrees.LowContact.radialForm
#print HeunSpectralTrees.LowContact.radialForm
#print axioms HeunSpectralTrees.LowContact.radialForm

#check HeunSpectralTrees.LowContact.radial_phase
#print HeunSpectralTrees.LowContact.radial_phase
#print axioms HeunSpectralTrees.LowContact.radial_phase

#check HeunSpectralTrees.LowContact.shifted_factor
#print HeunSpectralTrees.LowContact.shifted_factor
#print axioms HeunSpectralTrees.LowContact.shifted_factor

#check HeunSpectralTrees.LowContact.phase_unique
#print HeunSpectralTrees.LowContact.phase_unique
#print axioms HeunSpectralTrees.LowContact.phase_unique

#check HeunSpectralTrees.LowContact.Jump.difference
#print HeunSpectralTrees.LowContact.Jump.difference
#print axioms HeunSpectralTrees.LowContact.Jump.difference

#check HeunSpectralTrees.LowContact.integral_jump
#print HeunSpectralTrees.LowContact.integral_jump
#print axioms HeunSpectralTrees.LowContact.integral_jump

#check HeunSpectralTrees.LowContact.range_interval
#print HeunSpectralTrees.LowContact.range_interval
#print axioms HeunSpectralTrees.LowContact.range_interval

#check HeunSpectralTrees.Geometry.sharp_samples
#print HeunSpectralTrees.Geometry.sharp_samples
#print axioms HeunSpectralTrees.Geometry.sharp_samples

#check HeunSpectralTrees.Geometry.geodesic_between
#print HeunSpectralTrees.Geometry.geodesic_between
#print axioms HeunSpectralTrees.Geometry.geodesic_between

#check HeunSpectralTrees.Geometry.endRadius
#print HeunSpectralTrees.Geometry.endRadius
#print axioms HeunSpectralTrees.Geometry.endRadius

#check HeunSpectralTrees.Geometry.sum_norm_nonneg
#print HeunSpectralTrees.Geometry.sum_norm_nonneg
#print axioms HeunSpectralTrees.Geometry.sum_norm_nonneg

#check HeunSpectralTrees.Geometry.one_le_endRadius
#print HeunSpectralTrees.Geometry.one_le_endRadius
#print axioms HeunSpectralTrees.Geometry.one_le_endRadius

#check HeunSpectralTrees.Geometry.eval_ne_zero_outside
#print HeunSpectralTrees.Geometry.eval_ne_zero_outside
#print axioms HeunSpectralTrees.Geometry.eval_ne_zero_outside

#check HeunSpectralTrees.Geometry.endFactor_bound_all
#print HeunSpectralTrees.Geometry.endFactor_bound_all
#print axioms HeunSpectralTrees.Geometry.endFactor_bound_all

#check HeunSpectralTrees.Geometry.endHeight_bound_all
#print HeunSpectralTrees.Geometry.endHeight_bound_all
#print axioms HeunSpectralTrees.Geometry.endHeight_bound_all

#check HeunSpectralTrees.Periods.pathDensity
#print HeunSpectralTrees.Periods.pathDensity
#print axioms HeunSpectralTrees.Periods.pathDensity

#check HeunSpectralTrees.Periods.pathBracket
#print HeunSpectralTrees.Periods.pathBracket
#print axioms HeunSpectralTrees.Periods.pathBracket

#check HeunSpectralTrees.Periods.ordinary_chart
#print HeunSpectralTrees.Periods.ordinary_chart
#print axioms HeunSpectralTrees.Periods.ordinary_chart

#check HeunSpectralTrees.Periods.bracket_derivative
#print HeunSpectralTrees.Periods.bracket_derivative
#print axioms HeunSpectralTrees.Periods.bracket_derivative
