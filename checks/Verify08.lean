module

import HeunSpectralTrees
import all HeunSpectralTrees.Finite.Fan
import all HeunSpectralTrees.Finite.FlatIntegrals
import all HeunSpectralTrees.Finite.FlatOrders
import all HeunSpectralTrees.Finite.FullOrientation
import all HeunSpectralTrees.Finite.HighAngularLimit
import all HeunSpectralTrees.Finite.HighAssembly
import all HeunSpectralTrees.Finite.HighAtlas
import all HeunSpectralTrees.Finite.HighBandLipschitz
import all HeunSpectralTrees.Finite.HighBounded
import all HeunSpectralTrees.Finite.HighClockScale
import all HeunSpectralTrees.Finite.HighCoordinates
import all HeunSpectralTrees.Finite.HighDeveloping
import all HeunSpectralTrees.Finite.HighFixedEnds
import all HeunSpectralTrees.Finite.HighFlatAverage
import all HeunSpectralTrees.Finite.HighFull
import all HeunSpectralTrees.Finite.HighGluing
import all HeunSpectralTrees.Finite.HighHalfQuotient
import all HeunSpectralTrees.Finite.HighHolomorphic
import all HeunSpectralTrees.Finite.HighLimitAngle
import all HeunSpectralTrees.Finite.HighOrders
import all HeunSpectralTrees.Finite.HighOrdersEleven
import all HeunSpectralTrees.Finite.HighOrdersSix
import all HeunSpectralTrees.Finite.HighOrientation
import all HeunSpectralTrees.Finite.HighOverlap
import all HeunSpectralTrees.Finite.HighPhysicalEnds
import all HeunSpectralTrees.Finite.HighPieces
import all HeunSpectralTrees.Finite.HighRay
import all HeunSpectralTrees.Finite.HighRayEnd
import all HeunSpectralTrees.Finite.HighRayFrame
import all HeunSpectralTrees.Finite.HighRayOrientation
import all HeunSpectralTrees.Finite.HighRayScale
import all HeunSpectralTrees.Finite.HighRelativeEnd
import all HeunSpectralTrees.Finite.HighSeamEnds
import all HeunSpectralTrees.Finite.HighSeamValues
import all HeunSpectralTrees.Finite.HighSectorMap
import all HeunSpectralTrees.Finite.HighStripRate
import all HeunSpectralTrees.Finite.HighStrips
import all HeunSpectralTrees.Finite.HighUniformRate
import all HeunSpectralTrees.Finite.LowBanks
import all HeunSpectralTrees.Finite.LowClearPeriod
import all HeunSpectralTrees.Finite.LowClosure
import all HeunSpectralTrees.Finite.LowContinuous
import all HeunSpectralTrees.Finite.LowEntrance
import all HeunSpectralTrees.Finite.LowEquations
import all HeunSpectralTrees.Finite.LowExchangeValues
import all HeunSpectralTrees.Finite.LowExit
import all HeunSpectralTrees.Finite.LowFan
import all HeunSpectralTrees.Finite.LowFive
import all HeunSpectralTrees.Finite.LowFollow
import all HeunSpectralTrees.Finite.LowInitial
import all HeunSpectralTrees.Finite.LowLiftScale
import all HeunSpectralTrees.Finite.LowMeasureBank
import all HeunSpectralTrees.Finite.LowMeasured
import all HeunSpectralTrees.Finite.LowMotion
import all HeunSpectralTrees.Finite.LowMultiplier
import all HeunSpectralTrees.Finite.LowOrdered
import all HeunSpectralTrees.Finite.LowPhysicalPath
import all HeunSpectralTrees.Finite.LowPlaced
import all HeunSpectralTrees.Finite.LowPrefix
import all HeunSpectralTrees.Finite.LowRecurrence
import all HeunSpectralTrees.Finite.LowReturn
import all HeunSpectralTrees.Finite.LowSectorAngles
import all HeunSpectralTrees.Finite.LowSectorFrame
import all HeunSpectralTrees.Finite.LowStock
import all HeunSpectralTrees.Finite.LowStraight
import all HeunSpectralTrees.Finite.LowTracked
import all HeunSpectralTrees.Finite.LowTransit
import all HeunSpectralTrees.Finite.ModelBasic
import all HeunSpectralTrees.Finite.ModelBoundary
import all HeunSpectralTrees.Finite.ModelCone
import all HeunSpectralTrees.Finite.ModelImage
import all HeunSpectralTrees.Finite.ModelInverse
import all HeunSpectralTrees.Finite.ModelMap
import all HeunSpectralTrees.Finite.ModelRegular
import all HeunSpectralTrees.Finite.ModelSides
import all HeunSpectralTrees.Finite.ModelWedge
import all HeunSpectralTrees.Finite.PairDisjoint
import all HeunSpectralTrees.Finite.PairWidths
import all HeunSpectralTrees.Finite.Physical
import all HeunSpectralTrees.Finite.PhysicalChain
import all HeunSpectralTrees.Finite.PhysicalCycle
import all HeunSpectralTrees.Finite.PhysicalDecay
import all HeunSpectralTrees.Finite.PhysicalDirection
import all HeunSpectralTrees.Finite.PhysicalEdges
import all HeunSpectralTrees.Finite.PhysicalHull
import all HeunSpectralTrees.Finite.PhysicalIntegral
import all HeunSpectralTrees.Finite.PhysicalModels
import all HeunSpectralTrees.Finite.PhysicalMoments
import all HeunSpectralTrees.Finite.PhysicalOrder
import all HeunSpectralTrees.Finite.PhysicalPair
import all HeunSpectralTrees.Finite.PhysicalPaths
import all HeunSpectralTrees.Finite.PhysicalPlane
import all HeunSpectralTrees.Finite.PhysicalRay
import all HeunSpectralTrees.Finite.PhysicalRealization
import all HeunSpectralTrees.Finite.PhysicalSeam
import all HeunSpectralTrees.Finite.PhysicalSides
import all HeunSpectralTrees.Finite.PhysicalTop
import all HeunSpectralTrees.Geometry.AnnularCoordinate
import all HeunSpectralTrees.Geometry.AnnularFull
import all HeunSpectralTrees.Geometry.AnnularGeometry
import all HeunSpectralTrees.Geometry.AnnularJoin
import all HeunSpectralTrees.Geometry.AnnularLeading
import all HeunSpectralTrees.Geometry.AnnularNormalization
import all HeunSpectralTrees.Geometry.AnnularOverlap
import all HeunSpectralTrees.Geometry.AnnularSolution
import all HeunSpectralTrees.Geometry.AnnularTransport
import all HeunSpectralTrees.Geometry.AnnulusMean
import all HeunSpectralTrees.Geometry.Antipodal
import all HeunSpectralTrees.Geometry.Bisector
import all HeunSpectralTrees.Geometry.BranchRate
import all HeunSpectralTrees.Geometry.DefectLimit
import all HeunSpectralTrees.Geometry.Dilation
import all HeunSpectralTrees.Geometry.FarTrial
import all HeunSpectralTrees.Geometry.HeightScale
import all HeunSpectralTrees.Geometry.InnerLift
import all HeunSpectralTrees.Geometry.InnerLiftTime
import all HeunSpectralTrees.Geometry.InnerWindow
import all HeunSpectralTrees.Geometry.IntermediateUniform
import all HeunSpectralTrees.Geometry.LaurentReadout
import all HeunSpectralTrees.Geometry.LiftList
import all HeunSpectralTrees.Geometry.LogDeviation
import all HeunSpectralTrees.Geometry.MatchLog
import all HeunSpectralTrees.Geometry.MatchedAction
import all HeunSpectralTrees.Geometry.MatchedDefect
import all HeunSpectralTrees.Geometry.MatchedRegion
import all HeunSpectralTrees.Geometry.Nearest
import all HeunSpectralTrees.Geometry.OuterCalibration
import all HeunSpectralTrees.Geometry.OuterStem
import all HeunSpectralTrees.Geometry.OuterTerminal
import all HeunSpectralTrees.Geometry.OuterVanishing
import all HeunSpectralTrees.Geometry.PolarEnd
import all HeunSpectralTrees.Geometry.PolarTrial
import all HeunSpectralTrees.Geometry.PositivePatch
import all HeunSpectralTrees.Geometry.PowerDeviation
import all HeunSpectralTrees.Geometry.RadialGraph
import all HeunSpectralTrees.Geometry.RadialInverse
import all HeunSpectralTrees.Geometry.RayLog
import all HeunSpectralTrees.Geometry.ResidueCircle
import all HeunSpectralTrees.Geometry.ResidueShift
import all HeunSpectralTrees.Geometry.RootArm
import all HeunSpectralTrees.Geometry.RootChart
import all HeunSpectralTrees.Geometry.RootRepresentation
import all HeunSpectralTrees.Geometry.RootUnion
import all HeunSpectralTrees.Geometry.ScaledBranch
import all HeunSpectralTrees.Geometry.ScaledDirection
import all HeunSpectralTrees.Geometry.ScaledTrial
import all HeunSpectralTrees.Geometry.SignedCollision
import all HeunSpectralTrees.Geometry.StemPass
import all HeunSpectralTrees.Geometry.TipAngular
import all HeunSpectralTrees.Geometry.TipArcRate
import all HeunSpectralTrees.Geometry.TipChoice
import all HeunSpectralTrees.Geometry.TipCircleScale
import all HeunSpectralTrees.Geometry.TipDensity
import all HeunSpectralTrees.Geometry.TipDensityLimit
import all HeunSpectralTrees.Geometry.TipExist
import all HeunSpectralTrees.Geometry.TipGerm
import all HeunSpectralTrees.Geometry.TipIdentify
import all HeunSpectralTrees.Geometry.TipLabels
import all HeunSpectralTrees.Geometry.TipLift
import all HeunSpectralTrees.Geometry.TipLimit
import all HeunSpectralTrees.Geometry.TipPair
import all HeunSpectralTrees.Geometry.TipSector
import all HeunSpectralTrees.Geometry.TipShift
import all HeunSpectralTrees.Geometry.TipSide
import all HeunSpectralTrees.Geometry.TipSlope
import all HeunSpectralTrees.Geometry.TipTotalVariation
import all HeunSpectralTrees.Geometry.TipTrace
import all HeunSpectralTrees.Geometry.TipTraceEnd
import all HeunSpectralTrees.Geometry.TipVariation
import all HeunSpectralTrees.Geometry.TipWindow
import all HeunSpectralTrees.Geometry.TipWinner
import all HeunSpectralTrees.Geometry.TrialComparison
import all HeunSpectralTrees.Geometry.TrialLimit
import all HeunSpectralTrees.Geometry.WinningLimit
import all HeunSpectralTrees.LowContact.BankFull
import all HeunSpectralTrees.LowContact.BankPrincipal
import all HeunSpectralTrees.LowContact.BankTrack
import all HeunSpectralTrees.LowContact.BypassEta
import all HeunSpectralTrees.LowContact.ContactState
import all HeunSpectralTrees.LowContact.EntryInputs
import all HeunSpectralTrees.LowContact.EntryLift
import all HeunSpectralTrees.LowContact.EntrySector
import all HeunSpectralTrees.LowContact.EntryValues
import all HeunSpectralTrees.LowContact.ExchangeEta
import all HeunSpectralTrees.LowContact.FaceAngles
import all HeunSpectralTrees.LowContact.FaceBand
import all HeunSpectralTrees.LowContact.FaceDifference
import all HeunSpectralTrees.LowContact.FaceMiddle
import all HeunSpectralTrees.LowContact.FaceRotation
import all HeunSpectralTrees.LowContact.FaceStrict
import all HeunSpectralTrees.LowContact.FourthEntry
import all HeunSpectralTrees.LowContact.InitialPoints
import all HeunSpectralTrees.LowContact.InitialRotation
import all HeunSpectralTrees.LowContact.LiftIncrement
import all HeunSpectralTrees.LowContact.MatchContinuation
import all HeunSpectralTrees.LowContact.MatchInitial
import all HeunSpectralTrees.LowContact.Matched
import all HeunSpectralTrees.LowContact.MiddleOpen
import all HeunSpectralTrees.LowContact.OffBank
import all HeunSpectralTrees.LowContact.OffOrder
import all HeunSpectralTrees.LowContact.OffSteps
import all HeunSpectralTrees.LowContact.PrescribedPhase
import all HeunSpectralTrees.LowContact.Seam
import all HeunSpectralTrees.LowContact.StockArrange
import all HeunSpectralTrees.LowContact.StockContact
import all HeunSpectralTrees.LowContact.StockEvaluate
import all HeunSpectralTrees.LowContact.StockFormula
import all HeunSpectralTrees.LowContact.StockIntegral
import all HeunSpectralTrees.LowContact.StockPairYX
import all HeunSpectralTrees.LowContact.StockStep
import all HeunSpectralTrees.LowContact.StockValue
import all HeunSpectralTrees.LowContact.StockWeights
import all HeunSpectralTrees.LowContact.StraightLift
import all HeunSpectralTrees.LowContact.StraightMoments
import all HeunSpectralTrees.LowContact.StraightRadius
import all HeunSpectralTrees.LowContact.ThirdContact
import all HeunSpectralTrees.LowContact.ThirdInterval
import all HeunSpectralTrees.LowContact.ThreeSigns
import all HeunSpectralTrees.LowContact.TripleBand
import all HeunSpectralTrees.LowContact.TripleChanged
import all HeunSpectralTrees.LowContact.TripleInside
import all HeunSpectralTrees.LowContact.TripleInterval
import all HeunSpectralTrees.LowContact.TripleOutside
import all HeunSpectralTrees.LowContact.TripleProjection
import all HeunSpectralTrees.LowContact.TripleSigns
import all HeunSpectralTrees.LowContact.TwoContact
import all HeunSpectralTrees.LowContact.TwoFaces
import all HeunSpectralTrees.LowContact.TwoSteps
import all HeunSpectralTrees.LowContact.WeightRotation
import all HeunSpectralTrees.LowRadial.AccumulatedAngles
import all HeunSpectralTrees.LowRadial.DepartureIndex
import all HeunSpectralTrees.LowRadial.EndSpacing
import all HeunSpectralTrees.LowRadial.FanMotion
import all HeunSpectralTrees.LowRadial.FanParameter
import all HeunSpectralTrees.LowRadial.FanScale
import all HeunSpectralTrees.LowRadial.Interpolate
import all HeunSpectralTrees.LowRadial.JointAxes
import all HeunSpectralTrees.LowRadial.LengthScale
import all HeunSpectralTrees.LowRadial.MovingAxes
import all HeunSpectralTrees.LowRadial.MovingContacts
import all HeunSpectralTrees.LowRadial.MovingSeam
import all HeunSpectralTrees.LowRadial.ParametricAxes
import all HeunSpectralTrees.LowRadial.PhysicalAxis
import all HeunSpectralTrees.LowRadial.PrescribedLengths
import all HeunSpectralTrees.LowRadial.RealizePath
import all HeunSpectralTrees.LowRadial.RegularEnds
import all HeunSpectralTrees.LowRadial.RescaledChart
import all HeunSpectralTrees.LowRadial.Rotation
import all HeunSpectralTrees.LowRadial.ScaleMotion
import all HeunSpectralTrees.LowRadial.SeamPath
import all HeunSpectralTrees.LowRadial.SimplexAxes
import all HeunSpectralTrees.LowRadial.SimplexEnds
import all HeunSpectralTrees.LowRadial.SortedFan
import all HeunSpectralTrees.LowRadial.WidthPlan
import all HeunSpectralTrees.Main.ArmChart
import all HeunSpectralTrees.Main.ArmComponents
import all HeunSpectralTrees.Main.ArmCount
import all HeunSpectralTrees.Main.ArmCover
import all HeunSpectralTrees.Main.ArmCuts
import all HeunSpectralTrees.Main.ArmDegree
import all HeunSpectralTrees.Main.ArmEnds
import all HeunSpectralTrees.Main.ArmInterior
import all HeunSpectralTrees.Main.ArmInverse
import all HeunSpectralTrees.Main.ArmMeet
import all HeunSpectralTrees.Main.ArmOrder
import all HeunSpectralTrees.Main.ArmPath
import all HeunSpectralTrees.Main.ArmSubdivision
import all HeunSpectralTrees.Main.ArmTracks
import all HeunSpectralTrees.Main.ArmTree
import all HeunSpectralTrees.Main.ArmTurns
import all HeunSpectralTrees.Main.ArmWeights
import all HeunSpectralTrees.Main.ArmWindow
import all HeunSpectralTrees.Main.Assembly
import all HeunSpectralTrees.Main.Auxiliary
import all HeunSpectralTrees.Main.Complete
import all HeunSpectralTrees.Main.Consequences
import all HeunSpectralTrees.Main.Convergence
import all HeunSpectralTrees.Main.CornerAngle
import all HeunSpectralTrees.Main.CornerChart
import all HeunSpectralTrees.Main.CornerCover
import all HeunSpectralTrees.Main.CornerCycle
import all HeunSpectralTrees.Main.CornerField
import all HeunSpectralTrees.Main.CornerList
import all HeunSpectralTrees.Main.CornerOrder
import all HeunSpectralTrees.Main.CornerPair
import all HeunSpectralTrees.Main.CornerShape
import all HeunSpectralTrees.Main.CornerWinner
import all HeunSpectralTrees.Main.Cycles
import all HeunSpectralTrees.Main.EdgePeriods
import all HeunSpectralTrees.Main.Enclosed
import all HeunSpectralTrees.Main.EnvelopeDimension
import all HeunSpectralTrees.Main.ExteriorBranch
import all HeunSpectralTrees.Main.FluxAngle
import all HeunSpectralTrees.Main.FluxContinue
import all HeunSpectralTrees.Main.FluxCoordinate
import all HeunSpectralTrees.Main.FluxExtend
import all HeunSpectralTrees.Main.FluxImage
import all HeunSpectralTrees.Main.FluxLaw
import all HeunSpectralTrees.Main.FluxLocal
import all HeunSpectralTrees.Main.FluxPair
import all HeunSpectralTrees.Main.FluxPrefix
import all HeunSpectralTrees.Main.HeightIdentity
import all HeunSpectralTrees.Main.JointTree
import all HeunSpectralTrees.Main.MarkChart
import all HeunSpectralTrees.Main.MarkCompact
import all HeunSpectralTrees.Main.MarkDifferential
import all HeunSpectralTrees.Main.MarkFibre
import all HeunSpectralTrees.Main.MarkGraph
import all HeunSpectralTrees.Main.MarkNumber
import all HeunSpectralTrees.Main.MarkOrientation
import all HeunSpectralTrees.Main.MarkPeak
import all HeunSpectralTrees.Main.MarkPenalty
import all HeunSpectralTrees.Main.MarkPolygon
import all HeunSpectralTrees.Main.MarkRatio
import all HeunSpectralTrees.Main.MarkReduction
import all HeunSpectralTrees.Main.MarkRotation
import all HeunSpectralTrees.Main.MarkScale
import all HeunSpectralTrees.Main.MarkSplit
import all HeunSpectralTrees.Main.MarkSurvival
import all HeunSpectralTrees.Main.MarkVariation
import all HeunSpectralTrees.Main.MarkWeight
import all HeunSpectralTrees.Main.MarkWinner
import all HeunSpectralTrees.Main.Quartic
import all HeunSpectralTrees.Main.RayAdjacent
import all HeunSpectralTrees.Main.RayAnnulus
import all HeunSpectralTrees.Main.RayBalance
import all HeunSpectralTrees.Main.RayBridge
import all HeunSpectralTrees.Main.RayCircleOrder
import all HeunSpectralTrees.Main.RayDiscrete
import all HeunSpectralTrees.Main.RayEndGauge
import all HeunSpectralTrees.Main.RayExact
import all HeunSpectralTrees.Main.RayExhaustion
import all HeunSpectralTrees.Main.RayFTC
import all HeunSpectralTrees.Main.RayFar
import all HeunSpectralTrees.Main.RayFlux
import all HeunSpectralTrees.Main.RayGauge
import all HeunSpectralTrees.Main.RayGreen
import all HeunSpectralTrees.Main.RayGrowth
import all HeunSpectralTrees.Main.RayLink
import all HeunSpectralTrees.Main.RayModel
import all HeunSpectralTrees.Main.RayNonzero
import all HeunSpectralTrees.Main.RayOrder
import all HeunSpectralTrees.Main.RayPair
import all HeunSpectralTrees.Main.RayPassage
import all HeunSpectralTrees.Main.RayPositive
import all HeunSpectralTrees.Main.RayProduct
import all HeunSpectralTrees.Main.RayRecursion
import all HeunSpectralTrees.Main.RaySector
import all HeunSpectralTrees.Main.RaySpacing
import all HeunSpectralTrees.Main.RayTipGauge
import all HeunSpectralTrees.Main.RayTrace
import all HeunSpectralTrees.Main.RayTraceEnds
import all HeunSpectralTrees.Main.RayTransition
import all HeunSpectralTrees.Main.RayTriple
import all HeunSpectralTrees.Main.RayUniform
import all HeunSpectralTrees.Main.SimpleLeaves
import all HeunSpectralTrees.Main.SpectralHeight
import all HeunSpectralTrees.Main.ThreeProblems
import all HeunSpectralTrees.Main.TipAngles
import all HeunSpectralTrees.Main.TipMidpoint
import all HeunSpectralTrees.Main.TipOrder
import all HeunSpectralTrees.Main.TipSort
import all HeunSpectralTrees.Main.TipTwo
import all HeunSpectralTrees.Main.UniformDet
import all HeunSpectralTrees.Periods.BranchSelection
import all HeunSpectralTrees.Periods.ClosedAction
import all HeunSpectralTrees.Periods.CompleteJump
import all HeunSpectralTrees.Periods.ConeMiddle
import all HeunSpectralTrees.Periods.ConeNeighborhood
import all HeunSpectralTrees.Periods.ConeRadius
import all HeunSpectralTrees.Periods.ConeSample
import all HeunSpectralTrees.Periods.ConeTipIntegral
import all HeunSpectralTrees.Periods.CutAction
import all HeunSpectralTrees.Periods.CycleFour
import all HeunSpectralTrees.Periods.CylinderAngular
import all HeunSpectralTrees.Periods.CylinderCorners
import all HeunSpectralTrees.Periods.CylinderCycle
import all HeunSpectralTrees.Periods.CylinderHeight
import all HeunSpectralTrees.Periods.EndBridgePeriod
import all HeunSpectralTrees.Periods.GeneralPF
import all HeunSpectralTrees.Periods.GeneralPair
import all HeunSpectralTrees.Periods.History
import all HeunSpectralTrees.Periods.HistoryShift
import all HeunSpectralTrees.Periods.InitialOmega
import all HeunSpectralTrees.Periods.IntegralBranch
import all HeunSpectralTrees.Periods.IntegralEnvelope
import all HeunSpectralTrees.Periods.JointBranch
import all HeunSpectralTrees.Periods.JointTest
import all HeunSpectralTrees.Periods.JumpPeriod
import all HeunSpectralTrees.Periods.LiftIntegral
import all HeunSpectralTrees.Periods.MassPeriod
import all HeunSpectralTrees.Periods.OmegaArc
import all HeunSpectralTrees.Periods.PairedPeriod
import all HeunSpectralTrees.Periods.QuarticTest
import all HeunSpectralTrees.Periods.RayContinuation
import all HeunSpectralTrees.Periods.RayCycle
import all HeunSpectralTrees.Periods.Regularize
import all HeunSpectralTrees.Periods.RelativeCycle
import all HeunSpectralTrees.Periods.RotationFailure
import all HeunSpectralTrees.Periods.SectorChange
import all HeunSpectralTrees.Periods.SectorMass
import all HeunSpectralTrees.Periods.SelectedVariation
import all HeunSpectralTrees.Periods.Separated
import all HeunSpectralTrees.Periods.StraightArm
import all HeunSpectralTrees.Periods.TailOmega
import all HeunSpectralTrees.Periods.TerminalPrimitive
import all HeunSpectralTrees.Periods.TipBridge
import all HeunSpectralTrees.Periods.TipBridgePeriod
import all HeunSpectralTrees.Periods.VerticalOrdinary
import all HeunSpectralTrees.Periods.VerticalPeriod
import all HeunSpectralTrees.Periods.VerticalQuartic
import all HeunSpectralTrees.Selection.Barrier
import all HeunSpectralTrees.Selection.BarrierActions
import all HeunSpectralTrees.Selection.BarrierDimension
import all HeunSpectralTrees.Selection.CountsActual
import all HeunSpectralTrees.Selection.CountsBranch
import all HeunSpectralTrees.Selection.CountsCompact
import all HeunSpectralTrees.Selection.CountsContinue
import all HeunSpectralTrees.Selection.CountsControl
import all HeunSpectralTrees.Selection.CountsEmbedded
import all HeunSpectralTrees.Selection.CountsFixed
import all HeunSpectralTrees.Selection.CountsInverse
import all HeunSpectralTrees.Selection.CountsJoin
import all HeunSpectralTrees.Selection.CountsMoving
import all HeunSpectralTrees.Selection.CountsOutgoing
import all HeunSpectralTrees.Selection.CountsTurn
import all HeunSpectralTrees.Selection.CountsVelocity
import all HeunSpectralTrees.Selection.GlueAlign
import all HeunSpectralTrees.Selection.GlueApex
import all HeunSpectralTrees.Selection.GlueApexAvoid
import all HeunSpectralTrees.Selection.GlueApexChoice
import all HeunSpectralTrees.Selection.GlueApexCover
import all HeunSpectralTrees.Selection.GlueApexDirection
import all HeunSpectralTrees.Selection.GlueApexFlat
import all HeunSpectralTrees.Selection.GlueApexLine
import all HeunSpectralTrees.Selection.GlueApexPhase
import all HeunSpectralTrees.Selection.GlueApexScale
import all HeunSpectralTrees.Selection.GlueApexSide
import all HeunSpectralTrees.Selection.GlueApexValue
import all HeunSpectralTrees.Selection.GlueApexWedge
import all HeunSpectralTrees.Selection.GlueArc
import all HeunSpectralTrees.Selection.GlueBand
import all HeunSpectralTrees.Selection.GlueBorder
import all HeunSpectralTrees.Selection.GlueBranchPatch
import all HeunSpectralTrees.Selection.GlueChart
import all HeunSpectralTrees.Selection.GlueClosedMap
import all HeunSpectralTrees.Selection.GlueClosedRadius
import all HeunSpectralTrees.Selection.GlueConstants
import all HeunSpectralTrees.Selection.GlueCover
import all HeunSpectralTrees.Selection.GlueCylinder
import all HeunSpectralTrees.Selection.GlueDevelop
import all HeunSpectralTrees.Selection.GlueEndCover
import all HeunSpectralTrees.Selection.GlueEndEdge
import all HeunSpectralTrees.Selection.GlueEndEscape
import all HeunSpectralTrees.Selection.GlueEndFlat
import all HeunSpectralTrees.Selection.GlueEndGap
import all HeunSpectralTrees.Selection.GlueEntire
import all HeunSpectralTrees.Selection.GlueFanUnique
import all HeunSpectralTrees.Selection.GlueFar
import all HeunSpectralTrees.Selection.GlueFibre
import all HeunSpectralTrees.Selection.GlueFibreLift
import all HeunSpectralTrees.Selection.GlueFieldPower
import all HeunSpectralTrees.Selection.GlueGap
import all HeunSpectralTrees.Selection.GlueGlobal
import all HeunSpectralTrees.Selection.GlueImageClosed
import all HeunSpectralTrees.Selection.GlueInitialWedge
import all HeunSpectralTrees.Selection.GlueInverseLocal
import all HeunSpectralTrees.Selection.GlueInverseSeam
import all HeunSpectralTrees.Selection.GlueLocalIso
import all HeunSpectralTrees.Selection.GlueLowerApex
import all HeunSpectralTrees.Selection.GlueLowerInner
import all HeunSpectralTrees.Selection.GlueLowerSeam
import all HeunSpectralTrees.Selection.GlueMapCompact
import all HeunSpectralTrees.Selection.GlueMapLine
import all HeunSpectralTrees.Selection.GlueMapPower
import all HeunSpectralTrees.Selection.GlueModel
import all HeunSpectralTrees.Selection.GlueModelLift
import all HeunSpectralTrees.Selection.GlueModelPower
import all HeunSpectralTrees.Selection.GlueNonzero
import all HeunSpectralTrees.Selection.GlueOneSector
import all HeunSpectralTrees.Selection.GlueOpenHalf
import all HeunSpectralTrees.Selection.GlueOrientation
import all HeunSpectralTrees.Selection.GluePair
import all HeunSpectralTrees.Selection.GluePhysicalApex
import all HeunSpectralTrees.Selection.GluePhysicalEnd
import all HeunSpectralTrees.Selection.GluePhysicalPower
import all HeunSpectralTrees.Selection.GluePropagate
import all HeunSpectralTrees.Selection.GlueRadialDrift
import all HeunSpectralTrees.Selection.GlueRadialStart
import all HeunSpectralTrees.Selection.GlueRadius
import all HeunSpectralTrees.Selection.GlueRadiusBase
import all HeunSpectralTrees.Selection.GlueRatioLimit
import all HeunSpectralTrees.Selection.GlueRealDrift
import all HeunSpectralTrees.Selection.GlueRealModels
import all HeunSpectralTrees.Selection.GlueRegularTips
import all HeunSpectralTrees.Selection.GlueRim
import all HeunSpectralTrees.Selection.GlueRootRatio
import all HeunSpectralTrees.Selection.GlueRotation
import all HeunSpectralTrees.Selection.GlueSeam
import all HeunSpectralTrees.Selection.GlueSeamGerm
import all HeunSpectralTrees.Selection.GlueShore
import all HeunSpectralTrees.Selection.GlueSideEnd
import all HeunSpectralTrees.Selection.GlueSideSign
import all HeunSpectralTrees.Selection.GlueSides
import all HeunSpectralTrees.Selection.GlueSimplex
import all HeunSpectralTrees.Selection.GlueSlice
import all HeunSpectralTrees.Selection.GlueStraightAxis
import all HeunSpectralTrees.Selection.GlueTip
import all HeunSpectralTrees.Selection.GlueTransfer
import all HeunSpectralTrees.Selection.GlueTransferSeam
import all HeunSpectralTrees.Selection.GlueTransition
import all HeunSpectralTrees.Selection.GlueTransport
import all HeunSpectralTrees.Selection.GlueTwoSides
import all HeunSpectralTrees.Selection.GlueUnfold
import all HeunSpectralTrees.Selection.GlueVector
import all HeunSpectralTrees.Selection.GlueWedgeSlice
import all HeunSpectralTrees.Selection.GlueWidth
import all HeunSpectralTrees.Selection.GlueWindow
import all HeunSpectralTrees.Selection.JointActions
import all HeunSpectralTrees.Selection.JointAdjacent
import all HeunSpectralTrees.Selection.JointConnected
import all HeunSpectralTrees.Selection.JointLabels
import all HeunSpectralTrees.Selection.JointLocus
import all HeunSpectralTrees.Selection.JointPlane
import all HeunSpectralTrees.Selection.JointScale
import all HeunSpectralTrees.Selection.JointWinner
import all HeunSpectralTrees.Selection.RankCentres
import all HeunSpectralTrees.Selection.RankDifference
import all HeunSpectralTrees.Selection.RankProjective
import all HeunSpectralTrees.Selection.RankRestriction
import all HeunSpectralTrees.WidthClosure.Boundary
import all HeunSpectralTrees.WidthClosure.ChangingEnds
import all HeunSpectralTrees.WidthClosure.Closed
import all HeunSpectralTrees.WidthClosure.Collision
import all HeunSpectralTrees.WidthClosure.Components
import all HeunSpectralTrees.WidthClosure.Control
import all HeunSpectralTrees.WidthClosure.Crowded
import all HeunSpectralTrees.WidthClosure.Cylinder
import all HeunSpectralTrees.WidthClosure.Growth
import all HeunSpectralTrees.WidthClosure.Imaginary
import all HeunSpectralTrees.WidthClosure.LateInverse
import all HeunSpectralTrees.WidthClosure.LateRatio
import all HeunSpectralTrees.WidthClosure.MarkedLimit
import all HeunSpectralTrees.WidthClosure.Multiplicity
import all HeunSpectralTrees.WidthClosure.Open
import all HeunSpectralTrees.WidthClosure.Perturbation
import all HeunSpectralTrees.WidthClosure.Reciprocal
import all HeunSpectralTrees.WidthClosure.Restore
import all HeunSpectralTrees.WidthClosure.Size
import all HeunSpectralTrees.WidthClosure.SmallCircle
import all HeunSpectralTrees.WidthClosure.TerminalLine
import all HeunSpectralTrees.WidthClosure.TieChamber
import all HeunSpectralTrees.WidthClosure.Transfer
import all HeunSpectralTrees.WidthClosure.Uniform

#check HeunSpectralTrees.Finite.High.Cauchy
#print HeunSpectralTrees.Finite.High.Cauchy
#print axioms HeunSpectralTrees.Finite.High.Cauchy

#check HeunSpectralTrees.Finite.High.SectorMap.piecewise
#print HeunSpectralTrees.Finite.High.SectorMap.piecewise
#print axioms HeunSpectralTrees.Finite.High.SectorMap.piecewise

#check HeunSpectralTrees.LowContact.Motion.Broken.rotationE
#print HeunSpectralTrees.LowContact.Motion.Broken.rotationE
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.rotationE

#check HeunSpectralTrees.LowContact.Motion.Broken.chosen_range
#print HeunSpectralTrees.LowContact.Motion.Broken.chosen_range
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.chosen_range

#check HeunSpectralTrees.LowContact.Motion.Broken.rotationE_cont
#print HeunSpectralTrees.LowContact.Motion.Broken.rotationE_cont
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.rotationE_cont

#check HeunSpectralTrees.LowContact.Motion.Broken.radialEta
#print HeunSpectralTrees.LowContact.Motion.Broken.radialEta
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.radialEta

#check HeunSpectralTrees.LowContact.Motion.Broken.swap_recovery
#print HeunSpectralTrees.LowContact.Motion.Broken.swap_recovery
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.swap_recovery

#check HeunSpectralTrees.LowContact.Motion.Broken.simple_recovery
#print HeunSpectralTrees.LowContact.Motion.Broken.simple_recovery
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.simple_recovery

#check HeunSpectralTrees.LowContact.Motion.Broken.cyclic_four
#print HeunSpectralTrees.LowContact.Motion.Broken.cyclic_four
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.cyclic_four

#check HeunSpectralTrees.LowContact.Motion.Broken.outer_tilts
#print HeunSpectralTrees.LowContact.Motion.Broken.outer_tilts
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.outer_tilts

#check HeunSpectralTrees.LowContact.Motion.Broken.third_interval
#print HeunSpectralTrees.LowContact.Motion.Broken.third_interval
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.third_interval

#check HeunSpectralTrees.Geometry.power_constant
#print HeunSpectralTrees.Geometry.power_constant
#print axioms HeunSpectralTrees.Geometry.power_constant

#check HeunSpectralTrees.Geometry.log_constant
#print HeunSpectralTrees.Geometry.log_constant
#print axioms HeunSpectralTrees.Geometry.log_constant

#check HeunSpectralTrees.Geometry.initialIntegral
#print HeunSpectralTrees.Geometry.initialIntegral
#print axioms HeunSpectralTrees.Geometry.initialIntegral

#check HeunSpectralTrees.Geometry.initialIntegral_analytic
#print HeunSpectralTrees.Geometry.initialIntegral_analytic
#print axioms HeunSpectralTrees.Geometry.initialIntegral_analytic

#check HeunSpectralTrees.Geometry.initialIntegral_zero
#print HeunSpectralTrees.Geometry.initialIntegral_zero
#print axioms HeunSpectralTrees.Geometry.initialIntegral_zero

#check HeunSpectralTrees.Geometry.positive_innerPatch
#print HeunSpectralTrees.Geometry.positive_innerPatch
#print axioms HeunSpectralTrees.Geometry.positive_innerPatch

#check HeunSpectralTrees.Geometry.initialIntegral_eq
#print HeunSpectralTrees.Geometry.initialIntegral_eq
#print axioms HeunSpectralTrees.Geometry.initialIntegral_eq

#check HeunSpectralTrees.Geometry.outerRay_compact
#print HeunSpectralTrees.Geometry.outerRay_compact
#print axioms HeunSpectralTrees.Geometry.outerRay_compact

#check HeunSpectralTrees.Geometry.collision_off_root
#print HeunSpectralTrees.Geometry.collision_off_root
#print axioms HeunSpectralTrees.Geometry.collision_off_root

#check HeunSpectralTrees.Geometry.SignedLimit
#print HeunSpectralTrees.Geometry.SignedLimit
#print axioms HeunSpectralTrees.Geometry.SignedLimit

#check HeunSpectralTrees.Geometry.signed_limit_exists
#print HeunSpectralTrees.Geometry.signed_limit_exists
#print axioms HeunSpectralTrees.Geometry.signed_limit_exists

#check HeunSpectralTrees.Geometry.SignedLimit.eq_of_same_angle
#print HeunSpectralTrees.Geometry.SignedLimit.eq_of_same_angle
#print axioms HeunSpectralTrees.Geometry.SignedLimit.eq_of_same_angle

#check HeunSpectralTrees.Periods.coneRay
#print HeunSpectralTrees.Periods.coneRay
#print axioms HeunSpectralTrees.Periods.coneRay

#check HeunSpectralTrees.Periods.liftSpeed_diff
#print HeunSpectralTrees.Periods.liftSpeed_diff
#print axioms HeunSpectralTrees.Periods.liftSpeed_diff

#check HeunSpectralTrees.Periods.coneRay_deriv
#print HeunSpectralTrees.Periods.coneRay_deriv
#print axioms HeunSpectralTrees.Periods.coneRay_deriv

#check HeunSpectralTrees.Periods.coneRay_integral
#print HeunSpectralTrees.Periods.coneRay_integral
#print axioms HeunSpectralTrees.Periods.coneRay_integral

#check HeunSpectralTrees.Periods.coneExtension
#print HeunSpectralTrees.Periods.coneExtension
#print axioms HeunSpectralTrees.Periods.coneExtension

#check HeunSpectralTrees.Periods.coneExtension_chart
#print HeunSpectralTrees.Periods.coneExtension_chart
#print axioms HeunSpectralTrees.Periods.coneExtension_chart

#check HeunSpectralTrees.Periods.LiftChart.at_fixed
#print HeunSpectralTrees.Periods.LiftChart.at_fixed
#print axioms HeunSpectralTrees.Periods.LiftChart.at_fixed

#check HeunSpectralTrees.Periods.cone_tip_integral
#print HeunSpectralTrees.Periods.cone_tip_integral
#print axioms HeunSpectralTrees.Periods.cone_tip_integral

#check HeunSpectralTrees.Periods.terminalRadius
#print HeunSpectralTrees.Periods.terminalRadius
#print axioms HeunSpectralTrees.Periods.terminalRadius

#check HeunSpectralTrees.Periods.terminalRadius_exists
#print HeunSpectralTrees.Periods.terminalRadius_exists
#print axioms HeunSpectralTrees.Periods.terminalRadius_exists

#check HeunSpectralTrees.Periods.terminalRadius.primitive
#print HeunSpectralTrees.Periods.terminalRadius.primitive
#print axioms HeunSpectralTrees.Periods.terminalRadius.primitive

#check HeunSpectralTrees.Periods.tail_period
#print HeunSpectralTrees.Periods.tail_period
#print axioms HeunSpectralTrees.Periods.tail_period

#check HeunSpectralTrees.Periods.sampleAction
#print HeunSpectralTrees.Periods.sampleAction
#print axioms HeunSpectralTrees.Periods.sampleAction

#check HeunSpectralTrees.Periods.sampleAction_step
#print HeunSpectralTrees.Periods.sampleAction_step
#print axioms HeunSpectralTrees.Periods.sampleAction_step

#check HeunSpectralTrees.Periods.initialZ
#print HeunSpectralTrees.Periods.initialZ
#print axioms HeunSpectralTrees.Periods.initialZ

#check HeunSpectralTrees.Periods.initialY
#print HeunSpectralTrees.Periods.initialY
#print axioms HeunSpectralTrees.Periods.initialY

#check HeunSpectralTrees.Periods.TipCut.start
#print HeunSpectralTrees.Periods.TipCut.start
#print axioms HeunSpectralTrees.Periods.TipCut.start

#check HeunSpectralTrees.Periods.TipCut.init_ne
#print HeunSpectralTrees.Periods.TipCut.init_ne
#print axioms HeunSpectralTrees.Periods.TipCut.init_ne

#check HeunSpectralTrees.Periods.TipCut.shift
#print HeunSpectralTrees.Periods.TipCut.shift
#print axioms HeunSpectralTrees.Periods.TipCut.shift

#check HeunSpectralTrees.Periods.initialZ_smooth
#print HeunSpectralTrees.Periods.initialZ_smooth
#print axioms HeunSpectralTrees.Periods.initialZ_smooth

#check HeunSpectralTrees.Periods.initialZ_bound
#print HeunSpectralTrees.Periods.initialZ_bound
#print axioms HeunSpectralTrees.Periods.initialZ_bound

#check HeunSpectralTrees.Periods.ordinary_initial
#print HeunSpectralTrees.Periods.ordinary_initial
#print axioms HeunSpectralTrees.Periods.ordinary_initial

#check HeunSpectralTrees.Periods.quartic_arm_moments
#print HeunSpectralTrees.Periods.quartic_arm_moments
#print axioms HeunSpectralTrees.Periods.quartic_arm_moments

#check HeunSpectralTrees.Planar.OrientedPair
#print HeunSpectralTrees.Planar.OrientedPair
#print axioms HeunSpectralTrees.Planar.OrientedPair

#check HeunSpectralTrees.Planar.ArmChart
#print HeunSpectralTrees.Planar.ArmChart
#print axioms HeunSpectralTrees.Planar.ArmChart

#check HeunSpectralTrees.Energy.pole_residue
#print HeunSpectralTrees.Energy.pole_residue
#print axioms HeunSpectralTrees.Energy.pole_residue

#check HeunSpectralTrees.Energy.some_root_nonzero
#print HeunSpectralTrees.Energy.some_root_nonzero
#print axioms HeunSpectralTrees.Energy.some_root_nonzero

#check HeunSpectralTrees.Energy.nonzero_regular
#print HeunSpectralTrees.Energy.nonzero_regular
#print axioms HeunSpectralTrees.Energy.nonzero_regular

#check HeunSpectralTrees.Selection.maximal_tie_card
#print HeunSpectralTrees.Selection.maximal_tie_card
#print axioms HeunSpectralTrees.Selection.maximal_tie_card

#check HeunSpectralTrees.Selection.crossedRoots
#print HeunSpectralTrees.Selection.crossedRoots
#print axioms HeunSpectralTrees.Selection.crossedRoots

#check HeunSpectralTrees.Selection.crossedRoots_self
#print HeunSpectralTrees.Selection.crossedRoots_self
#print axioms HeunSpectralTrees.Selection.crossedRoots_self

#check HeunSpectralTrees.Selection.gap_labels
#print HeunSpectralTrees.Selection.gap_labels
#print axioms HeunSpectralTrees.Selection.gap_labels

#check HeunSpectralTrees.Selection.unit_gap
#print HeunSpectralTrees.Selection.unit_gap
#print axioms HeunSpectralTrees.Selection.unit_gap

#check HeunSpectralTrees.Selection.turn_injective
#print HeunSpectralTrees.Selection.turn_injective
#print axioms HeunSpectralTrees.Selection.turn_injective

#check HeunSpectralTrees.Selection.unique_sector_root
#print HeunSpectralTrees.Selection.unique_sector_root
#print axioms HeunSpectralTrees.Selection.unique_sector_root

#check HeunSpectralTrees.Selection.remainingProduct
#print HeunSpectralTrees.Selection.remainingProduct
#print axioms HeunSpectralTrees.Selection.remainingProduct

#check HeunSpectralTrees.Selection.remainingProduct_factor
#print HeunSpectralTrees.Selection.remainingProduct_factor
#print axioms HeunSpectralTrees.Selection.remainingProduct_factor

#check HeunSpectralTrees.Selection.remainingProduct_analytic
#print HeunSpectralTrees.Selection.remainingProduct_analytic
#print axioms HeunSpectralTrees.Selection.remainingProduct_analytic

#check HeunSpectralTrees.Selection.SectorDevelopment
#print HeunSpectralTrees.Selection.SectorDevelopment
#print axioms HeunSpectralTrees.Selection.SectorDevelopment

#check HeunSpectralTrees.Selection.SectorDevelopment.tip_nonzero
#print HeunSpectralTrees.Selection.SectorDevelopment.tip_nonzero
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.tip_nonzero

#check HeunSpectralTrees.Selection.develop_component
#print HeunSpectralTrees.Selection.develop_component
#print axioms HeunSpectralTrees.Selection.develop_component

#check HeunSpectralTrees.Selection.develop_sector
#print HeunSpectralTrees.Selection.develop_sector
#print axioms HeunSpectralTrees.Selection.develop_sector

#check HeunSpectralTrees.Selection.affine_transition
#print HeunSpectralTrees.Selection.affine_transition
#print axioms HeunSpectralTrees.Selection.affine_transition

#check HeunSpectralTrees.Selection.localDevelopment
#print HeunSpectralTrees.Selection.localDevelopment
#print axioms HeunSpectralTrees.Selection.localDevelopment

#check HeunSpectralTrees.Selection.SectorDevelopment.local_deriv
#print HeunSpectralTrees.Selection.SectorDevelopment.local_deriv
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.local_deriv

#check HeunSpectralTrees.Selection.tipField
#print HeunSpectralTrees.Selection.tipField
#print axioms HeunSpectralTrees.Selection.tipField

#check HeunSpectralTrees.Selection.flatBranch
#print HeunSpectralTrees.Selection.flatBranch
#print axioms HeunSpectralTrees.Selection.flatBranch

#check HeunSpectralTrees.Selection.flatBranch.nonzero
#print HeunSpectralTrees.Selection.flatBranch.nonzero
#print axioms HeunSpectralTrees.Selection.flatBranch.nonzero

#check HeunSpectralTrees.Selection.SectorDevelopment.field_analytic
#print HeunSpectralTrees.Selection.SectorDevelopment.field_analytic
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.field_analytic

#check HeunSpectralTrees.Selection.SectorDevelopment.field_constant
#print HeunSpectralTrees.Selection.SectorDevelopment.field_constant
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.field_constant

#check HeunSpectralTrees.Selection.SectorDevelopment.field_extension
#print HeunSpectralTrees.Selection.SectorDevelopment.field_extension
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.field_extension

#check HeunSpectralTrees.Selection.independent_centres
#print HeunSpectralTrees.Selection.independent_centres
#print axioms HeunSpectralTrees.Selection.independent_centres

#check HeunSpectralTrees.Selection.centre_variation_surjective
#print HeunSpectralTrees.Selection.centre_variation_surjective
#print axioms HeunSpectralTrees.Selection.centre_variation_surjective

#check HeunSpectralTrees.Finite.High.Exceptional
#print HeunSpectralTrees.Finite.High.Exceptional
#print axioms HeunSpectralTrees.Finite.High.Exceptional

#check HeunSpectralTrees.Finite.High.Exceptional.ae
#print HeunSpectralTrees.Finite.High.Exceptional.ae
#print axioms HeunSpectralTrees.Finite.High.Exceptional.ae

#check HeunSpectralTrees.Finite.High.Transported.representative
#print HeunSpectralTrees.Finite.High.Transported.representative
#print axioms HeunSpectralTrees.Finite.High.Transported.representative

#check HeunSpectralTrees.Finite.High.Transported.off_seam
#print HeunSpectralTrees.Finite.High.Transported.off_seam
#print axioms HeunSpectralTrees.Finite.High.Transported.off_seam

#check HeunSpectralTrees.Finite.High.Transported.on_seam
#print HeunSpectralTrees.Finite.High.Transported.on_seam
#print axioms HeunSpectralTrees.Finite.High.Transported.on_seam

#check HeunSpectralTrees.Finite.High.Transported.adjust_regular
#print HeunSpectralTrees.Finite.High.Transported.adjust_regular
#print axioms HeunSpectralTrees.Finite.High.Transported.adjust_regular

#check HeunSpectralTrees.Finite.High.Transported.adjusted
#print HeunSpectralTrees.Finite.High.Transported.adjusted
#print axioms HeunSpectralTrees.Finite.High.Transported.adjusted

#check HeunSpectralTrees.LowContact.Motion.Broken.eta_other
#print HeunSpectralTrees.LowContact.Motion.Broken.eta_other
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.eta_other

#check HeunSpectralTrees.LowContact.Motion.Broken.eta_near
#print HeunSpectralTrees.LowContact.Motion.Broken.eta_near
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.eta_near

#check HeunSpectralTrees.LowContact.Motion.Broken.eta_forward
#print HeunSpectralTrees.LowContact.Motion.Broken.eta_forward
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.eta_forward

#check HeunSpectralTrees.LowContact.Motion.Broken.eta_reverse
#print HeunSpectralTrees.LowContact.Motion.Broken.eta_reverse
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.eta_reverse

#check HeunSpectralTrees.Geometry.phase_endpoint
#print HeunSpectralTrees.Geometry.phase_endpoint
#print axioms HeunSpectralTrees.Geometry.phase_endpoint

#check HeunSpectralTrees.Geometry.collision_unit_limit
#print HeunSpectralTrees.Geometry.collision_unit_limit
#print axioms HeunSpectralTrees.Geometry.collision_unit_limit

#check HeunSpectralTrees.Geometry.SignedLimit.antipodal
#print HeunSpectralTrees.Geometry.SignedLimit.antipodal
#print axioms HeunSpectralTrees.Geometry.SignedLimit.antipodal

#check HeunSpectralTrees.Geometry.one_ray_tie_limit
#print HeunSpectralTrees.Geometry.one_ray_tie_limit
#print axioms HeunSpectralTrees.Geometry.one_ray_tie_limit

#check HeunSpectralTrees.Geometry.norm_polar
#print HeunSpectralTrees.Geometry.norm_polar
#print axioms HeunSpectralTrees.Geometry.norm_polar

#check HeunSpectralTrees.Geometry.log_polar
#print HeunSpectralTrees.Geometry.log_polar
#print axioms HeunSpectralTrees.Geometry.log_polar

#check HeunSpectralTrees.Geometry.cpow_polar
#print HeunSpectralTrees.Geometry.cpow_polar
#print axioms HeunSpectralTrees.Geometry.cpow_polar

#check HeunSpectralTrees.Geometry.nonreal_polar
#print HeunSpectralTrees.Geometry.nonreal_polar
#print axioms HeunSpectralTrees.Geometry.nonreal_polar

#check HeunSpectralTrees.Geometry.extend_signed
#print HeunSpectralTrees.Geometry.extend_signed
#print axioms HeunSpectralTrees.Geometry.extend_signed

#check HeunSpectralTrees.Geometry.inner_polar_continuous
#print HeunSpectralTrees.Geometry.inner_polar_continuous
#print axioms HeunSpectralTrees.Geometry.inner_polar_continuous

#check HeunSpectralTrees.Periods.coneRadius
#print HeunSpectralTrees.Periods.coneRadius
#print axioms HeunSpectralTrees.Periods.coneRadius

#check HeunSpectralTrees.Periods.coneRay_sample
#print HeunSpectralTrees.Periods.coneRay_sample
#print axioms HeunSpectralTrees.Periods.coneRay_sample

#check HeunSpectralTrees.Periods.initial_period
#print HeunSpectralTrees.Periods.initial_period
#print axioms HeunSpectralTrees.Periods.initial_period

#check HeunSpectralTrees.Energy.weight_pow
#print HeunSpectralTrees.Energy.weight_pow
#print axioms HeunSpectralTrees.Energy.weight_pow

#check HeunSpectralTrees.Energy.multiplier_scaled
#print HeunSpectralTrees.Energy.multiplier_scaled
#print axioms HeunSpectralTrees.Energy.multiplier_scaled

#check HeunSpectralTrees.Energy.multiplier_root
#print HeunSpectralTrees.Energy.multiplier_root
#print axioms HeunSpectralTrees.Energy.multiplier_root

#check HeunSpectralTrees.Energy.rational_continuous_tip
#print HeunSpectralTrees.Energy.rational_continuous_tip
#print axioms HeunSpectralTrees.Energy.rational_continuous_tip

#check HeunSpectralTrees.Energy.multiplier_tip
#print HeunSpectralTrees.Energy.multiplier_tip
#print axioms HeunSpectralTrees.Energy.multiplier_tip

#check HeunSpectralTrees.Selection.seam_coordinate
#print HeunSpectralTrees.Selection.seam_coordinate
#print axioms HeunSpectralTrees.Selection.seam_coordinate

#check HeunSpectralTrees.Selection.innerTrace
#print HeunSpectralTrees.Selection.innerTrace
#print axioms HeunSpectralTrees.Selection.innerTrace

#check HeunSpectralTrees.Selection.innerTrace_eq
#print HeunSpectralTrees.Selection.innerTrace_eq
#print axioms HeunSpectralTrees.Selection.innerTrace_eq

#check HeunSpectralTrees.Selection.SectorDevelopment.seam_local
#print HeunSpectralTrees.Selection.SectorDevelopment.seam_local
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.seam_local

#check HeunSpectralTrees.Selection.SectorDevelopment.seam
#print HeunSpectralTrees.Selection.SectorDevelopment.seam
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.seam

#check HeunSpectralTrees.Selection.repeatCentres
#print HeunSpectralTrees.Selection.repeatCentres
#print axioms HeunSpectralTrees.Selection.repeatCentres

#check HeunSpectralTrees.Selection.onCentres
#print HeunSpectralTrees.Selection.onCentres
#print axioms HeunSpectralTrees.Selection.onCentres

#check HeunSpectralTrees.Selection.centres_chain
#print HeunSpectralTrees.Selection.centres_chain
#print axioms HeunSpectralTrees.Selection.centres_chain

#check HeunSpectralTrees.Selection.centres_surjective
#print HeunSpectralTrees.Selection.centres_surjective
#print axioms HeunSpectralTrees.Selection.centres_surjective

#check HeunSpectralTrees.Finite.High.boundaries
#print HeunSpectralTrees.Finite.High.boundaries
#print axioms HeunSpectralTrees.Finite.High.boundaries

#check HeunSpectralTrees.Finite.High.open_sector
#print HeunSpectralTrees.Finite.High.open_sector
#print axioms HeunSpectralTrees.Finite.High.open_sector

#check HeunSpectralTrees.Finite.High.EndValues
#print HeunSpectralTrees.Finite.High.EndValues
#print axioms HeunSpectralTrees.Finite.High.EndValues

#check HeunSpectralTrees.Finite.High.Transported.end_of_interiors
#print HeunSpectralTrees.Finite.High.Transported.end_of_interiors
#print axioms HeunSpectralTrees.Finite.High.Transported.end_of_interiors

#check HeunSpectralTrees.LowContact.Motion.Broken.Operation
#print HeunSpectralTrees.LowContact.Motion.Broken.Operation
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Operation

#check HeunSpectralTrees.LowContact.Motion.Broken.Acts
#print HeunSpectralTrees.LowContact.Motion.Broken.Acts
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Acts

#check HeunSpectralTrees.LowContact.Motion.Broken.phaseWeight
#print HeunSpectralTrees.LowContact.Motion.Broken.phaseWeight
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.phaseWeight

#check HeunSpectralTrees.LowContact.Motion.Broken.radialVector
#print HeunSpectralTrees.LowContact.Motion.Broken.radialVector
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.radialVector

#check HeunSpectralTrees.LowContact.Motion.Broken.Matches
#print HeunSpectralTrees.LowContact.Motion.Broken.Matches
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Matches

#check HeunSpectralTrees.LowContact.Motion.Broken.acts_add
#print HeunSpectralTrees.LowContact.Motion.Broken.acts_add
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.acts_add

#check HeunSpectralTrees.LowContact.Motion.Broken.acts_mul
#print HeunSpectralTrees.LowContact.Motion.Broken.acts_mul
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.acts_mul

#check HeunSpectralTrees.LowContact.Motion.Broken.selection
#print HeunSpectralTrees.LowContact.Motion.Broken.selection
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.selection

#check HeunSpectralTrees.LowContact.Motion.Broken.matchForm
#print HeunSpectralTrees.LowContact.Motion.Broken.matchForm
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matchForm

#check HeunSpectralTrees.LowContact.Motion.Broken.match_test
#print HeunSpectralTrees.LowContact.Motion.Broken.match_test
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.match_test

#check HeunSpectralTrees.Geometry.dilation
#print HeunSpectralTrees.Geometry.dilation
#print axioms HeunSpectralTrees.Geometry.dilation

#check HeunSpectralTrees.Geometry.weightedDilation
#print HeunSpectralTrees.Geometry.weightedDilation
#print axioms HeunSpectralTrees.Geometry.weightedDilation

#check HeunSpectralTrees.Geometry.angularRate
#print HeunSpectralTrees.Geometry.angularRate
#print axioms HeunSpectralTrees.Geometry.angularRate

#check HeunSpectralTrees.Geometry.angularRate_ne
#print HeunSpectralTrees.Geometry.angularRate_ne
#print axioms HeunSpectralTrees.Geometry.angularRate_ne

#check HeunSpectralTrees.Geometry.dilation_zero
#print HeunSpectralTrees.Geometry.dilation_zero
#print axioms HeunSpectralTrees.Geometry.dilation_zero

#check HeunSpectralTrees.Geometry.dilation_rotation
#print HeunSpectralTrees.Geometry.dilation_rotation
#print axioms HeunSpectralTrees.Geometry.dilation_rotation

#check HeunSpectralTrees.Geometry.analytic_dilation
#print HeunSpectralTrees.Geometry.analytic_dilation
#print axioms HeunSpectralTrees.Geometry.analytic_dilation

#check HeunSpectralTrees.Geometry.weightedDilation_deriv
#print HeunSpectralTrees.Geometry.weightedDilation_deriv
#print axioms HeunSpectralTrees.Geometry.weightedDilation_deriv

#check HeunSpectralTrees.Geometry.nonresonant
#print HeunSpectralTrees.Geometry.nonresonant
#print axioms HeunSpectralTrees.Geometry.nonresonant

#check HeunSpectralTrees.Geometry.extend_signed_le
#print HeunSpectralTrees.Geometry.extend_signed_le
#print axioms HeunSpectralTrees.Geometry.extend_signed_le

#check HeunSpectralTrees.Geometry.polarPower
#print HeunSpectralTrees.Geometry.polarPower
#print axioms HeunSpectralTrees.Geometry.polarPower

#check HeunSpectralTrees.Geometry.polarPower_continuous
#print HeunSpectralTrees.Geometry.polarPower_continuous
#print axioms HeunSpectralTrees.Geometry.polarPower_continuous

#check HeunSpectralTrees.Geometry.inner_polar_estimate
#print HeunSpectralTrees.Geometry.inner_polar_estimate
#print axioms HeunSpectralTrees.Geometry.inner_polar_estimate

#check HeunSpectralTrees.Geometry.rayLog
#print HeunSpectralTrees.Geometry.rayLog
#print axioms HeunSpectralTrees.Geometry.rayLog

#check HeunSpectralTrees.Geometry.rayArg
#print HeunSpectralTrees.Geometry.rayArg
#print axioms HeunSpectralTrees.Geometry.rayArg

#check HeunSpectralTrees.Geometry.exp_rayLog
#print HeunSpectralTrees.Geometry.exp_rayLog
#print axioms HeunSpectralTrees.Geometry.exp_rayLog

#check HeunSpectralTrees.Geometry.rayLog_regular
#print HeunSpectralTrees.Geometry.rayLog_regular
#print axioms HeunSpectralTrees.Geometry.rayLog_regular

#check HeunSpectralTrees.Geometry.rayArg_limit
#print HeunSpectralTrees.Geometry.rayArg_limit
#print axioms HeunSpectralTrees.Geometry.rayArg_limit

#check HeunSpectralTrees.Geometry.phase_rayArg
#print HeunSpectralTrees.Geometry.phase_rayArg
#print axioms HeunSpectralTrees.Geometry.phase_rayArg

#check HeunSpectralTrees.Geometry.polar_rayArg
#print HeunSpectralTrees.Geometry.polar_rayArg
#print axioms HeunSpectralTrees.Geometry.polar_rayArg

#check HeunSpectralTrees.Geometry.rayLog_polar
#print HeunSpectralTrees.Geometry.rayLog_polar
#print axioms HeunSpectralTrees.Geometry.rayLog_polar

#check HeunSpectralTrees.Geometry.rayLog_limit
#print HeunSpectralTrees.Geometry.rayLog_limit
#print axioms HeunSpectralTrees.Geometry.rayLog_limit

#check HeunSpectralTrees.Geometry.polar_exponential
#print HeunSpectralTrees.Geometry.polar_exponential
#print axioms HeunSpectralTrees.Geometry.polar_exponential

#check HeunSpectralTrees.Geometry.trial_position
#print HeunSpectralTrees.Geometry.trial_position
#print axioms HeunSpectralTrees.Geometry.trial_position

#check HeunSpectralTrees.Geometry.trial_distance
#print HeunSpectralTrees.Geometry.trial_distance
#print axioms HeunSpectralTrees.Geometry.trial_distance

#check HeunSpectralTrees.Periods.ScaledArc
#print HeunSpectralTrees.Periods.ScaledArc
#print axioms HeunSpectralTrees.Periods.ScaledArc

#check HeunSpectralTrees.Periods.initial_scaled_arc
#print HeunSpectralTrees.Periods.initial_scaled_arc
#print axioms HeunSpectralTrees.Periods.initial_scaled_arc

#check HeunSpectralTrees.Periods.join_initial
#print HeunSpectralTrees.Periods.join_initial
#print axioms HeunSpectralTrees.Periods.join_initial

#check HeunSpectralTrees.Periods.join_terminal
#print HeunSpectralTrees.Periods.join_terminal
#print axioms HeunSpectralTrees.Periods.join_terminal

#check HeunSpectralTrees.Periods.closed_four
#print HeunSpectralTrees.Periods.closed_four
#print axioms HeunSpectralTrees.Periods.closed_four

#check HeunSpectralTrees.Periods.initial_sampleAction
#print HeunSpectralTrees.Periods.initial_sampleAction
#print axioms HeunSpectralTrees.Periods.initial_sampleAction

#check HeunSpectralTrees.Periods.sampleAction_of_history
#print HeunSpectralTrees.Periods.sampleAction_of_history
#print axioms HeunSpectralTrees.Periods.sampleAction_of_history

#check HeunSpectralTrees.Energy.linear_at_cobounded
#print HeunSpectralTrees.Energy.linear_at_cobounded
#print axioms HeunSpectralTrees.Energy.linear_at_cobounded

#check HeunSpectralTrees.Energy.monic_at_cobounded
#print HeunSpectralTrees.Energy.monic_at_cobounded
#print axioms HeunSpectralTrees.Energy.monic_at_cobounded

#check HeunSpectralTrees.Energy.multiplier_rescale
#print HeunSpectralTrees.Energy.multiplier_rescale
#print axioms HeunSpectralTrees.Energy.multiplier_rescale

#check HeunSpectralTrees.Energy.multiplier_far
#print HeunSpectralTrees.Energy.multiplier_far
#print axioms HeunSpectralTrees.Energy.multiplier_far

#check HeunSpectralTrees.Selection.strictWinner_iff
#print HeunSpectralTrees.Selection.strictWinner_iff
#print axioms HeunSpectralTrees.Selection.strictWinner_iff

#check HeunSpectralTrees.Selection.variation_tie
#print HeunSpectralTrees.Selection.variation_tie
#print axioms HeunSpectralTrees.Selection.variation_tie

#check HeunSpectralTrees.Selection.barrier_actions
#print HeunSpectralTrees.Selection.barrier_actions
#print axioms HeunSpectralTrees.Selection.barrier_actions

#check HeunSpectralTrees.Selection.pairSector
#print HeunSpectralTrees.Selection.pairSector
#print axioms HeunSpectralTrees.Selection.pairSector

#check HeunSpectralTrees.Selection.AdjacentPair
#print HeunSpectralTrees.Selection.AdjacentPair
#print axioms HeunSpectralTrees.Selection.AdjacentPair

#check HeunSpectralTrees.Selection.AdjacentPair.pos
#print HeunSpectralTrees.Selection.AdjacentPair.pos
#print axioms HeunSpectralTrees.Selection.AdjacentPair.pos

#check HeunSpectralTrees.Selection.AdjacentPair.injective
#print HeunSpectralTrees.Selection.AdjacentPair.injective
#print axioms HeunSpectralTrees.Selection.AdjacentPair.injective

#check HeunSpectralTrees.Selection.AdjacentPair.tip
#print HeunSpectralTrees.Selection.AdjacentPair.tip
#print axioms HeunSpectralTrees.Selection.AdjacentPair.tip

#check HeunSpectralTrees.Selection.AdjacentPair.component
#print HeunSpectralTrees.Selection.AdjacentPair.component
#print axioms HeunSpectralTrees.Selection.AdjacentPair.component

#check HeunSpectralTrees.Selection.AdjacentPair.development
#print HeunSpectralTrees.Selection.AdjacentPair.development
#print axioms HeunSpectralTrees.Selection.AdjacentPair.development

#check HeunSpectralTrees.Selection.AdjacentPair.edge
#print HeunSpectralTrees.Selection.AdjacentPair.edge
#print axioms HeunSpectralTrees.Selection.AdjacentPair.edge

#check HeunSpectralTrees.Selection.AdjacentPair.seam_constants
#print HeunSpectralTrees.Selection.AdjacentPair.seam_constants
#print axioms HeunSpectralTrees.Selection.AdjacentPair.seam_constants

#check HeunSpectralTrees.Selection.actionDifferences
#print HeunSpectralTrees.Selection.actionDifferences
#print axioms HeunSpectralTrees.Selection.actionDifferences

#check HeunSpectralTrees.Selection.analytic_differences
#print HeunSpectralTrees.Selection.analytic_differences
#print axioms HeunSpectralTrees.Selection.analytic_differences

#check HeunSpectralTrees.Selection.differences_derivative
#print HeunSpectralTrees.Selection.differences_derivative
#print axioms HeunSpectralTrees.Selection.differences_derivative

#check HeunSpectralTrees.Selection.differences_section
#print HeunSpectralTrees.Selection.differences_section
#print axioms HeunSpectralTrees.Selection.differences_section

#check HeunSpectralTrees.Finite.High.turn_reduce
#print HeunSpectralTrees.Finite.High.turn_reduce
#print axioms HeunSpectralTrees.Finite.High.turn_reduce

#check HeunSpectralTrees.Finite.High.EndValues.bounded
#print HeunSpectralTrees.Finite.High.EndValues.bounded
#print axioms HeunSpectralTrees.Finite.High.EndValues.bounded

#check HeunSpectralTrees.Finite.High.field_bound
#print HeunSpectralTrees.Finite.High.field_bound
#print axioms HeunSpectralTrees.Finite.High.field_bound

#check HeunSpectralTrees.Finite.High.sector_turn
#print HeunSpectralTrees.Finite.High.sector_turn
#print axioms HeunSpectralTrees.Finite.High.sector_turn

#check HeunSpectralTrees.Finite.High.StripNonzero
#print HeunSpectralTrees.Finite.High.StripNonzero
#print axioms HeunSpectralTrees.Finite.High.StripNonzero

#check HeunSpectralTrees.Finite.High.SectorMap.nonzero
#print HeunSpectralTrees.Finite.High.SectorMap.nonzero
#print axioms HeunSpectralTrees.Finite.High.SectorMap.nonzero

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_iff
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_iff
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_iff

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_on
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_on
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_on

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_eta
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_eta
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_eta

#check HeunSpectralTrees.LowContact.Motion.Broken.next_weight
#print HeunSpectralTrees.LowContact.Motion.Broken.next_weight
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.next_weight

#check HeunSpectralTrees.LowContact.Motion.Broken.weight_left
#print HeunSpectralTrees.LowContact.Motion.Broken.weight_left
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.weight_left

#check HeunSpectralTrees.LowContact.Motion.Broken.weight_right
#print HeunSpectralTrees.LowContact.Motion.Broken.weight_right
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.weight_right

#check HeunSpectralTrees.Geometry.orbit_const_mul
#print HeunSpectralTrees.Geometry.orbit_const_mul
#print axioms HeunSpectralTrees.Geometry.orbit_const_mul

#check HeunSpectralTrees.Geometry.power_dilation
#print HeunSpectralTrees.Geometry.power_dilation
#print axioms HeunSpectralTrees.Geometry.power_dilation

#check HeunSpectralTrees.Geometry.log_dilation
#print HeunSpectralTrees.Geometry.log_dilation
#print axioms HeunSpectralTrees.Geometry.log_dilation

#check HeunSpectralTrees.Geometry.inner_polar_limit
#print HeunSpectralTrees.Geometry.inner_polar_limit
#print axioms HeunSpectralTrees.Geometry.inner_polar_limit

#check HeunSpectralTrees.Geometry.inner_start_joint
#print HeunSpectralTrees.Geometry.inner_start_joint
#print axioms HeunSpectralTrees.Geometry.inner_start_joint

#check HeunSpectralTrees.Geometry.slit_of_unit
#print HeunSpectralTrees.Geometry.slit_of_unit
#print axioms HeunSpectralTrees.Geometry.slit_of_unit

#check HeunSpectralTrees.Geometry.inner_start_slit
#print HeunSpectralTrees.Geometry.inner_start_slit
#print axioms HeunSpectralTrees.Geometry.inner_start_slit

#check HeunSpectralTrees.Periods.constant_log_shift
#print HeunSpectralTrees.Periods.constant_log_shift
#print axioms HeunSpectralTrees.Periods.constant_log_shift

#check HeunSpectralTrees.Periods.action_from_sample
#print HeunSpectralTrees.Periods.action_from_sample
#print axioms HeunSpectralTrees.Periods.action_from_sample

#check HeunSpectralTrees.Transfer.RegularMark
#print HeunSpectralTrees.Transfer.RegularMark
#print axioms HeunSpectralTrees.Transfer.RegularMark

#check HeunSpectralTrees.Transfer.Chart
#print HeunSpectralTrees.Transfer.Chart
#print axioms HeunSpectralTrees.Transfer.Chart

#check HeunSpectralTrees.Transfer.FirstVariation
#print HeunSpectralTrees.Transfer.FirstVariation
#print axioms HeunSpectralTrees.Transfer.FirstVariation

#check HeunSpectralTrees.Transfer.chart_of_selected
#print HeunSpectralTrees.Transfer.chart_of_selected
#print axioms HeunSpectralTrees.Transfer.chart_of_selected

#check HeunSpectralTrees.Transfer.local_chart
#print HeunSpectralTrees.Transfer.local_chart
#print axioms HeunSpectralTrees.Transfer.local_chart

#check HeunSpectralTrees.Energy.bounded_on_ray
#print HeunSpectralTrees.Energy.bounded_on_ray
#print axioms HeunSpectralTrees.Energy.bounded_on_ray

#check HeunSpectralTrees.Energy.tangent_integrable
#print HeunSpectralTrees.Energy.tangent_integrable
#print axioms HeunSpectralTrees.Energy.tangent_integrable

#check HeunSpectralTrees.Energy.turnFilter
#print HeunSpectralTrees.Energy.turnFilter
#print axioms HeunSpectralTrees.Energy.turnFilter

#check HeunSpectralTrees.Energy.all_angles
#print HeunSpectralTrees.Energy.all_angles
#print axioms HeunSpectralTrees.Energy.all_angles

#check HeunSpectralTrees.Energy.angle_path
#print HeunSpectralTrees.Energy.angle_path
#print axioms HeunSpectralTrees.Energy.angle_path

#check HeunSpectralTrees.Energy.uniform_tip
#print HeunSpectralTrees.Energy.uniform_tip
#print axioms HeunSpectralTrees.Energy.uniform_tip

#check HeunSpectralTrees.Energy.uniform_end
#print HeunSpectralTrees.Energy.uniform_end
#print axioms HeunSpectralTrees.Energy.uniform_end

#check HeunSpectralTrees.Energy.angularFrame
#print HeunSpectralTrees.Energy.angularFrame
#print axioms HeunSpectralTrees.Energy.angularFrame

#check HeunSpectralTrees.Energy.EndFrame
#print HeunSpectralTrees.Energy.EndFrame
#print axioms HeunSpectralTrees.Energy.EndFrame

#check HeunSpectralTrees.Energy.endFrame_of_gauge
#print HeunSpectralTrees.Energy.endFrame_of_gauge
#print axioms HeunSpectralTrees.Energy.endFrame_of_gauge

#check HeunSpectralTrees.Energy.transition
#print HeunSpectralTrees.Energy.transition
#print axioms HeunSpectralTrees.Energy.transition

#check HeunSpectralTrees.Energy.transition_support
#print HeunSpectralTrees.Energy.transition_support
#print axioms HeunSpectralTrees.Energy.transition_support

#check HeunSpectralTrees.Energy.transition_disk
#print HeunSpectralTrees.Energy.transition_disk
#print axioms HeunSpectralTrees.Energy.transition_disk

#check HeunSpectralTrees.Energy.small_annuli
#print HeunSpectralTrees.Energy.small_annuli
#print axioms HeunSpectralTrees.Energy.small_annuli

#check HeunSpectralTrees.Energy.large_annuli
#print HeunSpectralTrees.Energy.large_annuli
#print axioms HeunSpectralTrees.Energy.large_annuli

#check HeunSpectralTrees.Selection.full_tie
#print HeunSpectralTrees.Selection.full_tie
#print axioms HeunSpectralTrees.Selection.full_tie

#check HeunSpectralTrees.Selection.ApexChart
#print HeunSpectralTrees.Selection.ApexChart
#print axioms HeunSpectralTrees.Selection.ApexChart

#check HeunSpectralTrees.Selection.apex_chart
#print HeunSpectralTrees.Selection.apex_chart
#print axioms HeunSpectralTrees.Selection.apex_chart

#check HeunSpectralTrees.Selection.ApexChart.along
#print HeunSpectralTrees.Selection.ApexChart.along
#print axioms HeunSpectralTrees.Selection.ApexChart.along

#check HeunSpectralTrees.Selection.arcParam
#print HeunSpectralTrees.Selection.arcParam
#print axioms HeunSpectralTrees.Selection.arcParam

#check HeunSpectralTrees.Selection.arcParam_spec
#print HeunSpectralTrees.Selection.arcParam_spec
#print axioms HeunSpectralTrees.Selection.arcParam_spec

#check HeunSpectralTrees.Selection.arcParam_phase
#print HeunSpectralTrees.Selection.arcParam_phase
#print axioms HeunSpectralTrees.Selection.arcParam_phase

#check HeunSpectralTrees.Selection.arcParam_gap
#print HeunSpectralTrees.Selection.arcParam_gap
#print axioms HeunSpectralTrees.Selection.arcParam_gap

#check HeunSpectralTrees.Selection.exteriorMap_derivative
#print HeunSpectralTrees.Selection.exteriorMap_derivative
#print axioms HeunSpectralTrees.Selection.exteriorMap_derivative

#check HeunSpectralTrees.Selection.CylinderChart
#print HeunSpectralTrees.Selection.CylinderChart
#print axioms HeunSpectralTrees.Selection.CylinderChart

#check HeunSpectralTrees.Selection.cylinder_chart
#print HeunSpectralTrees.Selection.cylinder_chart
#print axioms HeunSpectralTrees.Selection.cylinder_chart

#check HeunSpectralTrees.Selection.SectorDevelopment.map_deriv
#print HeunSpectralTrees.Selection.SectorDevelopment.map_deriv
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.map_deriv

#check HeunSpectralTrees.Selection.flatImage
#print HeunSpectralTrees.Selection.flatImage
#print axioms HeunSpectralTrees.Selection.flatImage

#check HeunSpectralTrees.Selection.flatImage.nonzero
#print HeunSpectralTrees.Selection.flatImage.nonzero
#print axioms HeunSpectralTrees.Selection.flatImage.nonzero

#check HeunSpectralTrees.Selection.SectorDevelopment.map_constant
#print HeunSpectralTrees.Selection.SectorDevelopment.map_constant
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.map_constant

#check HeunSpectralTrees.Selection.centre_scaling
#print HeunSpectralTrees.Selection.centre_scaling
#print axioms HeunSpectralTrees.Selection.centre_scaling

#check HeunSpectralTrees.Selection.projective_rank
#print HeunSpectralTrees.Selection.projective_rank
#print axioms HeunSpectralTrees.Selection.projective_rank

#check HeunSpectralTrees.Finite.High.seamValues
#print HeunSpectralTrees.Finite.High.seamValues
#print axioms HeunSpectralTrees.Finite.High.seamValues

#check HeunSpectralTrees.Finite.High.InteriorLimit
#print HeunSpectralTrees.Finite.High.InteriorLimit
#print axioms HeunSpectralTrees.Finite.High.InteriorLimit

#check HeunSpectralTrees.Finite.High.StripData
#print HeunSpectralTrees.Finite.High.StripData
#print axioms HeunSpectralTrees.Finite.High.StripData

#check HeunSpectralTrees.Finite.High.StripData.charts
#print HeunSpectralTrees.Finite.High.StripData.charts
#print axioms HeunSpectralTrees.Finite.High.StripData.charts

#check HeunSpectralTrees.Finite.High.lengthSectors
#print HeunSpectralTrees.Finite.High.lengthSectors
#print axioms HeunSpectralTrees.Finite.High.lengthSectors

#check HeunSpectralTrees.Finite.High.high_of_strips
#print HeunSpectralTrees.Finite.High.high_of_strips
#print axioms HeunSpectralTrees.Finite.High.high_of_strips

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_left
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_left
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_left

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_right
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_right
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_right

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_swap
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_swap
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_swap

#check HeunSpectralTrees.Geometry.SolvesDilation
#print HeunSpectralTrees.Geometry.SolvesDilation
#print axioms HeunSpectralTrees.Geometry.SolvesDilation

#check HeunSpectralTrees.Geometry.SolvesDilation.add
#print HeunSpectralTrees.Geometry.SolvesDilation.add
#print axioms HeunSpectralTrees.Geometry.SolvesDilation.add

#check HeunSpectralTrees.Geometry.SolvesDilation.const_mul
#print HeunSpectralTrees.Geometry.SolvesDilation.const_mul
#print axioms HeunSpectralTrees.Geometry.SolvesDilation.const_mul

#check HeunSpectralTrees.Geometry.mean_vertical
#print HeunSpectralTrees.Geometry.mean_vertical
#print axioms HeunSpectralTrees.Geometry.mean_vertical

#check HeunSpectralTrees.Geometry.solve_vertical
#print HeunSpectralTrees.Geometry.solve_vertical
#print axioms HeunSpectralTrees.Geometry.solve_vertical

#check HeunSpectralTrees.Geometry.inner_open_window
#print HeunSpectralTrees.Geometry.inner_open_window
#print axioms HeunSpectralTrees.Geometry.inner_open_window

#check HeunSpectralTrees.Geometry.inner_window
#print HeunSpectralTrees.Geometry.inner_window
#print axioms HeunSpectralTrees.Geometry.inner_window

#check HeunSpectralTrees.Geometry.IsShortestRay.root_trial_power
#print HeunSpectralTrees.Geometry.IsShortestRay.root_trial_power
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.root_trial_power

#check HeunSpectralTrees.Periods.IntegralBranch
#print HeunSpectralTrees.Periods.IntegralBranch
#print axioms HeunSpectralTrees.Periods.IntegralBranch

#check HeunSpectralTrees.Periods.integral_branch
#print HeunSpectralTrees.Periods.integral_branch
#print axioms HeunSpectralTrees.Periods.integral_branch

#check HeunSpectralTrees.Transfer.chart_onto
#print HeunSpectralTrees.Transfer.chart_onto
#print axioms HeunSpectralTrees.Transfer.chart_onto

#check HeunSpectralTrees.Energy.centered_leading
#print HeunSpectralTrees.Energy.centered_leading
#print axioms HeunSpectralTrees.Energy.centered_leading

#check HeunSpectralTrees.Energy.end_decay
#print HeunSpectralTrees.Energy.end_decay
#print axioms HeunSpectralTrees.Energy.end_decay

#check HeunSpectralTrees.Energy.end_frame
#print HeunSpectralTrees.Energy.end_frame
#print axioms HeunSpectralTrees.Energy.end_frame

#check HeunSpectralTrees.Energy.Passage
#print HeunSpectralTrees.Energy.Passage
#print axioms HeunSpectralTrees.Energy.Passage

#check HeunSpectralTrees.Energy.point_representation
#print HeunSpectralTrees.Energy.point_representation
#print axioms HeunSpectralTrees.Energy.point_representation

#check HeunSpectralTrees.Energy.passage_tip
#print HeunSpectralTrees.Energy.passage_tip
#print axioms HeunSpectralTrees.Energy.passage_tip

#check HeunSpectralTrees.Energy.passage_end
#print HeunSpectralTrees.Energy.passage_end
#print axioms HeunSpectralTrees.Energy.passage_end

#check HeunSpectralTrees.Energy.frameFactor
#print HeunSpectralTrees.Energy.frameFactor
#print axioms HeunSpectralTrees.Energy.frameFactor

#check HeunSpectralTrees.Energy.Passage.frame_limit
#print HeunSpectralTrees.Energy.Passage.frame_limit
#print axioms HeunSpectralTrees.Energy.Passage.frame_limit

#check HeunSpectralTrees.Energy.vanishes
#print HeunSpectralTrees.Energy.vanishes
#print axioms HeunSpectralTrees.Energy.vanishes

#check HeunSpectralTrees.Energy.vanishes.add
#print HeunSpectralTrees.Energy.vanishes.add
#print axioms HeunSpectralTrees.Energy.vanishes.add

#check HeunSpectralTrees.Energy.vanishes.neg
#print HeunSpectralTrees.Energy.vanishes.neg
#print axioms HeunSpectralTrees.Energy.vanishes.neg

#check HeunSpectralTrees.Energy.vanishes.congr
#print HeunSpectralTrees.Energy.vanishes.congr
#print axioms HeunSpectralTrees.Energy.vanishes.congr

#check HeunSpectralTrees.Energy.boundedTest
#print HeunSpectralTrees.Energy.boundedTest
#print axioms HeunSpectralTrees.Energy.boundedTest

#check HeunSpectralTrees.Energy.boundedTest.mul
#print HeunSpectralTrees.Energy.boundedTest.mul
#print axioms HeunSpectralTrees.Energy.boundedTest.mul

#check HeunSpectralTrees.Energy.energyCut
#print HeunSpectralTrees.Energy.energyCut
#print axioms HeunSpectralTrees.Energy.energyCut

#check HeunSpectralTrees.Energy.energyCut.bounded
#print HeunSpectralTrees.Energy.energyCut.bounded
#print axioms HeunSpectralTrees.Energy.energyCut.bounded

#check HeunSpectralTrees.Energy.energyCut.mul
#print HeunSpectralTrees.Energy.energyCut.mul
#print axioms HeunSpectralTrees.Energy.energyCut.mul

#check HeunSpectralTrees.Energy.energyCut.compl
#print HeunSpectralTrees.Energy.energyCut.compl
#print axioms HeunSpectralTrees.Energy.energyCut.compl

#check HeunSpectralTrees.Energy.tip_decay
#print HeunSpectralTrees.Energy.tip_decay
#print axioms HeunSpectralTrees.Energy.tip_decay

#check HeunSpectralTrees.Energy.tip_frame
#print HeunSpectralTrees.Energy.tip_frame
#print axioms HeunSpectralTrees.Energy.tip_frame

#check HeunSpectralTrees.Selection.ApexChart.direction
#print HeunSpectralTrees.Selection.ApexChart.direction
#print axioms HeunSpectralTrees.Selection.ApexChart.direction

#check HeunSpectralTrees.Selection.ApexChart.line
#print HeunSpectralTrees.Selection.ApexChart.line
#print axioms HeunSpectralTrees.Selection.ApexChart.line

#check HeunSpectralTrees.Selection.SectorDevelopment.trace_tendsto
#print HeunSpectralTrees.Selection.SectorDevelopment.trace_tendsto
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.trace_tendsto

#check HeunSpectralTrees.Selection.SectorDevelopment.map_boundary
#print HeunSpectralTrees.Selection.SectorDevelopment.map_boundary
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.map_boundary

#check HeunSpectralTrees.Selection.seamWidth
#print HeunSpectralTrees.Selection.seamWidth
#print axioms HeunSpectralTrees.Selection.seamWidth

#check HeunSpectralTrees.Selection.AdjacentPair.width
#print HeunSpectralTrees.Selection.AdjacentPair.width
#print axioms HeunSpectralTrees.Selection.AdjacentPair.width

#check HeunSpectralTrees.Selection.AdjacentPair.width_iff
#print HeunSpectralTrees.Selection.AdjacentPair.width_iff
#print axioms HeunSpectralTrees.Selection.AdjacentPair.width_iff

#check HeunSpectralTrees.Selection.rayEnds
#print HeunSpectralTrees.Selection.rayEnds
#print axioms HeunSpectralTrees.Selection.rayEnds

#check HeunSpectralTrees.Selection.markedRoots
#print HeunSpectralTrees.Selection.markedRoots
#print axioms HeunSpectralTrees.Selection.markedRoots

#check HeunSpectralTrees.Selection.normalizedTies
#print HeunSpectralTrees.Selection.normalizedTies
#print axioms HeunSpectralTrees.Selection.normalizedTies

#check HeunSpectralTrees.Selection.scale_shortest
#print HeunSpectralTrees.Selection.scale_shortest
#print axioms HeunSpectralTrees.Selection.scale_shortest

#check HeunSpectralTrees.Selection.rayEnds_nonzero
#print HeunSpectralTrees.Selection.rayEnds_nonzero
#print axioms HeunSpectralTrees.Selection.rayEnds_nonzero

#check HeunSpectralTrees.Selection.mark_scale
#print HeunSpectralTrees.Selection.mark_scale
#print axioms HeunSpectralTrees.Selection.mark_scale

#check HeunSpectralTrees.Selection.normalize_tie
#print HeunSpectralTrees.Selection.normalize_tie
#print axioms HeunSpectralTrees.Selection.normalize_tie

#check HeunSpectralTrees.Finite.High.angularIntegral
#print HeunSpectralTrees.Finite.High.angularIntegral
#print axioms HeunSpectralTrees.Finite.High.angularIntegral

#check HeunSpectralTrees.Finite.High.SectorMap.angular_integral
#print HeunSpectralTrees.Finite.High.SectorMap.angular_integral
#print axioms HeunSpectralTrees.Finite.High.SectorMap.angular_integral

#check HeunSpectralTrees.Finite.High.stripAverage
#print HeunSpectralTrees.Finite.High.stripAverage
#print axioms HeunSpectralTrees.Finite.High.stripAverage

#check HeunSpectralTrees.Finite.High.StripData.average_next
#print HeunSpectralTrees.Finite.High.StripData.average_next
#print axioms HeunSpectralTrees.Finite.High.StripData.average_next

#check HeunSpectralTrees.Finite.High.StripData.average
#print HeunSpectralTrees.Finite.High.StripData.average
#print axioms HeunSpectralTrees.Finite.High.StripData.average

#check HeunSpectralTrees.Finite.High.Radii.coordinate
#print HeunSpectralTrees.Finite.High.Radii.coordinate
#print axioms HeunSpectralTrees.Finite.High.Radii.coordinate

#check HeunSpectralTrees.Finite.High.Radii.dcoordinate
#print HeunSpectralTrees.Finite.High.Radii.dcoordinate
#print axioms HeunSpectralTrees.Finite.High.Radii.dcoordinate

#check HeunSpectralTrees.Finite.High.Radii.dcoordinate_clock
#print HeunSpectralTrees.Finite.High.Radii.dcoordinate_clock
#print axioms HeunSpectralTrees.Finite.High.Radii.dcoordinate_clock

#check HeunSpectralTrees.Finite.High.Radii.pullback
#print HeunSpectralTrees.Finite.High.Radii.pullback
#print axioms HeunSpectralTrees.Finite.High.Radii.pullback

#check HeunSpectralTrees.Finite.High.Radii.cauchy_pullback
#print HeunSpectralTrees.Finite.High.Radii.cauchy_pullback
#print axioms HeunSpectralTrees.Finite.High.Radii.cauchy_pullback

#check HeunSpectralTrees.Finite.Low.Prescribed
#print HeunSpectralTrees.Finite.Low.Prescribed
#print axioms HeunSpectralTrees.Finite.Low.Prescribed

#check HeunSpectralTrees.Finite.Low.Primary
#print HeunSpectralTrees.Finite.Low.Primary
#print axioms HeunSpectralTrees.Finite.Low.Primary

#check HeunSpectralTrees.Finite.Low.ContactAt
#print HeunSpectralTrees.Finite.Low.ContactAt
#print axioms HeunSpectralTrees.Finite.Low.ContactAt

#check HeunSpectralTrees.Finite.Low.Branch
#print HeunSpectralTrees.Finite.Low.Branch
#print axioms HeunSpectralTrees.Finite.Low.Branch

#check HeunSpectralTrees.Finite.Low.PathData
#print HeunSpectralTrees.Finite.Low.PathData
#print axioms HeunSpectralTrees.Finite.Low.PathData

#check HeunSpectralTrees.Finite.Low.PathData.pos
#print HeunSpectralTrees.Finite.Low.PathData.pos
#print axioms HeunSpectralTrees.Finite.Low.PathData.pos

#check HeunSpectralTrees.Finite.Low.PathData.index
#print HeunSpectralTrees.Finite.Low.PathData.index
#print axioms HeunSpectralTrees.Finite.Low.PathData.index

#check HeunSpectralTrees.Finite.Low.PathData.prescribed
#print HeunSpectralTrees.Finite.Low.PathData.prescribed
#print axioms HeunSpectralTrees.Finite.Low.PathData.prescribed

#check HeunSpectralTrees.Finite.Low.PathData.sorted
#print HeunSpectralTrees.Finite.Low.PathData.sorted
#print axioms HeunSpectralTrees.Finite.Low.PathData.sorted

#check HeunSpectralTrees.Finite.Low.PathData.start_primary
#print HeunSpectralTrees.Finite.Low.PathData.start_primary
#print axioms HeunSpectralTrees.Finite.Low.PathData.start_primary

#check HeunSpectralTrees.Finite.Low.PathData.propagate
#print HeunSpectralTrees.Finite.Low.PathData.propagate
#print axioms HeunSpectralTrees.Finite.Low.PathData.propagate

#check HeunSpectralTrees.LowContact.Motion.Broken.regular_good
#print HeunSpectralTrees.LowContact.Motion.Broken.regular_good
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.regular_good

#check HeunSpectralTrees.LowContact.Motion.Broken.regular_zero
#print HeunSpectralTrees.LowContact.Motion.Broken.regular_zero
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.regular_zero

#check HeunSpectralTrees.LowContact.Motion.Broken.tip_zero
#print HeunSpectralTrees.LowContact.Motion.Broken.tip_zero
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.tip_zero

#check HeunSpectralTrees.LowContact.Motion.Broken.tip_norm
#print HeunSpectralTrees.LowContact.Motion.Broken.tip_norm
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.tip_norm

#check HeunSpectralTrees.LowContact.Motion.Broken.tip_add
#print HeunSpectralTrees.LowContact.Motion.Broken.tip_add
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.tip_add

#check HeunSpectralTrees.LowContact.Motion.Broken.initial_phase
#print HeunSpectralTrees.LowContact.Motion.Broken.initial_phase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.initial_phase

#check HeunSpectralTrees.Geometry.verticalMain
#print HeunSpectralTrees.Geometry.verticalMain
#print axioms HeunSpectralTrees.Geometry.verticalMain

#check HeunSpectralTrees.Geometry.verticalResidue
#print HeunSpectralTrees.Geometry.verticalResidue
#print axioms HeunSpectralTrees.Geometry.verticalResidue

#check HeunSpectralTrees.Geometry.vertical_solution
#print HeunSpectralTrees.Geometry.vertical_solution
#print axioms HeunSpectralTrees.Geometry.vertical_solution

#check HeunSpectralTrees.Geometry.verticalMain_analytic
#print HeunSpectralTrees.Geometry.verticalMain_analytic
#print axioms HeunSpectralTrees.Geometry.verticalMain_analytic

#check HeunSpectralTrees.Geometry.verticalResidue_analytic
#print HeunSpectralTrees.Geometry.verticalResidue_analytic
#print axioms HeunSpectralTrees.Geometry.verticalResidue_analytic

#check HeunSpectralTrees.Geometry.annularPoint
#print HeunSpectralTrees.Geometry.annularPoint
#print axioms HeunSpectralTrees.Geometry.annularPoint

#check HeunSpectralTrees.Geometry.annularValue
#print HeunSpectralTrees.Geometry.annularValue
#print axioms HeunSpectralTrees.Geometry.annularValue

#check HeunSpectralTrees.Geometry.annularResidue
#print HeunSpectralTrees.Geometry.annularResidue
#print axioms HeunSpectralTrees.Geometry.annularResidue

#check HeunSpectralTrees.Geometry.annularPoint_add
#print HeunSpectralTrees.Geometry.annularPoint_add
#print axioms HeunSpectralTrees.Geometry.annularPoint_add

#check HeunSpectralTrees.Geometry.annularPoint_zero
#print HeunSpectralTrees.Geometry.annularPoint_zero
#print axioms HeunSpectralTrees.Geometry.annularPoint_zero

#check HeunSpectralTrees.Geometry.annularValue_add
#print HeunSpectralTrees.Geometry.annularValue_add
#print axioms HeunSpectralTrees.Geometry.annularValue_add

#check HeunSpectralTrees.Geometry.annularResidue_add
#print HeunSpectralTrees.Geometry.annularResidue_add
#print axioms HeunSpectralTrees.Geometry.annularResidue_add

#check HeunSpectralTrees.Geometry.annularValue_deriv
#print HeunSpectralTrees.Geometry.annularValue_deriv
#print axioms HeunSpectralTrees.Geometry.annularValue_deriv

#check HeunSpectralTrees.Geometry.annularResidue_deriv
#print HeunSpectralTrees.Geometry.annularResidue_deriv
#print axioms HeunSpectralTrees.Geometry.annularResidue_deriv

#check HeunSpectralTrees.Periods.integral_variation
#print HeunSpectralTrees.Periods.integral_variation
#print axioms HeunSpectralTrees.Periods.integral_variation

#check HeunSpectralTrees.Periods.two_integral_branches
#print HeunSpectralTrees.Periods.two_integral_branches
#print axioms HeunSpectralTrees.Periods.two_integral_branches

#check HeunSpectralTrees.Energy.Adjacent
#print HeunSpectralTrees.Energy.Adjacent
#print axioms HeunSpectralTrees.Energy.Adjacent

#check HeunSpectralTrees.Energy.Adjacent.transfer
#print HeunSpectralTrees.Energy.Adjacent.transfer
#print axioms HeunSpectralTrees.Energy.Adjacent.transfer

#check HeunSpectralTrees.Energy.Adjacent.stable
#print HeunSpectralTrees.Energy.Adjacent.stable
#print axioms HeunSpectralTrees.Energy.Adjacent.stable

#check HeunSpectralTrees.Energy.Adjacent.empty
#print HeunSpectralTrees.Energy.Adjacent.empty
#print axioms HeunSpectralTrees.Energy.Adjacent.empty

#check HeunSpectralTrees.Energy.Adjacent.arc
#print HeunSpectralTrees.Energy.Adjacent.arc
#print axioms HeunSpectralTrees.Energy.Adjacent.arc

#check HeunSpectralTrees.Energy.multiplier_regular
#print HeunSpectralTrees.Energy.multiplier_regular
#print axioms HeunSpectralTrees.Energy.multiplier_regular

#check HeunSpectralTrees.Energy.tip_cut
#print HeunSpectralTrees.Energy.tip_cut
#print axioms HeunSpectralTrees.Energy.tip_cut

#check HeunSpectralTrees.Energy.distant_cut
#print HeunSpectralTrees.Energy.distant_cut
#print axioms HeunSpectralTrees.Energy.distant_cut

#check HeunSpectralTrees.Energy.root_cut
#print HeunSpectralTrees.Energy.root_cut
#print axioms HeunSpectralTrees.Energy.root_cut

#check HeunSpectralTrees.Selection.horizontalBand
#print HeunSpectralTrees.Selection.horizontalBand
#print axioms HeunSpectralTrees.Selection.horizontalBand

#check HeunSpectralTrees.Selection.onLine
#print HeunSpectralTrees.Selection.onLine
#print axioms HeunSpectralTrees.Selection.onLine

#check HeunSpectralTrees.Selection.onLine_parts
#print HeunSpectralTrees.Selection.onLine_parts
#print axioms HeunSpectralTrees.Selection.onLine_parts

#check HeunSpectralTrees.Selection.onLine_derivative
#print HeunSpectralTrees.Selection.onLine_derivative
#print axioms HeunSpectralTrees.Selection.onLine_derivative

#check HeunSpectralTrees.Selection.onLine_velocity
#print HeunSpectralTrees.Selection.onLine_velocity
#print axioms HeunSpectralTrees.Selection.onLine_velocity

#check HeunSpectralTrees.Selection.band_open
#print HeunSpectralTrees.Selection.band_open
#print axioms HeunSpectralTrees.Selection.band_open

#check HeunSpectralTrees.Selection.band_connected
#print HeunSpectralTrees.Selection.band_connected
#print axioms HeunSpectralTrees.Selection.band_connected

#check HeunSpectralTrees.Selection.band_nonempty
#print HeunSpectralTrees.Selection.band_nonempty
#print axioms HeunSpectralTrees.Selection.band_nonempty

#check HeunSpectralTrees.Selection.band_closure
#print HeunSpectralTrees.Selection.band_closure
#print axioms HeunSpectralTrees.Selection.band_closure

#check HeunSpectralTrees.Selection.rightEnd
#print HeunSpectralTrees.Selection.rightEnd
#print axioms HeunSpectralTrees.Selection.rightEnd

#check HeunSpectralTrees.Selection.endParameter
#print HeunSpectralTrees.Selection.endParameter
#print axioms HeunSpectralTrees.Selection.endParameter

#check HeunSpectralTrees.Selection.cylinderInverse
#print HeunSpectralTrees.Selection.cylinderInverse
#print axioms HeunSpectralTrees.Selection.cylinderInverse

#check HeunSpectralTrees.Selection.endParameter_limit
#print HeunSpectralTrees.Selection.endParameter_limit
#print axioms HeunSpectralTrees.Selection.endParameter_limit

#check HeunSpectralTrees.Selection.endParameter_nonzero
#print HeunSpectralTrees.Selection.endParameter_nonzero
#print axioms HeunSpectralTrees.Selection.endParameter_nonzero

#check HeunSpectralTrees.Selection.CylinderChart.flat
#print HeunSpectralTrees.Selection.CylinderChart.flat
#print axioms HeunSpectralTrees.Selection.CylinderChart.flat

#check HeunSpectralTrees.Selection.tipRadius
#print HeunSpectralTrees.Selection.tipRadius
#print axioms HeunSpectralTrees.Selection.tipRadius

#check HeunSpectralTrees.Selection.SectorDevelopment.radius_continuous
#print HeunSpectralTrees.Selection.SectorDevelopment.radius_continuous
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.radius_continuous

#check HeunSpectralTrees.Selection.SectorDevelopment.radius_zero
#print HeunSpectralTrees.Selection.SectorDevelopment.radius_zero
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.radius_zero

#check HeunSpectralTrees.Selection.SectorDevelopment.radius_eq
#print HeunSpectralTrees.Selection.SectorDevelopment.radius_eq
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.radius_eq

#check HeunSpectralTrees.Selection.wins
#print HeunSpectralTrees.Selection.wins
#print axioms HeunSpectralTrees.Selection.wins

#check HeunSpectralTrees.Selection.wins_best
#print HeunSpectralTrees.Selection.wins_best
#print axioms HeunSpectralTrees.Selection.wins_best

#check HeunSpectralTrees.Selection.marked_actions
#print HeunSpectralTrees.Selection.marked_actions
#print axioms HeunSpectralTrees.Selection.marked_actions

#check HeunSpectralTrees.Selection.coefficients_closed
#print HeunSpectralTrees.Selection.coefficients_closed
#print axioms HeunSpectralTrees.Selection.coefficients_closed

#check HeunSpectralTrees.Selection.permute_polynomial
#print HeunSpectralTrees.Selection.permute_polynomial
#print axioms HeunSpectralTrees.Selection.permute_polynomial

#check HeunSpectralTrees.Selection.permute_coeffs
#print HeunSpectralTrees.Selection.permute_coeffs
#print axioms HeunSpectralTrees.Selection.permute_coeffs

#check HeunSpectralTrees.Selection.permute_mark
#print HeunSpectralTrees.Selection.permute_mark
#print axioms HeunSpectralTrees.Selection.permute_mark

#check HeunSpectralTrees.Selection.permutation_of_coeffs
#print HeunSpectralTrees.Selection.permutation_of_coeffs
#print axioms HeunSpectralTrees.Selection.permutation_of_coeffs

#check HeunSpectralTrees.Selection.markedPart
#print HeunSpectralTrees.Selection.markedPart
#print axioms HeunSpectralTrees.Selection.markedPart

#check HeunSpectralTrees.Selection.markedLimit
#print HeunSpectralTrees.Selection.markedLimit
#print axioms HeunSpectralTrees.Selection.markedLimit

#check HeunSpectralTrees.Selection.markedLimit_closed
#print HeunSpectralTrees.Selection.markedLimit_closed
#print axioms HeunSpectralTrees.Selection.markedLimit_closed

#check HeunSpectralTrees.Selection.markedLimit_iff
#print HeunSpectralTrees.Selection.markedLimit_iff
#print axioms HeunSpectralTrees.Selection.markedLimit_iff

#check HeunSpectralTrees.Finite.High.Sectors.smooth_s
#print HeunSpectralTrees.Finite.High.Sectors.smooth_s
#print axioms HeunSpectralTrees.Finite.High.Sectors.smooth_s

#check HeunSpectralTrees.Finite.High.Sectors.smooth_ρ
#print HeunSpectralTrees.Finite.High.Sectors.smooth_ρ
#print axioms HeunSpectralTrees.Finite.High.Sectors.smooth_ρ

#check HeunSpectralTrees.Finite.High.Sectors.smooth_p
#print HeunSpectralTrees.Finite.High.Sectors.smooth_p
#print axioms HeunSpectralTrees.Finite.High.Sectors.smooth_p

#check HeunSpectralTrees.Finite.High.Radii.smooth_coordinate
#print HeunSpectralTrees.Finite.High.Radii.smooth_coordinate
#print axioms HeunSpectralTrees.Finite.High.Radii.smooth_coordinate

#check HeunSpectralTrees.Finite.High.smooth_lengths
#print HeunSpectralTrees.Finite.High.smooth_lengths
#print axioms HeunSpectralTrees.Finite.High.smooth_lengths

#check HeunSpectralTrees.Finite.High.smooth_cut
#print HeunSpectralTrees.Finite.High.smooth_cut
#print axioms HeunSpectralTrees.Finite.High.smooth_cut

#check HeunSpectralTrees.Finite.High.angleInv
#print HeunSpectralTrees.Finite.High.angleInv
#print axioms HeunSpectralTrees.Finite.High.angleInv

#check HeunSpectralTrees.Finite.High.smooth_angleInv
#print HeunSpectralTrees.Finite.High.smooth_angleInv
#print axioms HeunSpectralTrees.Finite.High.smooth_angleInv

#check HeunSpectralTrees.Finite.High.angleInv_theta
#print HeunSpectralTrees.Finite.High.angleInv_theta
#print axioms HeunSpectralTrees.Finite.High.angleInv_theta

#check HeunSpectralTrees.Finite.High.theta_angleInv
#print HeunSpectralTrees.Finite.High.theta_angleInv
#print axioms HeunSpectralTrees.Finite.High.theta_angleInv

#check HeunSpectralTrees.Finite.Low.Nearer
#print HeunSpectralTrees.Finite.Low.Nearer
#print axioms HeunSpectralTrees.Finite.Low.Nearer

#check HeunSpectralTrees.Finite.Low.nearer_case
#print HeunSpectralTrees.Finite.Low.nearer_case
#print axioms HeunSpectralTrees.Finite.Low.nearer_case

#check HeunSpectralTrees.Finite.Low.SingleContact
#print HeunSpectralTrees.Finite.Low.SingleContact
#print axioms HeunSpectralTrees.Finite.Low.SingleContact

#check HeunSpectralTrees.Finite.Low.Returns
#print HeunSpectralTrees.Finite.Low.Returns
#print axioms HeunSpectralTrees.Finite.Low.Returns

#check HeunSpectralTrees.Finite.Low.PathData.exchanged
#print HeunSpectralTrees.Finite.Low.PathData.exchanged
#print axioms HeunSpectralTrees.Finite.Low.PathData.exchanged

#check HeunSpectralTrees.Finite.Low.PathData.step_exchange
#print HeunSpectralTrees.Finite.Low.PathData.step_exchange
#print axioms HeunSpectralTrees.Finite.Low.PathData.step_exchange

#check HeunSpectralTrees.Finite.axisLength
#print HeunSpectralTrees.Finite.axisLength
#print axioms HeunSpectralTrees.Finite.axisLength

#check HeunSpectralTrees.Finite.sectorRadius
#print HeunSpectralTrees.Finite.sectorRadius
#print axioms HeunSpectralTrees.Finite.sectorRadius

#check HeunSpectralTrees.Finite.sectorTip
#print HeunSpectralTrees.Finite.sectorTip
#print axioms HeunSpectralTrees.Finite.sectorTip

#check HeunSpectralTrees.Finite.OpenHalf
#print HeunSpectralTrees.Finite.OpenHalf
#print axioms HeunSpectralTrees.Finite.OpenHalf

#check HeunSpectralTrees.Finite.OneSector
#print HeunSpectralTrees.Finite.OneSector
#print axioms HeunSpectralTrees.Finite.OneSector

#check HeunSpectralTrees.Finite.AdjacentCharts
#print HeunSpectralTrees.Finite.AdjacentCharts
#print axioms HeunSpectralTrees.Finite.AdjacentCharts

#check HeunSpectralTrees.WidthClosure.regular
#print HeunSpectralTrees.WidthClosure.regular
#print axioms HeunSpectralTrees.WidthClosure.regular

#check HeunSpectralTrees.WidthClosure.terminal_unit
#print HeunSpectralTrees.WidthClosure.terminal_unit
#print axioms HeunSpectralTrees.WidthClosure.terminal_unit

#check HeunSpectralTrees.WidthClosure.speed_domination
#print HeunSpectralTrees.WidthClosure.speed_domination
#print axioms HeunSpectralTrees.WidthClosure.speed_domination

#check HeunSpectralTrees.WidthClosure.speed_far
#print HeunSpectralTrees.WidthClosure.speed_far
#print axioms HeunSpectralTrees.WidthClosure.speed_far

#check HeunSpectralTrees.LowContact.Motion.Broken.regular_shift
#print HeunSpectralTrees.LowContact.Motion.Broken.regular_shift
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.regular_shift

#check HeunSpectralTrees.LowContact.Motion.Broken.kernel_shift
#print HeunSpectralTrees.LowContact.Motion.Broken.kernel_shift
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.kernel_shift

#check HeunSpectralTrees.LowContact.Motion.Broken.moment_rotation
#print HeunSpectralTrees.LowContact.Motion.Broken.moment_rotation
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.moment_rotation

#check HeunSpectralTrees.LowContact.Motion.Broken.straight_radius
#print HeunSpectralTrees.LowContact.Motion.Broken.straight_radius
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.straight_radius

#check HeunSpectralTrees.LowContact.Motion.Broken.real_velocity
#print HeunSpectralTrees.LowContact.Motion.Broken.real_velocity
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.real_velocity

#check HeunSpectralTrees.Geometry.annularForm
#print HeunSpectralTrees.Geometry.annularForm
#print axioms HeunSpectralTrees.Geometry.annularForm

#check HeunSpectralTrees.Geometry.annularForm_analytic
#print HeunSpectralTrees.Geometry.annularForm_analytic
#print axioms HeunSpectralTrees.Geometry.annularForm_analytic

#check HeunSpectralTrees.Geometry.solve_annular
#print HeunSpectralTrees.Geometry.solve_annular
#print axioms HeunSpectralTrees.Geometry.solve_annular

#check HeunSpectralTrees.Transfer.wins_open
#print HeunSpectralTrees.Transfer.wins_open
#print axioms HeunSpectralTrees.Transfer.wins_open

#check HeunSpectralTrees.Transfer.wins_frequent
#print HeunSpectralTrees.Transfer.wins_frequent
#print axioms HeunSpectralTrees.Transfer.wins_frequent

#check HeunSpectralTrees.Transfer.winner_identity
#print HeunSpectralTrees.Transfer.winner_identity
#print axioms HeunSpectralTrees.Transfer.winner_identity

#check HeunSpectralTrees.Transfer.fderiv_eq_of_exp
#print HeunSpectralTrees.Transfer.fderiv_eq_of_exp
#print axioms HeunSpectralTrees.Transfer.fderiv_eq_of_exp

#check HeunSpectralTrees.Energy.energyCut.prod
#print HeunSpectralTrees.Energy.energyCut.prod
#print axioms HeunSpectralTrees.Energy.energyCut.prod

#check HeunSpectralTrees.Energy.outer
#print HeunSpectralTrees.Energy.outer
#print axioms HeunSpectralTrees.Energy.outer

#check HeunSpectralTrees.Energy.innerRadius
#print HeunSpectralTrees.Energy.innerRadius
#print axioms HeunSpectralTrees.Energy.innerRadius

#check HeunSpectralTrees.Energy.outer_pos
#print HeunSpectralTrees.Energy.outer_pos
#print axioms HeunSpectralTrees.Energy.outer_pos

#check HeunSpectralTrees.Energy.inner_pos
#print HeunSpectralTrees.Energy.inner_pos
#print axioms HeunSpectralTrees.Energy.inner_pos

#check HeunSpectralTrees.Energy.outer_limit
#print HeunSpectralTrees.Energy.outer_limit
#print axioms HeunSpectralTrees.Energy.outer_limit

#check HeunSpectralTrees.Energy.inner_limit
#print HeunSpectralTrees.Energy.inner_limit
#print axioms HeunSpectralTrees.Energy.inner_limit

#check HeunSpectralTrees.Energy.exhaust
#print HeunSpectralTrees.Energy.exhaust
#print axioms HeunSpectralTrees.Energy.exhaust

#check HeunSpectralTrees.Energy.exhaust_compact
#print HeunSpectralTrees.Energy.exhaust_compact
#print axioms HeunSpectralTrees.Energy.exhaust_compact

#check HeunSpectralTrees.Energy.exhaust_regular
#print HeunSpectralTrees.Energy.exhaust_regular
#print axioms HeunSpectralTrees.Energy.exhaust_regular

#check HeunSpectralTrees.Energy.exhaust_plateau
#print HeunSpectralTrees.Energy.exhaust_plateau
#print axioms HeunSpectralTrees.Energy.exhaust_plateau

#check HeunSpectralTrees.Energy.exhaust_cut
#print HeunSpectralTrees.Energy.exhaust_cut
#print axioms HeunSpectralTrees.Energy.exhaust_cut

#check HeunSpectralTrees.Selection.AdjacentPair.far
#print HeunSpectralTrees.Selection.AdjacentPair.far
#print axioms HeunSpectralTrees.Selection.AdjacentPair.far

#check HeunSpectralTrees.Selection.endParameter_direction
#print HeunSpectralTrees.Selection.endParameter_direction
#print axioms HeunSpectralTrees.Selection.endParameter_direction

#check HeunSpectralTrees.Selection.AdjacentPair.far_maps
#print HeunSpectralTrees.Selection.AdjacentPair.far_maps
#print axioms HeunSpectralTrees.Selection.AdjacentPair.far_maps

#check HeunSpectralTrees.Selection.leftBand
#print HeunSpectralTrees.Selection.leftBand
#print axioms HeunSpectralTrees.Selection.leftBand

#check HeunSpectralTrees.Selection.leftBand_open
#print HeunSpectralTrees.Selection.leftBand_open
#print axioms HeunSpectralTrees.Selection.leftBand_open

#check HeunSpectralTrees.Selection.leftBand_connected
#print HeunSpectralTrees.Selection.leftBand_connected
#print axioms HeunSpectralTrees.Selection.leftBand_connected

#check HeunSpectralTrees.Selection.leftBand_closure
#print HeunSpectralTrees.Selection.leftBand_closure
#print axioms HeunSpectralTrees.Selection.leftBand_closure

#check HeunSpectralTrees.Selection.maps_component_of_meeting
#print HeunSpectralTrees.Selection.maps_component_of_meeting
#print axioms HeunSpectralTrees.Selection.maps_component_of_meeting

#check HeunSpectralTrees.Selection.winner_convex
#print HeunSpectralTrees.Selection.winner_convex
#print axioms HeunSpectralTrees.Selection.winner_convex

#check HeunSpectralTrees.Selection.winner_closure
#print HeunSpectralTrees.Selection.winner_closure
#print axioms HeunSpectralTrees.Selection.winner_closure

#check HeunSpectralTrees.Selection.winner_chamber
#print HeunSpectralTrees.Selection.winner_chamber
#print axioms HeunSpectralTrees.Selection.winner_chamber

#check HeunSpectralTrees.Finite.Fan
#print HeunSpectralTrees.Finite.Fan
#print axioms HeunSpectralTrees.Finite.Fan

#check HeunSpectralTrees.Finite.pairAt
#print HeunSpectralTrees.Finite.pairAt
#print axioms HeunSpectralTrees.Finite.pairAt

#check HeunSpectralTrees.Finite.widths
#print HeunSpectralTrees.Finite.widths
#print axioms HeunSpectralTrees.Finite.widths

#check HeunSpectralTrees.Finite.step
#print HeunSpectralTrees.Finite.step
#print axioms HeunSpectralTrees.Finite.step

#check HeunSpectralTrees.Finite.detour
#print HeunSpectralTrees.Finite.detour
#print axioms HeunSpectralTrees.Finite.detour

#check HeunSpectralTrees.Finite.departure_step
#print HeunSpectralTrees.Finite.departure_step
#print axioms HeunSpectralTrees.Finite.departure_step

#check HeunSpectralTrees.Finite.detour_phase
#print HeunSpectralTrees.Finite.detour_phase
#print axioms HeunSpectralTrees.Finite.detour_phase

#check HeunSpectralTrees.Finite.Fan.pos
#print HeunSpectralTrees.Finite.Fan.pos
#print axioms HeunSpectralTrees.Finite.Fan.pos

#check HeunSpectralTrees.Finite.Fan.arc
#print HeunSpectralTrees.Finite.Fan.arc
#print axioms HeunSpectralTrees.Finite.Fan.arc

#check HeunSpectralTrees.Finite.Fan.lifts
#print HeunSpectralTrees.Finite.Fan.lifts
#print axioms HeunSpectralTrees.Finite.Fan.lifts

#check HeunSpectralTrees.Finite.High.limitingAngle
#print HeunSpectralTrees.Finite.High.limitingAngle
#print axioms HeunSpectralTrees.Finite.High.limitingAngle

#check HeunSpectralTrees.Finite.High.apex_width
#print HeunSpectralTrees.Finite.High.apex_width
#print axioms HeunSpectralTrees.Finite.High.apex_width

#check HeunSpectralTrees.Finite.High.cylinder_width
#print HeunSpectralTrees.Finite.High.cylinder_width
#print axioms HeunSpectralTrees.Finite.High.cylinder_width

#check HeunSpectralTrees.Finite.High.phase_lip
#print HeunSpectralTrees.Finite.High.phase_lip
#print axioms HeunSpectralTrees.Finite.High.phase_lip

#check HeunSpectralTrees.Finite.High.angle_limit
#print HeunSpectralTrees.Finite.High.angle_limit
#print axioms HeunSpectralTrees.Finite.High.angle_limit

#check HeunSpectralTrees.Finite.High.interval_overlap
#print HeunSpectralTrees.Finite.High.interval_overlap
#print axioms HeunSpectralTrees.Finite.High.interval_overlap

#check HeunSpectralTrees.Finite.High.theta_interval
#print HeunSpectralTrees.Finite.High.theta_interval
#print axioms HeunSpectralTrees.Finite.High.theta_interval

#check HeunSpectralTrees.Finite.High.theta_range
#print HeunSpectralTrees.Finite.High.theta_range
#print axioms HeunSpectralTrees.Finite.High.theta_range

#check HeunSpectralTrees.Finite.High.theta_injective
#print HeunSpectralTrees.Finite.High.theta_injective
#print axioms HeunSpectralTrees.Finite.High.theta_injective

#check HeunSpectralTrees.Finite.High.theta_common
#print HeunSpectralTrees.Finite.High.theta_common
#print axioms HeunSpectralTrees.Finite.High.theta_common

#check HeunSpectralTrees.Finite.High.AnalyticStrips
#print HeunSpectralTrees.Finite.High.AnalyticStrips
#print axioms HeunSpectralTrees.Finite.High.AnalyticStrips

#check HeunSpectralTrees.Finite.High.AnalyticStrips.cauchy
#print HeunSpectralTrees.Finite.High.AnalyticStrips.cauchy
#print axioms HeunSpectralTrees.Finite.High.AnalyticStrips.cauchy

#check HeunSpectralTrees.Finite.High.Radii.band
#print HeunSpectralTrees.Finite.High.Radii.band
#print axioms HeunSpectralTrees.Finite.High.Radii.band

#check HeunSpectralTrees.Finite.High.Radii.closed_band
#print HeunSpectralTrees.Finite.High.Radii.closed_band
#print axioms HeunSpectralTrees.Finite.High.Radii.closed_band

#check HeunSpectralTrees.Finite.High.Radii.sectorValue
#print HeunSpectralTrees.Finite.High.Radii.sectorValue
#print axioms HeunSpectralTrees.Finite.High.Radii.sectorValue

#check HeunSpectralTrees.Finite.High.Radii.smooth_value
#print HeunSpectralTrees.Finite.High.Radii.smooth_value
#print axioms HeunSpectralTrees.Finite.High.Radii.smooth_value

#check HeunSpectralTrees.Finite.High.Radii.ChartValues
#print HeunSpectralTrees.Finite.High.Radii.ChartValues
#print axioms HeunSpectralTrees.Finite.High.Radii.ChartValues

#check HeunSpectralTrees.Finite.High.Radii.value_on_band
#print HeunSpectralTrees.Finite.High.Radii.value_on_band
#print axioms HeunSpectralTrees.Finite.High.Radii.value_on_band

#check HeunSpectralTrees.Finite.High.Radii.smooth_interior
#print HeunSpectralTrees.Finite.High.Radii.smooth_interior
#print axioms HeunSpectralTrees.Finite.High.Radii.smooth_interior

#check HeunSpectralTrees.Finite.Low.strict_lifts
#print HeunSpectralTrees.Finite.Low.strict_lifts
#print axioms HeunSpectralTrees.Finite.Low.strict_lifts

#check HeunSpectralTrees.Finite.Low.strict_apart
#print HeunSpectralTrees.Finite.Low.strict_apart
#print axioms HeunSpectralTrees.Finite.Low.strict_apart

#check HeunSpectralTrees.Finite.Low.contact_swapped
#print HeunSpectralTrees.Finite.Low.contact_swapped
#print axioms HeunSpectralTrees.Finite.Low.contact_swapped

#check HeunSpectralTrees.Finite.Low.PathData.next
#print HeunSpectralTrees.Finite.Low.PathData.next
#print axioms HeunSpectralTrees.Finite.Low.PathData.next

#check HeunSpectralTrees.Finite.Low.PathData.track
#print HeunSpectralTrees.Finite.Low.PathData.track
#print axioms HeunSpectralTrees.Finite.Low.PathData.track

#check HeunSpectralTrees.Finite.High.Strip.Models.exponent
#print HeunSpectralTrees.Finite.High.Strip.Models.exponent
#print axioms HeunSpectralTrees.Finite.High.Strip.Models.exponent

#check HeunSpectralTrees.Finite.High.Strip.Models.apex_bound
#print HeunSpectralTrees.Finite.High.Strip.Models.apex_bound
#print axioms HeunSpectralTrees.Finite.High.Strip.Models.apex_bound

#check HeunSpectralTrees.Finite.High.Strip.Models.far_bound
#print HeunSpectralTrees.Finite.High.Strip.Models.far_bound
#print axioms HeunSpectralTrees.Finite.High.Strip.Models.far_bound

#check HeunSpectralTrees.Finite.axisLength_pos
#print HeunSpectralTrees.Finite.axisLength_pos
#print axioms HeunSpectralTrees.Finite.axisLength_pos

#check HeunSpectralTrees.Finite.sectorRadius_pos
#print HeunSpectralTrees.Finite.sectorRadius_pos
#print axioms HeunSpectralTrees.Finite.sectorRadius_pos

#check HeunSpectralTrees.Finite.sector_height
#print HeunSpectralTrees.Finite.sector_height
#print axioms HeunSpectralTrees.Finite.sector_height

#check HeunSpectralTrees.Finite.sector_shape
#print HeunSpectralTrees.Finite.sector_shape
#print axioms HeunSpectralTrees.Finite.sector_shape

#check HeunSpectralTrees.Finite.sector_angle
#print HeunSpectralTrees.Finite.sector_angle
#print axioms HeunSpectralTrees.Finite.sector_angle

#check HeunSpectralTrees.Finite.sector_radius_eq
#print HeunSpectralTrees.Finite.sector_radius_eq
#print axioms HeunSpectralTrees.Finite.sector_radius_eq

#check HeunSpectralTrees.Finite.sector_height_half
#print HeunSpectralTrees.Finite.sector_height_half
#print axioms HeunSpectralTrees.Finite.sector_height_half

#check HeunSpectralTrees.Finite.OneSector.zero
#print HeunSpectralTrees.Finite.OneSector.zero
#print axioms HeunSpectralTrees.Finite.OneSector.zero

#check HeunSpectralTrees.WidthClosure.push_up
#print HeunSpectralTrees.WidthClosure.push_up
#print axioms HeunSpectralTrees.WidthClosure.push_up

#check HeunSpectralTrees.WidthClosure.push_down
#print HeunSpectralTrees.WidthClosure.push_down
#print axioms HeunSpectralTrees.WidthClosure.push_down

#check HeunSpectralTrees.WidthClosure.stay_in_open
#print HeunSpectralTrees.WidthClosure.stay_in_open
#print axioms HeunSpectralTrees.WidthClosure.stay_in_open

#check HeunSpectralTrees.WidthClosure.one_exception
#print HeunSpectralTrees.WidthClosure.one_exception
#print axioms HeunSpectralTrees.WidthClosure.one_exception

#check HeunSpectralTrees.WidthClosure.near_roots
#print HeunSpectralTrees.WidthClosure.near_roots
#print axioms HeunSpectralTrees.WidthClosure.near_roots

#check HeunSpectralTrees.WidthClosure.bounded_roots
#print HeunSpectralTrees.WidthClosure.bounded_roots
#print axioms HeunSpectralTrees.WidthClosure.bounded_roots

#check HeunSpectralTrees.WidthClosure.height_zero
#print HeunSpectralTrees.WidthClosure.height_zero
#print axioms HeunSpectralTrees.WidthClosure.height_zero

#check HeunSpectralTrees.WidthClosure.normalized_bound
#print HeunSpectralTrees.WidthClosure.normalized_bound
#print axioms HeunSpectralTrees.WidthClosure.normalized_bound

#check HeunSpectralTrees.WidthClosure.last_exit
#print HeunSpectralTrees.WidthClosure.last_exit
#print axioms HeunSpectralTrees.WidthClosure.last_exit

#check HeunSpectralTrees.WidthClosure.growth_bound
#print HeunSpectralTrees.WidthClosure.growth_bound
#print axioms HeunSpectralTrees.WidthClosure.growth_bound

#check HeunSpectralTrees.WidthClosure.uniform_growth
#print HeunSpectralTrees.WidthClosure.uniform_growth
#print axioms HeunSpectralTrees.WidthClosure.uniform_growth

#check HeunSpectralTrees.LowContact.Motion.Broken.required_phase
#print HeunSpectralTrees.LowContact.Motion.Broken.required_phase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.required_phase

#check HeunSpectralTrees.LowContact.Motion.Broken.rayBase_ratio
#print HeunSpectralTrees.LowContact.Motion.Broken.rayBase_ratio
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.rayBase_ratio

#check HeunSpectralTrees.LowContact.Motion.Broken.normalized_required
#print HeunSpectralTrees.LowContact.Motion.Broken.normalized_required
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.normalized_required

#check HeunSpectralTrees.LowContact.Motion.Broken.first_lift_ne
#print HeunSpectralTrees.LowContact.Motion.Broken.first_lift_ne
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.first_lift_ne

#check HeunSpectralTrees.LowContact.Motion.Broken.first_cont
#print HeunSpectralTrees.LowContact.Motion.Broken.first_cont
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.first_cont

#check HeunSpectralTrees.LowContact.Motion.Broken.straight_scalar
#print HeunSpectralTrees.LowContact.Motion.Broken.straight_scalar
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.straight_scalar

#check HeunSpectralTrees.Geometry.power_main_along_positive
#print HeunSpectralTrees.Geometry.power_main_along_positive
#print axioms HeunSpectralTrees.Geometry.power_main_along_positive

#check HeunSpectralTrees.Geometry.NormalizedAnnulus
#print HeunSpectralTrees.Geometry.NormalizedAnnulus
#print axioms HeunSpectralTrees.Geometry.NormalizedAnnulus

#check HeunSpectralTrees.Geometry.normalized_annulus
#print HeunSpectralTrees.Geometry.normalized_annulus
#print axioms HeunSpectralTrees.Geometry.normalized_annulus

#check HeunSpectralTrees.Geometry.annular_overlap_connected
#print HeunSpectralTrees.Geometry.annular_overlap_connected
#print axioms HeunSpectralTrees.Geometry.annular_overlap_connected

#check HeunSpectralTrees.Geometry.annular_point_inner
#print HeunSpectralTrees.Geometry.annular_point_inner
#print axioms HeunSpectralTrees.Geometry.annular_point_inner

#check HeunSpectralTrees.Geometry.annular_inner_deriv
#print HeunSpectralTrees.Geometry.annular_inner_deriv
#print axioms HeunSpectralTrees.Geometry.annular_inner_deriv

#check HeunSpectralTrees.Transfer.chart_variation
#print HeunSpectralTrees.Transfer.chart_variation
#print axioms HeunSpectralTrees.Transfer.chart_variation

#check HeunSpectralTrees.Energy.massDensity
#print HeunSpectralTrees.Energy.massDensity
#print axioms HeunSpectralTrees.Energy.massDensity

#check HeunSpectralTrees.Energy.massDensity_eq
#print HeunSpectralTrees.Energy.massDensity_eq
#print axioms HeunSpectralTrees.Energy.massDensity_eq

#check HeunSpectralTrees.Energy.massDensity_nonneg
#print HeunSpectralTrees.Energy.massDensity_nonneg
#print axioms HeunSpectralTrees.Energy.massDensity_nonneg

#check HeunSpectralTrees.Energy.massDensity_pos
#print HeunSpectralTrees.Energy.massDensity_pos
#print axioms HeunSpectralTrees.Energy.massDensity_pos

#check HeunSpectralTrees.Energy.massDensity_integrable
#print HeunSpectralTrees.Energy.massDensity_integrable
#print axioms HeunSpectralTrees.Energy.massDensity_integrable

#check HeunSpectralTrees.Energy.positive_mass
#print HeunSpectralTrees.Energy.positive_mass
#print axioms HeunSpectralTrees.Energy.positive_mass

#check HeunSpectralTrees.Selection.edgeHeight
#print HeunSpectralTrees.Selection.edgeHeight
#print axioms HeunSpectralTrees.Selection.edgeHeight

#check HeunSpectralTrees.Selection.edgeHeight_mem
#print HeunSpectralTrees.Selection.edgeHeight_mem
#print axioms HeunSpectralTrees.Selection.edgeHeight_mem

#check HeunSpectralTrees.Selection.endParameter_line
#print HeunSpectralTrees.Selection.endParameter_line
#print axioms HeunSpectralTrees.Selection.endParameter_line

#check HeunSpectralTrees.Selection.AdjacentPair.outer_edge
#print HeunSpectralTrees.Selection.AdjacentPair.outer_edge
#print axioms HeunSpectralTrees.Selection.AdjacentPair.outer_edge

#check HeunSpectralTrees.Selection.AdjacentPair.outer_band
#print HeunSpectralTrees.Selection.AdjacentPair.outer_band
#print axioms HeunSpectralTrees.Selection.AdjacentPair.outer_band

#check HeunSpectralTrees.Selection.normalize_near
#print HeunSpectralTrees.Selection.normalize_near
#print axioms HeunSpectralTrees.Selection.normalize_near

#check HeunSpectralTrees.Selection.normalized_adjacent
#print HeunSpectralTrees.Selection.normalized_adjacent
#print axioms HeunSpectralTrees.Selection.normalized_adjacent

#check HeunSpectralTrees.Selection.component_at_tie
#print HeunSpectralTrees.Selection.component_at_tie
#print axioms HeunSpectralTrees.Selection.component_at_tie

#check HeunSpectralTrees.Finite.High.Radii.closed_turn
#print HeunSpectralTrees.Finite.High.Radii.closed_turn
#print axioms HeunSpectralTrees.Finite.High.Radii.closed_turn

#check HeunSpectralTrees.Finite.High.Radii.compact_band
#print HeunSpectralTrees.Finite.High.Radii.compact_band
#print axioms HeunSpectralTrees.Finite.High.Radii.compact_band

#check HeunSpectralTrees.Finite.High.rateScale
#print HeunSpectralTrees.Finite.High.rateScale
#print axioms HeunSpectralTrees.Finite.High.rateScale

#check HeunSpectralTrees.Finite.High.rateScale_ne
#print HeunSpectralTrees.Finite.High.rateScale_ne
#print axioms HeunSpectralTrees.Finite.High.rateScale_ne

#check HeunSpectralTrees.Finite.High.rateScale_formula
#print HeunSpectralTrees.Finite.High.rateScale_formula
#print axioms HeunSpectralTrees.Finite.High.rateScale_formula

#check HeunSpectralTrees.Finite.High.rateScale_bot
#print HeunSpectralTrees.Finite.High.rateScale_bot
#print axioms HeunSpectralTrees.Finite.High.rateScale_bot

#check HeunSpectralTrees.Finite.High.rateScale_top
#print HeunSpectralTrees.Finite.High.rateScale_top
#print axioms HeunSpectralTrees.Finite.High.rateScale_top

#check HeunSpectralTrees.Finite.High.Radii.coordinate_bot
#print HeunSpectralTrees.Finite.High.Radii.coordinate_bot
#print axioms HeunSpectralTrees.Finite.High.Radii.coordinate_bot

#check HeunSpectralTrees.Finite.High.Radii.coordinate_top
#print HeunSpectralTrees.Finite.High.Radii.coordinate_top
#print axioms HeunSpectralTrees.Finite.High.Radii.coordinate_top

#check HeunSpectralTrees.Finite.High.Radii.cylinder_lengths
#print HeunSpectralTrees.Finite.High.Radii.cylinder_lengths
#print axioms HeunSpectralTrees.Finite.High.Radii.cylinder_lengths

#check HeunSpectralTrees.Finite.Low.Five.Label
#print HeunSpectralTrees.Finite.Low.Five.Label
#print axioms HeunSpectralTrees.Finite.Low.Five.Label

#check HeunSpectralTrees.Finite.Low.Five.ListOfLogs
#print HeunSpectralTrees.Finite.Low.Five.ListOfLogs
#print axioms HeunSpectralTrees.Finite.Low.Five.ListOfLogs

#check HeunSpectralTrees.Finite.Low.Five.index
#print HeunSpectralTrees.Finite.Low.Five.index
#print axioms HeunSpectralTrees.Finite.Low.Five.index

#check HeunSpectralTrees.Finite.Low.Five.edge
#print HeunSpectralTrees.Finite.Low.Five.edge
#print axioms HeunSpectralTrees.Finite.Low.Five.edge

#check HeunSpectralTrees.Finite.Low.Five.width
#print HeunSpectralTrees.Finite.Low.Five.width
#print axioms HeunSpectralTrees.Finite.Low.Five.width

#check HeunSpectralTrees.Finite.Low.Five.limitSum
#print HeunSpectralTrees.Finite.Low.Five.limitSum
#print axioms HeunSpectralTrees.Finite.Low.Five.limitSum

#check HeunSpectralTrees.Finite.Low.Five.project
#print HeunSpectralTrees.Finite.Low.Five.project
#print axioms HeunSpectralTrees.Finite.Low.Five.project

#check HeunSpectralTrees.Finite.Low.Five.edge_two
#print HeunSpectralTrees.Finite.Low.Five.edge_two
#print axioms HeunSpectralTrees.Finite.Low.Five.edge_two

#check HeunSpectralTrees.Finite.Low.Five.width_two
#print HeunSpectralTrees.Finite.Low.Five.width_two
#print axioms HeunSpectralTrees.Finite.Low.Five.width_two

#check HeunSpectralTrees.Finite.Low.Five.index_eq
#print HeunSpectralTrees.Finite.Low.Five.index_eq
#print axioms HeunSpectralTrees.Finite.Low.Five.index_eq

#check HeunSpectralTrees.Finite.Low.Five.width_cont
#print HeunSpectralTrees.Finite.Low.Five.width_cont
#print axioms HeunSpectralTrees.Finite.Low.Five.width_cont

#check HeunSpectralTrees.Finite.Low.Five.limitSum_cont
#print HeunSpectralTrees.Finite.Low.Five.limitSum_cont
#print axioms HeunSpectralTrees.Finite.Low.Five.limitSum_cont

#check HeunSpectralTrees.Finite.Low.Five.project_cont
#print HeunSpectralTrees.Finite.Low.Five.project_cont
#print axioms HeunSpectralTrees.Finite.Low.Five.project_cont

#check HeunSpectralTrees.Finite.Low.Five.project_tie
#print HeunSpectralTrees.Finite.Low.Five.project_tie
#print axioms HeunSpectralTrees.Finite.Low.Five.project_tie

#check HeunSpectralTrees.Finite.Low.Five.nearer_iff
#print HeunSpectralTrees.Finite.Low.Five.nearer_iff
#print axioms HeunSpectralTrees.Finite.Low.Five.nearer_iff

#check HeunSpectralTrees.Finite.Low.Five.old_good
#print HeunSpectralTrees.Finite.Low.Five.old_good
#print axioms HeunSpectralTrees.Finite.Low.Five.old_good

#check HeunSpectralTrees.Finite.Low.Five.nearer_of_weak
#print HeunSpectralTrees.Finite.Low.Five.nearer_of_weak
#print axioms HeunSpectralTrees.Finite.Low.Five.nearer_of_weak

#check HeunSpectralTrees.Finite.Model.closed_iff
#print HeunSpectralTrees.Finite.Model.closed_iff
#print axioms HeunSpectralTrees.Finite.Model.closed_iff

#check HeunSpectralTrees.Finite.Model.drop_real
#print HeunSpectralTrees.Finite.Model.drop_real
#print axioms HeunSpectralTrees.Finite.Model.drop_real

#check HeunSpectralTrees.Finite.Model.side_convex
#print HeunSpectralTrees.Finite.Model.side_convex
#print axioms HeunSpectralTrees.Finite.Model.side_convex

#check HeunSpectralTrees.Finite.Model.base_iff
#print HeunSpectralTrees.Finite.Model.base_iff
#print axioms HeunSpectralTrees.Finite.Model.base_iff

#check HeunSpectralTrees.Finite.Model.pos_im
#print HeunSpectralTrees.Finite.Model.pos_im
#print axioms HeunSpectralTrees.Finite.Model.pos_im

#check HeunSpectralTrees.Finite.Model.upper_iff
#print HeunSpectralTrees.Finite.Model.upper_iff
#print axioms HeunSpectralTrees.Finite.Model.upper_iff

#check HeunSpectralTrees.Finite.Model.closed_upper_iff
#print HeunSpectralTrees.Finite.Model.closed_upper_iff
#print axioms HeunSpectralTrees.Finite.Model.closed_upper_iff

#check HeunSpectralTrees.Finite.Fan.adjacent
#print HeunSpectralTrees.Finite.Fan.adjacent
#print axioms HeunSpectralTrees.Finite.Fan.adjacent

#check HeunSpectralTrees.Finite.Fan.widths_pos
#print HeunSpectralTrees.Finite.Fan.widths_pos
#print axioms HeunSpectralTrees.Finite.Fan.widths_pos

#check HeunSpectralTrees.Finite.Fan.total_widths
#print HeunSpectralTrees.Finite.Fan.total_widths
#print axioms HeunSpectralTrees.Finite.Fan.total_widths

#check HeunSpectralTrees.Finite.power_direction
#print HeunSpectralTrees.Finite.power_direction
#print axioms HeunSpectralTrees.Finite.power_direction

#check HeunSpectralTrees.Finite.segment_direction
#print HeunSpectralTrees.Finite.segment_direction
#print axioms HeunSpectralTrees.Finite.segment_direction

#check HeunSpectralTrees.Finite.OpenHalf.segment
#print HeunSpectralTrees.Finite.OpenHalf.segment
#print axioms HeunSpectralTrees.Finite.OpenHalf.segment

#check HeunSpectralTrees.Finite.OpenHalf.far
#print HeunSpectralTrees.Finite.OpenHalf.far
#print axioms HeunSpectralTrees.Finite.OpenHalf.far

#check HeunSpectralTrees.Finite.OpenHalf.plane
#print HeunSpectralTrees.Finite.OpenHalf.plane
#print axioms HeunSpectralTrees.Finite.OpenHalf.plane

#check HeunSpectralTrees.Finite.neighborhood
#print HeunSpectralTrees.Finite.neighborhood
#print axioms HeunSpectralTrees.Finite.neighborhood

#check HeunSpectralTrees.Finite.neighborhood_open
#print HeunSpectralTrees.Finite.neighborhood_open
#print axioms HeunSpectralTrees.Finite.neighborhood_open

#check HeunSpectralTrees.Finite.neighborhood_real
#print HeunSpectralTrees.Finite.neighborhood_real
#print axioms HeunSpectralTrees.Finite.neighborhood_real

#check HeunSpectralTrees.Finite.W_real
#print HeunSpectralTrees.Finite.W_real
#print axioms HeunSpectralTrees.Finite.W_real

#check HeunSpectralTrees.Finite.analytic_base
#print HeunSpectralTrees.Finite.analytic_base
#print axioms HeunSpectralTrees.Finite.analytic_base

#check HeunSpectralTrees.Finite.closure_constraints
#print HeunSpectralTrees.Finite.closure_constraints
#print axioms HeunSpectralTrees.Finite.closure_constraints

#check HeunSpectralTrees.Finite.closure_conj
#print HeunSpectralTrees.Finite.closure_conj
#print axioms HeunSpectralTrees.Finite.closure_conj

#check HeunSpectralTrees.Finite.OneSector.agree
#print HeunSpectralTrees.Finite.OneSector.agree
#print axioms HeunSpectralTrees.Finite.OneSector.agree

#check HeunSpectralTrees.WidthClosure.speed_near
#print HeunSpectralTrees.WidthClosure.speed_near
#print axioms HeunSpectralTrees.WidthClosure.speed_near

#check HeunSpectralTrees.WidthClosure.reverse_growth
#print HeunSpectralTrees.WidthClosure.reverse_growth
#print axioms HeunSpectralTrees.WidthClosure.reverse_growth

#check HeunSpectralTrees.WidthClosure.recipProd
#print HeunSpectralTrees.WidthClosure.recipProd
#print axioms HeunSpectralTrees.WidthClosure.recipProd

#check HeunSpectralTrees.WidthClosure.recipGrad
#print HeunSpectralTrees.WidthClosure.recipGrad
#print axioms HeunSpectralTrees.WidthClosure.recipGrad

#check HeunSpectralTrees.WidthClosure.residual
#print HeunSpectralTrees.WidthClosure.residual
#print axioms HeunSpectralTrees.WidthClosure.residual

#check HeunSpectralTrees.WidthClosure.recipProd_eq
#print HeunSpectralTrees.WidthClosure.recipProd_eq
#print axioms HeunSpectralTrees.WidthClosure.recipProd_eq

#check HeunSpectralTrees.WidthClosure.recipGrad_eq
#print HeunSpectralTrees.WidthClosure.recipGrad_eq
#print axioms HeunSpectralTrees.WidthClosure.recipGrad_eq

#check HeunSpectralTrees.WidthClosure.exceptional_prod
#print HeunSpectralTrees.WidthClosure.exceptional_prod
#print axioms HeunSpectralTrees.WidthClosure.exceptional_prod

#check HeunSpectralTrees.WidthClosure.residual_zero
#print HeunSpectralTrees.WidthClosure.residual_zero
#print axioms HeunSpectralTrees.WidthClosure.residual_zero

#check HeunSpectralTrees.WidthClosure.continuous_prod
#print HeunSpectralTrees.WidthClosure.continuous_prod
#print axioms HeunSpectralTrees.WidthClosure.continuous_prod

#check HeunSpectralTrees.WidthClosure.continuous_residual
#print HeunSpectralTrees.WidthClosure.continuous_residual
#print axioms HeunSpectralTrees.WidthClosure.continuous_residual

#check HeunSpectralTrees.LowContact.Motion.Broken.straight_moments
#print HeunSpectralTrees.LowContact.Motion.Broken.straight_moments
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.straight_moments

#check HeunSpectralTrees.LowContact.Motion.Broken.two_step
#print HeunSpectralTrees.LowContact.Motion.Broken.two_step
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.two_step

#check HeunSpectralTrees.LowContact.Motion.Broken.single_three
#print HeunSpectralTrees.LowContact.Motion.Broken.single_three
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.single_three

#check HeunSpectralTrees.Geometry.movingDefect
#print HeunSpectralTrees.Geometry.movingDefect
#print axioms HeunSpectralTrees.Geometry.movingDefect

#check HeunSpectralTrees.Geometry.movingResidue
#print HeunSpectralTrees.Geometry.movingResidue
#print axioms HeunSpectralTrees.Geometry.movingResidue

#check HeunSpectralTrees.Geometry.annular_overlap_constant
#print HeunSpectralTrees.Geometry.annular_overlap_constant
#print axioms HeunSpectralTrees.Geometry.annular_overlap_constant

#check HeunSpectralTrees.Geometry.annular_join
#print HeunSpectralTrees.Geometry.annular_join
#print axioms HeunSpectralTrees.Geometry.annular_join

#check HeunSpectralTrees.Energy.flux
#print HeunSpectralTrees.Energy.flux
#print axioms HeunSpectralTrees.Energy.flux

#check HeunSpectralTrees.Energy.flux_limit
#print HeunSpectralTrees.Energy.flux_limit
#print axioms HeunSpectralTrees.Energy.flux_limit

#check HeunSpectralTrees.Energy.energy_limit
#print HeunSpectralTrees.Energy.energy_limit
#print axioms HeunSpectralTrees.Energy.energy_limit

#check HeunSpectralTrees.Energy.energy_positive
#print HeunSpectralTrees.Energy.energy_positive
#print axioms HeunSpectralTrees.Energy.energy_positive

#check HeunSpectralTrees.Selection.apexGap
#print HeunSpectralTrees.Selection.apexGap
#print axioms HeunSpectralTrees.Selection.apexGap

#check HeunSpectralTrees.Selection.flatGap
#print HeunSpectralTrees.Selection.flatGap
#print axioms HeunSpectralTrees.Selection.flatGap

#check HeunSpectralTrees.Selection.stretch
#print HeunSpectralTrees.Selection.stretch
#print axioms HeunSpectralTrees.Selection.stretch

#check HeunSpectralTrees.Selection.apexGap_mem
#print HeunSpectralTrees.Selection.apexGap_mem
#print axioms HeunSpectralTrees.Selection.apexGap_mem

#check HeunSpectralTrees.Selection.stretch_pos
#print HeunSpectralTrees.Selection.stretch_pos
#print axioms HeunSpectralTrees.Selection.stretch_pos

#check HeunSpectralTrees.Selection.stretch_gap
#print HeunSpectralTrees.Selection.stretch_gap
#print axioms HeunSpectralTrees.Selection.stretch_gap

#check HeunSpectralTrees.Selection.stretch_full
#print HeunSpectralTrees.Selection.stretch_full
#print axioms HeunSpectralTrees.Selection.stretch_full

#check HeunSpectralTrees.Selection.ApexLines
#print HeunSpectralTrees.Selection.ApexLines
#print axioms HeunSpectralTrees.Selection.ApexLines

#check HeunSpectralTrees.Selection.AdjacentPair.apex_lines
#print HeunSpectralTrees.Selection.AdjacentPair.apex_lines
#print axioms HeunSpectralTrees.Selection.AdjacentPair.apex_lines

#check HeunSpectralTrees.Selection.unroll
#print HeunSpectralTrees.Selection.unroll
#print axioms HeunSpectralTrees.Selection.unroll

#check HeunSpectralTrees.Selection.unroll_limit
#print HeunSpectralTrees.Selection.unroll_limit
#print axioms HeunSpectralTrees.Selection.unroll_limit

#check HeunSpectralTrees.Selection.unroll_right
#print HeunSpectralTrees.Selection.unroll_right
#print axioms HeunSpectralTrees.Selection.unroll_right

#check HeunSpectralTrees.Selection.AdjacentPair.end_cover
#print HeunSpectralTrees.Selection.AdjacentPair.end_cover
#print axioms HeunSpectralTrees.Selection.AdjacentPair.end_cover

#check HeunSpectralTrees.Selection.SeamFormula
#print HeunSpectralTrees.Selection.SeamFormula
#print axioms HeunSpectralTrees.Selection.SeamFormula

#check HeunSpectralTrees.Selection.AdjacentPair.outer_gap
#print HeunSpectralTrees.Selection.AdjacentPair.outer_gap
#print axioms HeunSpectralTrees.Selection.AdjacentPair.outer_gap

#check HeunSpectralTrees.Selection.component_part
#print HeunSpectralTrees.Selection.component_part
#print axioms HeunSpectralTrees.Selection.component_part

#check HeunSpectralTrees.Selection.simple_origin_connected
#print HeunSpectralTrees.Selection.simple_origin_connected
#print axioms HeunSpectralTrees.Selection.simple_origin_connected

#check HeunSpectralTrees.Finite.High.jet
#print HeunSpectralTrees.Finite.High.jet
#print axioms HeunSpectralTrees.Finite.High.jet

#check HeunSpectralTrees.Finite.High.SectorMap.angular
#print HeunSpectralTrees.Finite.High.SectorMap.angular
#print axioms HeunSpectralTrees.Finite.High.SectorMap.angular

#check HeunSpectralTrees.Finite.High.StripLimit
#print HeunSpectralTrees.Finite.High.StripLimit
#print axioms HeunSpectralTrees.Finite.High.StripLimit

#check HeunSpectralTrees.Finite.High.SectorMap.limit
#print HeunSpectralTrees.Finite.High.SectorMap.limit
#print axioms HeunSpectralTrees.Finite.High.SectorMap.limit

#check HeunSpectralTrees.Finite.High.Matched
#print HeunSpectralTrees.Finite.High.Matched
#print axioms HeunSpectralTrees.Finite.High.Matched

#check HeunSpectralTrees.Finite.High.Matched.overlap
#print HeunSpectralTrees.Finite.High.Matched.overlap
#print axioms HeunSpectralTrees.Finite.High.Matched.overlap

#check HeunSpectralTrees.Finite.High.Matched.glued
#print HeunSpectralTrees.Finite.High.Matched.glued
#print axioms HeunSpectralTrees.Finite.High.Matched.glued

#check HeunSpectralTrees.Finite.High.Radii.sector_map
#print HeunSpectralTrees.Finite.High.Radii.sector_map
#print axioms HeunSpectralTrees.Finite.High.Radii.sector_map

#check HeunSpectralTrees.Finite.Low.Five.Entry
#print HeunSpectralTrees.Finite.Low.Five.Entry
#print axioms HeunSpectralTrees.Finite.Low.Five.Entry

#check HeunSpectralTrees.Finite.Low.Five.Interior
#print HeunSpectralTrees.Finite.Low.Five.Interior
#print axioms HeunSpectralTrees.Finite.Low.Five.Interior

#check HeunSpectralTrees.Finite.Low.Five.boundary
#print HeunSpectralTrees.Finite.Low.Five.boundary
#print axioms HeunSpectralTrees.Finite.Low.Five.boundary

#check HeunSpectralTrees.Finite.Low.Five.returns_four
#print HeunSpectralTrees.Finite.Low.Five.returns_four
#print axioms HeunSpectralTrees.Finite.Low.Five.returns_four

#check HeunSpectralTrees.Finite.Fan.sector_open
#print HeunSpectralTrees.Finite.Fan.sector_open
#print axioms HeunSpectralTrees.Finite.Fan.sector_open

#check HeunSpectralTrees.Finite.Fan.unique_sector
#print HeunSpectralTrees.Finite.Fan.unique_sector
#print axioms HeunSpectralTrees.Finite.Fan.unique_sector

#check HeunSpectralTrees.Finite.Fan.sectors_disjoint
#print HeunSpectralTrees.Finite.Fan.sectors_disjoint
#print axioms HeunSpectralTrees.Finite.Fan.sectors_disjoint

#check HeunSpectralTrees.Finite.Fan.separate
#print HeunSpectralTrees.Finite.Fan.separate
#print axioms HeunSpectralTrees.Finite.Fan.separate

#check HeunSpectralTrees.Finite.Cycle
#print HeunSpectralTrees.Finite.Cycle
#print axioms HeunSpectralTrees.Finite.Cycle

#check HeunSpectralTrees.Finite.Fan.realize
#print HeunSpectralTrees.Finite.Fan.realize
#print axioms HeunSpectralTrees.Finite.Fan.realize

#check HeunSpectralTrees.Finite.lengths
#print HeunSpectralTrees.Finite.lengths
#print axioms HeunSpectralTrees.Finite.lengths

#check HeunSpectralTrees.Finite.radii
#print HeunSpectralTrees.Finite.radii
#print axioms HeunSpectralTrees.Finite.radii

#check HeunSpectralTrees.Finite.Fan.lengths_pos
#print HeunSpectralTrees.Finite.Fan.lengths_pos
#print axioms HeunSpectralTrees.Finite.Fan.lengths_pos

#check HeunSpectralTrees.Finite.Fan.total_height
#print HeunSpectralTrees.Finite.Fan.total_height
#print axioms HeunSpectralTrees.Finite.Fan.total_height

#check HeunSpectralTrees.Finite.Cycle.axis
#print HeunSpectralTrees.Finite.Cycle.axis
#print axioms HeunSpectralTrees.Finite.Cycle.axis

#check HeunSpectralTrees.Finite.Cycle.near
#print HeunSpectralTrees.Finite.Cycle.near
#print axioms HeunSpectralTrees.Finite.Cycle.near

#check HeunSpectralTrees.Finite.Cycle.junction
#print HeunSpectralTrees.Finite.Cycle.junction
#print axioms HeunSpectralTrees.Finite.Cycle.junction

#check HeunSpectralTrees.Finite.Cycle.near_real
#print HeunSpectralTrees.Finite.Cycle.near_real
#print axioms HeunSpectralTrees.Finite.Cycle.near_real

#check HeunSpectralTrees.Finite.Cycle.near_analytic
#print HeunSpectralTrees.Finite.Cycle.near_analytic
#print axioms HeunSpectralTrees.Finite.Cycle.near_analytic

#check HeunSpectralTrees.Finite.OpenHalf.ray
#print HeunSpectralTrees.Finite.OpenHalf.ray
#print axioms HeunSpectralTrees.Finite.OpenHalf.ray

#check HeunSpectralTrees.WidthClosure.missed_ball
#print HeunSpectralTrees.WidthClosure.missed_ball
#print axioms HeunSpectralTrees.WidthClosure.missed_ball

#check HeunSpectralTrees.WidthClosure.no_total_collapse
#print HeunSpectralTrees.WidthClosure.no_total_collapse
#print axioms HeunSpectralTrees.WidthClosure.no_total_collapse

#check HeunSpectralTrees.WidthClosure.drift
#print HeunSpectralTrees.WidthClosure.drift
#print axioms HeunSpectralTrees.WidthClosure.drift

#check HeunSpectralTrees.WidthClosure.ratio_product
#print HeunSpectralTrees.WidthClosure.ratio_product
#print axioms HeunSpectralTrees.WidthClosure.ratio_product

#check HeunSpectralTrees.WidthClosure.perturbed_ode
#print HeunSpectralTrees.WidthClosure.perturbed_ode
#print axioms HeunSpectralTrees.WidthClosure.perturbed_ode

#check HeunSpectralTrees.WidthClosure.residual_small
#print HeunSpectralTrees.WidthClosure.residual_small
#print axioms HeunSpectralTrees.WidthClosure.residual_small

#check HeunSpectralTrees.LowContact.Motion.Broken.cyclic_five
#print HeunSpectralTrees.LowContact.Motion.Broken.cyclic_five
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.cyclic_five

#check HeunSpectralTrees.LowContact.Motion.Broken.tied_bound
#print HeunSpectralTrees.LowContact.Motion.Broken.tied_bound
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.tied_bound

#check HeunSpectralTrees.LowContact.Motion.Broken.tie_outer
#print HeunSpectralTrees.LowContact.Motion.Broken.tie_outer
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.tie_outer

#check HeunSpectralTrees.Geometry.MatchedDefect
#print HeunSpectralTrees.Geometry.MatchedDefect
#print axioms HeunSpectralTrees.Geometry.MatchedDefect

#check HeunSpectralTrees.Geometry.NormalizedAnnulus.matched
#print HeunSpectralTrees.Geometry.NormalizedAnnulus.matched
#print axioms HeunSpectralTrees.Geometry.NormalizedAnnulus.matched

#check HeunSpectralTrees.Energy.trace_ftc
#print HeunSpectralTrees.Energy.trace_ftc
#print axioms HeunSpectralTrees.Energy.trace_ftc

#check HeunSpectralTrees.Selection.leftEnd
#print HeunSpectralTrees.Selection.leftEnd
#print axioms HeunSpectralTrees.Selection.leftEnd

#check HeunSpectralTrees.Selection.wedgeParameter
#print HeunSpectralTrees.Selection.wedgeParameter
#print axioms HeunSpectralTrees.Selection.wedgeParameter

#check HeunSpectralTrees.Selection.wedgeInverse
#print HeunSpectralTrees.Selection.wedgeInverse
#print axioms HeunSpectralTrees.Selection.wedgeInverse

#check HeunSpectralTrees.Selection.stretch_dual
#print HeunSpectralTrees.Selection.stretch_dual
#print axioms HeunSpectralTrees.Selection.stretch_dual

#check HeunSpectralTrees.Selection.wedgeParameter_nonzero
#print HeunSpectralTrees.Selection.wedgeParameter_nonzero
#print axioms HeunSpectralTrees.Selection.wedgeParameter_nonzero

#check HeunSpectralTrees.Selection.wedgeParameter_pow
#print HeunSpectralTrees.Selection.wedgeParameter_pow
#print axioms HeunSpectralTrees.Selection.wedgeParameter_pow

#check HeunSpectralTrees.Selection.wedgeParameter_deriv
#print HeunSpectralTrees.Selection.wedgeParameter_deriv
#print axioms HeunSpectralTrees.Selection.wedgeParameter_deriv

#check HeunSpectralTrees.Selection.wedgeParameter_line
#print HeunSpectralTrees.Selection.wedgeParameter_line
#print axioms HeunSpectralTrees.Selection.wedgeParameter_line

#check HeunSpectralTrees.Selection.wedgeParameter_limit
#print HeunSpectralTrees.Selection.wedgeParameter_limit
#print axioms HeunSpectralTrees.Selection.wedgeParameter_limit

#check HeunSpectralTrees.Selection.AdjacentPair.radius_escape
#print HeunSpectralTrees.Selection.AdjacentPair.radius_escape
#print axioms HeunSpectralTrees.Selection.AdjacentPair.radius_escape

#check HeunSpectralTrees.Selection.labelled_origin_mem
#print HeunSpectralTrees.Selection.labelled_origin_mem
#print axioms HeunSpectralTrees.Selection.labelled_origin_mem

#check HeunSpectralTrees.Selection.origin_segment
#print HeunSpectralTrees.Selection.origin_segment
#print axioms HeunSpectralTrees.Selection.origin_segment

#check HeunSpectralTrees.Selection.joint_connected_of_ties
#print HeunSpectralTrees.Selection.joint_connected_of_ties
#print axioms HeunSpectralTrees.Selection.joint_connected_of_ties

#check HeunSpectralTrees.Finite.High.Atlas
#print HeunSpectralTrees.Finite.High.Atlas
#print axioms HeunSpectralTrees.Finite.High.Atlas

#check HeunSpectralTrees.Finite.High.Atlas.data
#print HeunSpectralTrees.Finite.High.Atlas.data
#print axioms HeunSpectralTrees.Finite.High.Atlas.data

#check HeunSpectralTrees.Finite.High.stripSeams
#print HeunSpectralTrees.Finite.High.stripSeams
#print axioms HeunSpectralTrees.Finite.High.stripSeams

#check HeunSpectralTrees.Finite.High.high_of_atlas
#print HeunSpectralTrees.Finite.High.high_of_atlas
#print axioms HeunSpectralTrees.Finite.High.high_of_atlas

#check HeunSpectralTrees.Finite.High.RelativeEnd
#print HeunSpectralTrees.Finite.High.RelativeEnd
#print axioms HeunSpectralTrees.Finite.High.RelativeEnd

#check HeunSpectralTrees.Finite.High.spun
#print HeunSpectralTrees.Finite.High.spun
#print axioms HeunSpectralTrees.Finite.High.spun

#check HeunSpectralTrees.Finite.High.norm_spun
#print HeunSpectralTrees.Finite.High.norm_spun
#print axioms HeunSpectralTrees.Finite.High.norm_spun

#check HeunSpectralTrees.Finite.High.dist_spun
#print HeunSpectralTrees.Finite.High.dist_spun
#print axioms HeunSpectralTrees.Finite.High.dist_spun

#check HeunSpectralTrees.Finite.High.SectorMap.rotated_bound
#print HeunSpectralTrees.Finite.High.SectorMap.rotated_bound
#print axioms HeunSpectralTrees.Finite.High.SectorMap.rotated_bound

#check HeunSpectralTrees.Finite.High.SectorMap.spun_limit
#print HeunSpectralTrees.Finite.High.SectorMap.spun_limit
#print axioms HeunSpectralTrees.Finite.High.SectorMap.spun_limit

#check HeunSpectralTrees.Finite.Low.Five.view
#print HeunSpectralTrees.Finite.Low.Five.view
#print axioms HeunSpectralTrees.Finite.Low.Five.view

#check HeunSpectralTrees.Finite.Low.Five.site
#print HeunSpectralTrees.Finite.Low.Five.site
#print axioms HeunSpectralTrees.Finite.Low.Five.site

#check HeunSpectralTrees.Finite.Low.Five.view_true
#print HeunSpectralTrees.Finite.Low.Five.view_true
#print axioms HeunSpectralTrees.Finite.Low.Five.view_true

#check HeunSpectralTrees.Finite.Low.Five.view_false
#print HeunSpectralTrees.Finite.Low.Five.view_false
#print axioms HeunSpectralTrees.Finite.Low.Five.view_false

#check HeunSpectralTrees.Finite.Low.Five.view_real
#print HeunSpectralTrees.Finite.Low.Five.view_real
#print axioms HeunSpectralTrees.Finite.Low.Five.view_real

#check HeunSpectralTrees.Finite.Low.Five.step_site
#print HeunSpectralTrees.Finite.Low.Five.step_site
#print axioms HeunSpectralTrees.Finite.Low.Five.step_site

#check HeunSpectralTrees.Finite.Low.Five.site_ne
#print HeunSpectralTrees.Finite.Low.Five.site_ne
#print axioms HeunSpectralTrees.Finite.Low.Five.site_ne

#check HeunSpectralTrees.Finite.Low.Five.anchor
#print HeunSpectralTrees.Finite.Low.Five.anchor
#print axioms HeunSpectralTrees.Finite.Low.Five.anchor

#check HeunSpectralTrees.Finite.Low.Five.site_injective
#print HeunSpectralTrees.Finite.Low.Five.site_injective
#print axioms HeunSpectralTrees.Finite.Low.Five.site_injective

#check HeunSpectralTrees.Finite.Low.Five.site_project
#print HeunSpectralTrees.Finite.Low.Five.site_project
#print axioms HeunSpectralTrees.Finite.Low.Five.site_project

#check HeunSpectralTrees.Finite.Low.Five.exp_phase
#print HeunSpectralTrees.Finite.Low.Five.exp_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.exp_phase

#check HeunSpectralTrees.Finite.Low.Five.conjugate_phase
#print HeunSpectralTrees.Finite.Low.Five.conjugate_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.conjugate_phase

#check HeunSpectralTrees.Finite.Low.Five.gap_phase
#print HeunSpectralTrees.Finite.Low.Five.gap_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.gap_phase

#check HeunSpectralTrees.Finite.Low.Five.site_step
#print HeunSpectralTrees.Finite.Low.Five.site_step
#print axioms HeunSpectralTrees.Finite.Low.Five.site_step

#check HeunSpectralTrees.Finite.Cycle.sector_chain
#print HeunSpectralTrees.Finite.Cycle.sector_chain
#print axioms HeunSpectralTrees.Finite.Cycle.sector_chain

#check HeunSpectralTrees.Finite.Cycle.separated
#print HeunSpectralTrees.Finite.Cycle.separated
#print axioms HeunSpectralTrees.Finite.Cycle.separated

#check HeunSpectralTrees.Finite.Cycle.near_A
#print HeunSpectralTrees.Finite.Cycle.near_A
#print axioms HeunSpectralTrees.Finite.Cycle.near_A

#check HeunSpectralTrees.Finite.Cycle.near_B
#print HeunSpectralTrees.Finite.Cycle.near_B
#print axioms HeunSpectralTrees.Finite.Cycle.near_B

#check HeunSpectralTrees.Finite.Cycle.pairs
#print HeunSpectralTrees.Finite.Cycle.pairs
#print axioms HeunSpectralTrees.Finite.Cycle.pairs

#check HeunSpectralTrees.Finite.Cycle.avoid
#print HeunSpectralTrees.Finite.Cycle.avoid
#print axioms HeunSpectralTrees.Finite.Cycle.avoid

#check HeunSpectralTrees.Finite.OpenHalf.paths
#print HeunSpectralTrees.Finite.OpenHalf.paths
#print axioms HeunSpectralTrees.Finite.OpenHalf.paths

#check HeunSpectralTrees.Finite.OneSector.paths
#print HeunSpectralTrees.Finite.OneSector.paths
#print axioms HeunSpectralTrees.Finite.OneSector.paths

#check HeunSpectralTrees.WidthClosure.noncentral
#print HeunSpectralTrees.WidthClosure.noncentral
#print axioms HeunSpectralTrees.WidthClosure.noncentral

#check HeunSpectralTrees.WidthClosure.imag_power
#print HeunSpectralTrees.WidthClosure.imag_power
#print axioms HeunSpectralTrees.WidthClosure.imag_power

#check HeunSpectralTrees.WidthClosure.drift_im
#print HeunSpectralTrees.WidthClosure.drift_im
#print axioms HeunSpectralTrees.WidthClosure.drift_im

#check HeunSpectralTrees.WidthClosure.small_drift
#print HeunSpectralTrees.WidthClosure.small_drift
#print axioms HeunSpectralTrees.WidthClosure.small_drift

#check HeunSpectralTrees.WidthClosure.start_circle
#print HeunSpectralTrees.WidthClosure.start_circle
#print axioms HeunSpectralTrees.WidthClosure.start_circle

#check HeunSpectralTrees.LowContact.Motion.Broken.triple_same
#print HeunSpectralTrees.LowContact.Motion.Broken.triple_same
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.triple_same

#check HeunSpectralTrees.LowContact.Motion.Broken.triple_outside
#print HeunSpectralTrees.LowContact.Motion.Broken.triple_outside
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.triple_outside

#check HeunSpectralTrees.Geometry.AnnularDomain
#print HeunSpectralTrees.Geometry.AnnularDomain
#print axioms HeunSpectralTrees.Geometry.AnnularDomain

#check HeunSpectralTrees.Geometry.NormalizedAnnulus.domain
#print HeunSpectralTrees.Geometry.NormalizedAnnulus.domain
#print axioms HeunSpectralTrees.Geometry.NormalizedAnnulus.domain

#check HeunSpectralTrees.Geometry.MatchesInterior
#print HeunSpectralTrees.Geometry.MatchesInterior
#print axioms HeunSpectralTrees.Geometry.MatchesInterior

#check HeunSpectralTrees.Geometry.NormalizedAnnulus.match_interior
#print HeunSpectralTrees.Geometry.NormalizedAnnulus.match_interior
#print axioms HeunSpectralTrees.Geometry.NormalizedAnnulus.match_interior

#check HeunSpectralTrees.Energy.BankChart.normal
#print HeunSpectralTrees.Energy.BankChart.normal
#print axioms HeunSpectralTrees.Energy.BankChart.normal

#check HeunSpectralTrees.Energy.BankChart.trace_derivative
#print HeunSpectralTrees.Energy.BankChart.trace_derivative
#print axioms HeunSpectralTrees.Energy.BankChart.trace_derivative

#check HeunSpectralTrees.Energy.weighted_jump
#print HeunSpectralTrees.Energy.weighted_jump
#print axioms HeunSpectralTrees.Energy.weighted_jump

#check HeunSpectralTrees.Energy.bank_jump
#print HeunSpectralTrees.Energy.bank_jump
#print axioms HeunSpectralTrees.Energy.bank_jump

#check HeunSpectralTrees.Selection.ApexChart.flat
#print HeunSpectralTrees.Selection.ApexChart.flat
#print axioms HeunSpectralTrees.Selection.ApexChart.flat

#check HeunSpectralTrees.Selection.exp_to_start
#print HeunSpectralTrees.Selection.exp_to_start
#print axioms HeunSpectralTrees.Selection.exp_to_start

#check HeunSpectralTrees.Selection.ApexLines.trace
#print HeunSpectralTrees.Selection.ApexLines.trace
#print axioms HeunSpectralTrees.Selection.ApexLines.trace

#check HeunSpectralTrees.Finite.High.ModelEnd
#print HeunSpectralTrees.Finite.High.ModelEnd
#print axioms HeunSpectralTrees.Finite.High.ModelEnd

#check HeunSpectralTrees.Finite.High.ModelEnd.strip
#print HeunSpectralTrees.Finite.High.ModelEnd.strip
#print axioms HeunSpectralTrees.Finite.High.ModelEnd.strip

#check HeunSpectralTrees.Finite.High.Radii.atlas
#print HeunSpectralTrees.Finite.High.Radii.atlas
#print axioms HeunSpectralTrees.Finite.High.Radii.atlas

#check HeunSpectralTrees.Finite.High.order_11_15
#print HeunSpectralTrees.Finite.High.order_11_15
#print axioms HeunSpectralTrees.Finite.High.order_11_15

#check HeunSpectralTrees.Finite.High.box_11_15
#print HeunSpectralTrees.Finite.High.box_11_15
#print axioms HeunSpectralTrees.Finite.High.box_11_15

#check HeunSpectralTrees.Finite.High.verified_ge8
#print HeunSpectralTrees.Finite.High.verified_ge8
#print axioms HeunSpectralTrees.Finite.High.verified_ge8

#check HeunSpectralTrees.Finite.High.high_ge8_of_atlas
#print HeunSpectralTrees.Finite.High.high_ge8_of_atlas
#print axioms HeunSpectralTrees.Finite.High.high_ge8_of_atlas

#check HeunSpectralTrees.Finite.High.stripSeams_eq_moments
#print HeunSpectralTrees.Finite.High.stripSeams_eq_moments
#print axioms HeunSpectralTrees.Finite.High.stripSeams_eq_moments

#check HeunSpectralTrees.Finite.High.strict_moments_of_atlas
#print HeunSpectralTrees.Finite.High.strict_moments_of_atlas
#print axioms HeunSpectralTrees.Finite.High.strict_moments_of_atlas

#check HeunSpectralTrees.Finite.Low.Five.width_sum
#print HeunSpectralTrees.Finite.Low.Five.width_sum
#print axioms HeunSpectralTrees.Finite.Low.Five.width_sum

#check HeunSpectralTrees.Finite.Low.Five.behind
#print HeunSpectralTrees.Finite.Low.Five.behind
#print axioms HeunSpectralTrees.Finite.Low.Five.behind

#check HeunSpectralTrees.Finite.Low.Five.base_phase
#print HeunSpectralTrees.Finite.Low.Five.base_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.base_phase

#check HeunSpectralTrees.Finite.Low.Five.b_phase
#print HeunSpectralTrees.Finite.Low.Five.b_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.b_phase

#check HeunSpectralTrees.Finite.Low.Five.x_phase
#print HeunSpectralTrees.Finite.Low.Five.x_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.x_phase

#check HeunSpectralTrees.Finite.Low.Five.y_phase
#print HeunSpectralTrees.Finite.Low.Five.y_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.y_phase

#check HeunSpectralTrees.Finite.Low.Five.z_phase
#print HeunSpectralTrees.Finite.Low.Five.z_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.z_phase

#check HeunSpectralTrees.Finite.OpenHalf.edge_off
#print HeunSpectralTrees.Finite.OpenHalf.edge_off
#print axioms HeunSpectralTrees.Finite.OpenHalf.edge_off

#check HeunSpectralTrees.Finite.Cycle.inside
#print HeunSpectralTrees.Finite.Cycle.inside
#print axioms HeunSpectralTrees.Finite.Cycle.inside

#check HeunSpectralTrees.Finite.Cycle.positive_ne
#print HeunSpectralTrees.Finite.Cycle.positive_ne
#print axioms HeunSpectralTrees.Finite.Cycle.positive_ne

#check HeunSpectralTrees.Finite.Cycle.disjoint_axes
#print HeunSpectralTrees.Finite.Cycle.disjoint_axes
#print axioms HeunSpectralTrees.Finite.Cycle.disjoint_axes

#check HeunSpectralTrees.Finite.Cycle.tips
#print HeunSpectralTrees.Finite.Cycle.tips
#print axioms HeunSpectralTrees.Finite.Cycle.tips

#check HeunSpectralTrees.Finite.Cycle.from_zero
#print HeunSpectralTrees.Finite.Cycle.from_zero
#print axioms HeunSpectralTrees.Finite.Cycle.from_zero

#check HeunSpectralTrees.Finite.Cycle.directions
#print HeunSpectralTrees.Finite.Cycle.directions
#print axioms HeunSpectralTrees.Finite.Cycle.directions

#check HeunSpectralTrees.Finite.Cycle.hull
#print HeunSpectralTrees.Finite.Cycle.hull
#print axioms HeunSpectralTrees.Finite.Cycle.hull

#check HeunSpectralTrees.Finite.models_of_charts
#print HeunSpectralTrees.Finite.models_of_charts
#print axioms HeunSpectralTrees.Finite.models_of_charts

#check HeunSpectralTrees.Finite.Cycle.models
#print HeunSpectralTrees.Finite.Cycle.models
#print axioms HeunSpectralTrees.Finite.Cycle.models

#check HeunSpectralTrees.WidthClosure.small_imaginary
#print HeunSpectralTrees.WidthClosure.small_imaginary
#print axioms HeunSpectralTrees.WidthClosure.small_imaginary

#check HeunSpectralTrees.WidthClosure.bounded_perturbation
#print HeunSpectralTrees.WidthClosure.bounded_perturbation
#print axioms HeunSpectralTrees.WidthClosure.bounded_perturbation

#check HeunSpectralTrees.LowContact.Hull.reciprocal_along
#print HeunSpectralTrees.LowContact.Hull.reciprocal_along
#print axioms HeunSpectralTrees.LowContact.Hull.reciprocal_along

#check HeunSpectralTrees.LowContact.Hull.seam
#print HeunSpectralTrees.LowContact.Hull.seam
#print axioms HeunSpectralTrees.LowContact.Hull.seam

#check HeunSpectralTrees.LowContact.Hull.axis_length_integral
#print HeunSpectralTrees.LowContact.Hull.axis_length_integral
#print axioms HeunSpectralTrees.LowContact.Hull.axis_length_integral

#check HeunSpectralTrees.LowContact.Hull.seam_length
#print HeunSpectralTrees.LowContact.Hull.seam_length
#print axioms HeunSpectralTrees.LowContact.Hull.seam_length

#check HeunSpectralTrees.LowContact.Motion.Broken.triple_interval
#print HeunSpectralTrees.LowContact.Motion.Broken.triple_interval
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.triple_interval

#check HeunSpectralTrees.LowContact.Motion.Broken.phase_step
#print HeunSpectralTrees.LowContact.Motion.Broken.phase_step
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.phase_step

#check HeunSpectralTrees.LowContact.Motion.Broken.no_initial_triple
#print HeunSpectralTrees.LowContact.Motion.Broken.no_initial_triple
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.no_initial_triple

#check HeunSpectralTrees.Geometry.collisionUnit
#print HeunSpectralTrees.Geometry.collisionUnit
#print axioms HeunSpectralTrees.Geometry.collisionUnit

#check HeunSpectralTrees.Geometry.collisionUnit_zero
#print HeunSpectralTrees.Geometry.collisionUnit_zero
#print axioms HeunSpectralTrees.Geometry.collisionUnit_zero

#check HeunSpectralTrees.Geometry.collisionUnit_pow
#print HeunSpectralTrees.Geometry.collisionUnit_pow
#print axioms HeunSpectralTrees.Geometry.collisionUnit_pow

#check HeunSpectralTrees.Geometry.collisionUnit_analytic
#print HeunSpectralTrees.Geometry.collisionUnit_analytic
#print axioms HeunSpectralTrees.Geometry.collisionUnit_analytic

#check HeunSpectralTrees.Geometry.branchScale
#print HeunSpectralTrees.Geometry.branchScale
#print axioms HeunSpectralTrees.Geometry.branchScale

#check HeunSpectralTrees.Geometry.branchScale_pow
#print HeunSpectralTrees.Geometry.branchScale_pow
#print axioms HeunSpectralTrees.Geometry.branchScale_pow

#check HeunSpectralTrees.Geometry.collision_exponential_pow
#print HeunSpectralTrees.Geometry.collision_exponential_pow
#print axioms HeunSpectralTrees.Geometry.collision_exponential_pow

#check HeunSpectralTrees.Geometry.IsShortestRay.departure_pow
#print HeunSpectralTrees.Geometry.IsShortestRay.departure_pow
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.departure_pow

#check HeunSpectralTrees.Energy.initialTrace
#print HeunSpectralTrees.Energy.initialTrace
#print axioms HeunSpectralTrees.Energy.initialTrace

#check HeunSpectralTrees.Energy.terminalTrace
#print HeunSpectralTrees.Energy.terminalTrace
#print axioms HeunSpectralTrees.Energy.terminalTrace

#check HeunSpectralTrees.Energy.trace_ends
#print HeunSpectralTrees.Energy.trace_ends
#print axioms HeunSpectralTrees.Energy.trace_ends

#check HeunSpectralTrees.Energy.trace_energy
#print HeunSpectralTrees.Energy.trace_energy
#print axioms HeunSpectralTrees.Energy.trace_energy

#check HeunSpectralTrees.Selection.ApexLines.on_ray
#print HeunSpectralTrees.Selection.ApexLines.on_ray
#print axioms HeunSpectralTrees.Selection.ApexLines.on_ray

#check HeunSpectralTrees.Selection.wedgeParameter_direction
#print HeunSpectralTrees.Selection.wedgeParameter_direction
#print axioms HeunSpectralTrees.Selection.wedgeParameter_direction

#check HeunSpectralTrees.Selection.ApexLines.avoid
#print HeunSpectralTrees.Selection.ApexLines.avoid
#print axioms HeunSpectralTrees.Selection.ApexLines.avoid

#check HeunSpectralTrees.Finite.High.Developing
#print HeunSpectralTrees.Finite.High.Developing
#print axioms HeunSpectralTrees.Finite.High.Developing

#check HeunSpectralTrees.Finite.High.Developing.F
#print HeunSpectralTrees.Finite.High.Developing.F
#print axioms HeunSpectralTrees.Finite.High.Developing.F

#check HeunSpectralTrees.Finite.High.Developing.halves
#print HeunSpectralTrees.Finite.High.Developing.halves
#print axioms HeunSpectralTrees.Finite.High.Developing.halves

#check HeunSpectralTrees.Finite.High.Developing.analytic
#print HeunSpectralTrees.Finite.High.Developing.analytic
#print axioms HeunSpectralTrees.Finite.High.Developing.analytic

#check HeunSpectralTrees.Finite.High.Developing.nonzero
#print HeunSpectralTrees.Finite.High.Developing.nonzero
#print axioms HeunSpectralTrees.Finite.High.Developing.nonzero

#check HeunSpectralTrees.Finite.High.Developing.starts
#print HeunSpectralTrees.Finite.High.Developing.starts
#print axioms HeunSpectralTrees.Finite.High.Developing.starts

#check HeunSpectralTrees.Finite.High.Developing.finishes
#print HeunSpectralTrees.Finite.High.Developing.finishes
#print axioms HeunSpectralTrees.Finite.High.Developing.finishes

#check HeunSpectralTrees.Finite.High.Developing.matching
#print HeunSpectralTrees.Finite.High.Developing.matching
#print axioms HeunSpectralTrees.Finite.High.Developing.matching

#check HeunSpectralTrees.Finite.High.Developing.moments
#print HeunSpectralTrees.Finite.High.Developing.moments
#print axioms HeunSpectralTrees.Finite.High.Developing.moments

#check HeunSpectralTrees.Finite.High.Developing.Ends
#print HeunSpectralTrees.Finite.High.Developing.Ends
#print axioms HeunSpectralTrees.Finite.High.Developing.Ends

#check HeunSpectralTrees.Finite.High.Developing.atlas
#print HeunSpectralTrees.Finite.High.Developing.atlas
#print axioms HeunSpectralTrees.Finite.High.Developing.atlas

#check HeunSpectralTrees.Finite.High.Developing.strict
#print HeunSpectralTrees.Finite.High.Developing.strict
#print axioms HeunSpectralTrees.Finite.High.Developing.strict

#check HeunSpectralTrees.Finite.High.order_6_7
#print HeunSpectralTrees.Finite.High.order_6_7
#print axioms HeunSpectralTrees.Finite.High.order_6_7

#check HeunSpectralTrees.Finite.High.box_6_7
#print HeunSpectralTrees.Finite.High.box_6_7
#print axioms HeunSpectralTrees.Finite.High.box_6_7

#check HeunSpectralTrees.Finite.High.verified_ge6
#print HeunSpectralTrees.Finite.High.verified_ge6
#print axioms HeunSpectralTrees.Finite.High.verified_ge6

#check HeunSpectralTrees.Finite.High.high_ge6_of_atlas
#print HeunSpectralTrees.Finite.High.high_ge6_of_atlas
#print axioms HeunSpectralTrees.Finite.High.high_ge6_of_atlas

#check HeunSpectralTrees.Finite.Low.Five.Closed
#print HeunSpectralTrees.Finite.Low.Five.Closed
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed

#check HeunSpectralTrees.Finite.Low.Five.Closed.nonneg
#print HeunSpectralTrees.Finite.Low.Five.Closed.nonneg
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.nonneg

#check HeunSpectralTrees.Finite.Low.Five.Closed.under
#print HeunSpectralTrees.Finite.Low.Five.Closed.under
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.under

#check HeunSpectralTrees.Finite.Low.Five.Closed.ahead
#print HeunSpectralTrees.Finite.Low.Five.Closed.ahead
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.ahead

#check HeunSpectralTrees.Finite.Low.Five.Closed.negative
#print HeunSpectralTrees.Finite.Low.Five.Closed.negative
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.negative

#check HeunSpectralTrees.Finite.Low.Five.Closed.reaches
#print HeunSpectralTrees.Finite.Low.Five.Closed.reaches
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.reaches

#check HeunSpectralTrees.Finite.Low.Five.Closed.quarter
#print HeunSpectralTrees.Finite.Low.Five.Closed.quarter
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.quarter

#check HeunSpectralTrees.Finite.Low.Five.Closed.chord_ne
#print HeunSpectralTrees.Finite.Low.Five.Closed.chord_ne
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.chord_ne

#check HeunSpectralTrees.Finite.Low.Five.Closed.sector
#print HeunSpectralTrees.Finite.Low.Five.Closed.sector
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.sector

#check HeunSpectralTrees.Finite.Low.Five.Closed.distinct
#print HeunSpectralTrees.Finite.Low.Five.Closed.distinct
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.distinct

#check HeunSpectralTrees.Finite.Cycle.distinct
#print HeunSpectralTrees.Finite.Cycle.distinct
#print axioms HeunSpectralTrees.Finite.Cycle.distinct

#check HeunSpectralTrees.Finite.Cycle.nonzero
#print HeunSpectralTrees.Finite.Cycle.nonzero
#print axioms HeunSpectralTrees.Finite.Cycle.nonzero

#check HeunSpectralTrees.Finite.Cycle.sorted
#print HeunSpectralTrees.Finite.Cycle.sorted
#print axioms HeunSpectralTrees.Finite.Cycle.sorted

#check HeunSpectralTrees.WidthClosure.late_ratio
#print HeunSpectralTrees.WidthClosure.late_ratio
#print axioms HeunSpectralTrees.WidthClosure.late_ratio

#check HeunSpectralTrees.LowContact.Motion.Broken.exp_direction
#print HeunSpectralTrees.LowContact.Motion.Broken.exp_direction
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.exp_direction

#check HeunSpectralTrees.LowContact.Motion.Broken.bank_deviation
#print HeunSpectralTrees.LowContact.Motion.Broken.bank_deviation
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.bank_deviation

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.direction
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.direction
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.direction

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.reverse
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.reverse
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.reverse

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.ne
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.ne
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.ne

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.small
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.small
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.small

#check HeunSpectralTrees.Geometry.outerCoordinate
#print HeunSpectralTrees.Geometry.outerCoordinate
#print axioms HeunSpectralTrees.Geometry.outerCoordinate

#check HeunSpectralTrees.Geometry.outerRate
#print HeunSpectralTrees.Geometry.outerRate
#print axioms HeunSpectralTrees.Geometry.outerRate

#check HeunSpectralTrees.Geometry.outerRate_pow
#print HeunSpectralTrees.Geometry.outerRate_pow
#print axioms HeunSpectralTrees.Geometry.outerRate_pow

#check HeunSpectralTrees.Geometry.annularPoint_rayLog
#print HeunSpectralTrees.Geometry.annularPoint_rayLog
#print axioms HeunSpectralTrees.Geometry.annularPoint_rayLog

#check HeunSpectralTrees.Geometry.OuterDomain
#print HeunSpectralTrees.Geometry.OuterDomain
#print axioms HeunSpectralTrees.Geometry.OuterDomain

#check HeunSpectralTrees.Geometry.OuterDomain.ne_zero
#print HeunSpectralTrees.Geometry.OuterDomain.ne_zero
#print axioms HeunSpectralTrees.Geometry.OuterDomain.ne_zero

#check HeunSpectralTrees.Geometry.OuterDomain.open_nhds
#print HeunSpectralTrees.Geometry.OuterDomain.open_nhds
#print axioms HeunSpectralTrees.Geometry.OuterDomain.open_nhds

#check HeunSpectralTrees.Geometry.outerCoordinate_regular
#print HeunSpectralTrees.Geometry.outerCoordinate_regular
#print axioms HeunSpectralTrees.Geometry.outerCoordinate_regular

#check HeunSpectralTrees.Geometry.innerLift
#print HeunSpectralTrees.Geometry.innerLift
#print axioms HeunSpectralTrees.Geometry.innerLift

#check HeunSpectralTrees.Geometry.innerLift_power
#print HeunSpectralTrees.Geometry.innerLift_power
#print axioms HeunSpectralTrees.Geometry.innerLift_power

#check HeunSpectralTrees.Geometry.rayLog_mul
#print HeunSpectralTrees.Geometry.rayLog_mul
#print axioms HeunSpectralTrees.Geometry.rayLog_mul

#check HeunSpectralTrees.Geometry.match_log
#print HeunSpectralTrees.Geometry.match_log
#print axioms HeunSpectralTrees.Geometry.match_log

#check HeunSpectralTrees.Energy.cross_limit
#print HeunSpectralTrees.Energy.cross_limit
#print axioms HeunSpectralTrees.Energy.cross_limit

#check HeunSpectralTrees.Energy.cross_bound
#print HeunSpectralTrees.Energy.cross_bound
#print axioms HeunSpectralTrees.Energy.cross_bound

#check HeunSpectralTrees.Selection.wedgeUnroll
#print HeunSpectralTrees.Selection.wedgeUnroll
#print axioms HeunSpectralTrees.Selection.wedgeUnroll

#check HeunSpectralTrees.Selection.arcParam_full
#print HeunSpectralTrees.Selection.arcParam_full
#print axioms HeunSpectralTrees.Selection.arcParam_full

#check HeunSpectralTrees.Selection.wedgeUnroll_right
#print HeunSpectralTrees.Selection.wedgeUnroll_right
#print axioms HeunSpectralTrees.Selection.wedgeUnroll_right

#check HeunSpectralTrees.Selection.ApexChart.unroll
#print HeunSpectralTrees.Selection.ApexChart.unroll
#print axioms HeunSpectralTrees.Selection.ApexChart.unroll

#check HeunSpectralTrees.Selection.ApexLines.velocity
#print HeunSpectralTrees.Selection.ApexLines.velocity
#print axioms HeunSpectralTrees.Selection.ApexLines.velocity

#check HeunSpectralTrees.Selection.ApexLines.constant
#print HeunSpectralTrees.Selection.ApexLines.constant
#print axioms HeunSpectralTrees.Selection.ApexLines.constant

#check HeunSpectralTrees.Finite.High.reciprocal_quotient
#print HeunSpectralTrees.Finite.High.reciprocal_quotient
#print axioms HeunSpectralTrees.Finite.High.reciprocal_quotient

#check HeunSpectralTrees.Finite.High.Developing.left_rate
#print HeunSpectralTrees.Finite.High.Developing.left_rate
#print axioms HeunSpectralTrees.Finite.High.Developing.left_rate

#check HeunSpectralTrees.Finite.High.Developing.right_rate
#print HeunSpectralTrees.Finite.High.Developing.right_rate
#print axioms HeunSpectralTrees.Finite.High.Developing.right_rate

#check HeunSpectralTrees.Finite.High.Verified.all_rows
#print HeunSpectralTrees.Finite.High.Verified.all_rows
#print axioms HeunSpectralTrees.Finite.High.Verified.all_rows

#check HeunSpectralTrees.Finite.High.box_all
#print HeunSpectralTrees.Finite.High.box_all
#print axioms HeunSpectralTrees.Finite.High.box_all

#check HeunSpectralTrees.Finite.High.verified_ge5
#print HeunSpectralTrees.Finite.High.verified_ge5
#print axioms HeunSpectralTrees.Finite.High.verified_ge5

#check HeunSpectralTrees.Finite.High.high_ge5_of_atlas
#print HeunSpectralTrees.Finite.High.high_ge5_of_atlas
#print axioms HeunSpectralTrees.Finite.High.high_ge5_of_atlas

#check HeunSpectralTrees.Finite.High.SectorMap.ray_limit
#print HeunSpectralTrees.Finite.High.SectorMap.ray_limit
#print axioms HeunSpectralTrees.Finite.High.SectorMap.ray_limit

#check HeunSpectralTrees.Finite.High.Developing.strip_limit
#print HeunSpectralTrees.Finite.High.Developing.strip_limit
#print axioms HeunSpectralTrees.Finite.High.Developing.strip_limit

#check HeunSpectralTrees.Finite.High.departure_normalization
#print HeunSpectralTrees.Finite.High.departure_normalization
#print axioms HeunSpectralTrees.Finite.High.departure_normalization

#check HeunSpectralTrees.Finite.High.ray_departure_limit
#print HeunSpectralTrees.Finite.High.ray_departure_limit
#print axioms HeunSpectralTrees.Finite.High.ray_departure_limit

#check HeunSpectralTrees.Finite.High.ray_terminal_limit
#print HeunSpectralTrees.Finite.High.ray_terminal_limit
#print axioms HeunSpectralTrees.Finite.High.ray_terminal_limit

#check HeunSpectralTrees.Finite.Low.Five.bearing
#print HeunSpectralTrees.Finite.Low.Five.bearing
#print axioms HeunSpectralTrees.Finite.Low.Five.bearing

#check HeunSpectralTrees.Finite.Low.Five.stock
#print HeunSpectralTrees.Finite.Low.Five.stock
#print axioms HeunSpectralTrees.Finite.Low.Five.stock

#check HeunSpectralTrees.Finite.Low.Five.body
#print HeunSpectralTrees.Finite.Low.Five.body
#print axioms HeunSpectralTrees.Finite.Low.Five.body

#check HeunSpectralTrees.Finite.Low.Five.value
#print HeunSpectralTrees.Finite.Low.Five.value
#print axioms HeunSpectralTrees.Finite.Low.Five.value

#check HeunSpectralTrees.Finite.Low.Five.site_ratio
#print HeunSpectralTrees.Finite.Low.Five.site_ratio
#print axioms HeunSpectralTrees.Finite.Low.Five.site_ratio

#check HeunSpectralTrees.Finite.Low.Five.stock_argument
#print HeunSpectralTrees.Finite.Low.Five.stock_argument
#print axioms HeunSpectralTrees.Finite.Low.Five.stock_argument

#check HeunSpectralTrees.LowRadial.polynomial_tips
#print HeunSpectralTrees.LowRadial.polynomial_tips
#print axioms HeunSpectralTrees.LowRadial.polynomial_tips

#check HeunSpectralTrees.LowRadial.phase_turns
#print HeunSpectralTrees.LowRadial.phase_turns
#print axioms HeunSpectralTrees.LowRadial.phase_turns

#check HeunSpectralTrees.LowRadial.PhysicalEquation
#print HeunSpectralTrees.LowRadial.PhysicalEquation
#print axioms HeunSpectralTrees.LowRadial.PhysicalEquation

#check HeunSpectralTrees.LowRadial.physical_axis
#print HeunSpectralTrees.LowRadial.physical_axis
#print axioms HeunSpectralTrees.LowRadial.physical_axis

#check HeunSpectralTrees.LowRadial.commonRotation
#print HeunSpectralTrees.LowRadial.commonRotation
#print axioms HeunSpectralTrees.LowRadial.commonRotation

#check HeunSpectralTrees.LowRadial.flatWeight
#print HeunSpectralTrees.LowRadial.flatWeight
#print axioms HeunSpectralTrees.LowRadial.flatWeight

#check HeunSpectralTrees.LowRadial.rotated_axis
#print HeunSpectralTrees.LowRadial.rotated_axis
#print axioms HeunSpectralTrees.LowRadial.rotated_axis

#check HeunSpectralTrees.WidthClosure.tail_bound
#print HeunSpectralTrees.WidthClosure.tail_bound
#print axioms HeunSpectralTrees.WidthClosure.tail_bound

#check HeunSpectralTrees.WidthClosure.real_product
#print HeunSpectralTrees.WidthClosure.real_product
#print axioms HeunSpectralTrees.WidthClosure.real_product

#check HeunSpectralTrees.WidthClosure.real_limit
#print HeunSpectralTrees.WidthClosure.real_limit
#print axioms HeunSpectralTrees.WidthClosure.real_limit

#check HeunSpectralTrees.LowContact.Motion.Broken.liftedW
#print HeunSpectralTrees.LowContact.Motion.Broken.liftedW
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.liftedW

#check HeunSpectralTrees.LowContact.Motion.Broken.extendedW
#print HeunSpectralTrees.LowContact.Motion.Broken.extendedW
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.extendedW

#check HeunSpectralTrees.LowContact.Motion.Broken.exp_root_phase
#print HeunSpectralTrees.LowContact.Motion.Broken.exp_root_phase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.exp_root_phase

#check HeunSpectralTrees.LowContact.Motion.Broken.lifted_phase
#print HeunSpectralTrees.LowContact.Motion.Broken.lifted_phase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.lifted_phase

#check HeunSpectralTrees.LowContact.Motion.Broken.extended_phase
#print HeunSpectralTrees.LowContact.Motion.Broken.extended_phase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.extended_phase

#check HeunSpectralTrees.LowContact.Motion.Broken.reach
#print HeunSpectralTrees.LowContact.Motion.Broken.reach
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.reach

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.forward
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.forward
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.forward

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.backward
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.backward
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.backward

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.front
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.front
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.front

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.back
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.back
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.back

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.reciprocity
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.reciprocity
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.reciprocity

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.front_steps
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.front_steps
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.front_steps

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.back_steps
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.back_steps
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.back_steps

#check HeunSpectralTrees.Geometry.IsShortestRay.linear_from_zero
#print HeunSpectralTrees.Geometry.IsShortestRay.linear_from_zero
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.linear_from_zero

#check HeunSpectralTrees.Geometry.IsShortestRay.lift_time
#print HeunSpectralTrees.Geometry.IsShortestRay.lift_time
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.lift_time

#check HeunSpectralTrees.Geometry.intermediate_uniform
#print HeunSpectralTrees.Geometry.intermediate_uniform
#print axioms HeunSpectralTrees.Geometry.intermediate_uniform

#check HeunSpectralTrees.Geometry.outer_window
#print HeunSpectralTrees.Geometry.outer_window
#print axioms HeunSpectralTrees.Geometry.outer_window

#check HeunSpectralTrees.Geometry.unitDirection_phase
#print HeunSpectralTrees.Geometry.unitDirection_phase
#print axioms HeunSpectralTrees.Geometry.unitDirection_phase

#check HeunSpectralTrees.Geometry.unitDirection_positive
#print HeunSpectralTrees.Geometry.unitDirection_positive
#print axioms HeunSpectralTrees.Geometry.unitDirection_positive

#check HeunSpectralTrees.Geometry.outerRate_direction
#print HeunSpectralTrees.Geometry.outerRate_direction
#print axioms HeunSpectralTrees.Geometry.outerRate_direction

#check HeunSpectralTrees.Geometry.IsShortestRay.outer_calibration
#print HeunSpectralTrees.Geometry.IsShortestRay.outer_calibration
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.outer_calibration

#check HeunSpectralTrees.Geometry.rayLog_weighted_limit
#print HeunSpectralTrees.Geometry.rayLog_weighted_limit
#print axioms HeunSpectralTrees.Geometry.rayLog_weighted_limit

#check HeunSpectralTrees.Geometry.outerCoordinate_zero
#print HeunSpectralTrees.Geometry.outerCoordinate_zero
#print axioms HeunSpectralTrees.Geometry.outerCoordinate_zero

#check HeunSpectralTrees.Energy.arcTrace
#print HeunSpectralTrees.Energy.arcTrace
#print axioms HeunSpectralTrees.Energy.arcTrace

#check HeunSpectralTrees.Energy.arc_limit
#print HeunSpectralTrees.Energy.arc_limit
#print axioms HeunSpectralTrees.Energy.arc_limit

#check HeunSpectralTrees.Energy.phase_transfer
#print HeunSpectralTrees.Energy.phase_transfer
#print axioms HeunSpectralTrees.Energy.phase_transfer

#check HeunSpectralTrees.Energy.trace_link
#print HeunSpectralTrees.Energy.trace_link
#print axioms HeunSpectralTrees.Energy.trace_link

#check HeunSpectralTrees.Selection.wedge_band_alternative
#print HeunSpectralTrees.Selection.wedge_band_alternative
#print axioms HeunSpectralTrees.Selection.wedge_band_alternative

#check HeunSpectralTrees.Selection.wedge_band_small
#print HeunSpectralTrees.Selection.wedge_band_small
#print axioms HeunSpectralTrees.Selection.wedge_band_small

#check HeunSpectralTrees.Selection.AdjacentPair.seam_ne
#print HeunSpectralTrees.Selection.AdjacentPair.seam_ne
#print axioms HeunSpectralTrees.Selection.AdjacentPair.seam_ne

#check HeunSpectralTrees.Selection.ApexLines.left_data
#print HeunSpectralTrees.Selection.ApexLines.left_data
#print axioms HeunSpectralTrees.Selection.ApexLines.left_data

#check HeunSpectralTrees.Selection.ApexLines.exclude_large
#print HeunSpectralTrees.Selection.ApexLines.exclude_large
#print axioms HeunSpectralTrees.Selection.ApexLines.exclude_large

#check HeunSpectralTrees.Finite.High.StartsInOrder
#print HeunSpectralTrees.Finite.High.StartsInOrder
#print axioms HeunSpectralTrees.Finite.High.StartsInOrder

#check HeunSpectralTrees.Finite.High.phase_frame
#print HeunSpectralTrees.Finite.High.phase_frame
#print axioms HeunSpectralTrees.Finite.High.phase_frame

#check HeunSpectralTrees.Finite.High.initial_frame
#print HeunSpectralTrees.Finite.High.initial_frame
#print axioms HeunSpectralTrees.Finite.High.initial_frame

#check HeunSpectralTrees.Finite.High.Developing.LocalModels
#print HeunSpectralTrees.Finite.High.Developing.LocalModels
#print axioms HeunSpectralTrees.Finite.High.Developing.LocalModels

#check HeunSpectralTrees.Finite.High.Developing.rate_continuous
#print HeunSpectralTrees.Finite.High.Developing.rate_continuous
#print axioms HeunSpectralTrees.Finite.High.Developing.rate_continuous

#check HeunSpectralTrees.Finite.High.Developing.rates
#print HeunSpectralTrees.Finite.High.Developing.rates
#print axioms HeunSpectralTrees.Finite.High.Developing.rates

#check HeunSpectralTrees.Finite.Low.Five.lower_log
#print HeunSpectralTrees.Finite.Low.Five.lower_log
#print axioms HeunSpectralTrees.Finite.Low.Five.lower_log

#check HeunSpectralTrees.Finite.Low.Five.sheet_clear
#print HeunSpectralTrees.Finite.Low.Five.sheet_clear
#print axioms HeunSpectralTrees.Finite.Low.Five.sheet_clear

#check HeunSpectralTrees.Finite.Low.Five.stock_clear
#print HeunSpectralTrees.Finite.Low.Five.stock_clear
#print axioms HeunSpectralTrees.Finite.Low.Five.stock_clear

#check HeunSpectralTrees.LowRadial.heightSum
#print HeunSpectralTrees.LowRadial.heightSum
#print axioms HeunSpectralTrees.LowRadial.heightSum

#check HeunSpectralTrees.LowRadial.lengthScale
#print HeunSpectralTrees.LowRadial.lengthScale
#print axioms HeunSpectralTrees.LowRadial.lengthScale

#check HeunSpectralTrees.LowRadial.interpolation_pos
#print HeunSpectralTrees.LowRadial.interpolation_pos
#print axioms HeunSpectralTrees.LowRadial.interpolation_pos

#check HeunSpectralTrees.LowRadial.heightSum_pos
#print HeunSpectralTrees.LowRadial.heightSum_pos
#print axioms HeunSpectralTrees.LowRadial.heightSum_pos

#check HeunSpectralTrees.LowRadial.lengthScale_pos
#print HeunSpectralTrees.LowRadial.lengthScale_pos
#print axioms HeunSpectralTrees.LowRadial.lengthScale_pos

#check HeunSpectralTrees.LowRadial.lengthScale_continuous
#print HeunSpectralTrees.LowRadial.lengthScale_continuous
#print axioms HeunSpectralTrees.LowRadial.lengthScale_continuous

#check HeunSpectralTrees.LowRadial.lengthScale_eq
#print HeunSpectralTrees.LowRadial.lengthScale_eq
#print axioms HeunSpectralTrees.LowRadial.lengthScale_eq

#check HeunSpectralTrees.LowRadial.chartDir
#print HeunSpectralTrees.LowRadial.chartDir
#print axioms HeunSpectralTrees.LowRadial.chartDir

#check HeunSpectralTrees.LowRadial.chartDir_norm
#print HeunSpectralTrees.LowRadial.chartDir_norm
#print axioms HeunSpectralTrees.LowRadial.chartDir_norm

#check HeunSpectralTrees.LowRadial.chartDir_positive
#print HeunSpectralTrees.LowRadial.chartDir_positive
#print axioms HeunSpectralTrees.LowRadial.chartDir_positive

#check HeunSpectralTrees.LowRadial.wedge_scale
#print HeunSpectralTrees.LowRadial.wedge_scale
#print axioms HeunSpectralTrees.LowRadial.wedge_scale

#check HeunSpectralTrees.LowRadial.chart_maps
#print HeunSpectralTrees.LowRadial.chart_maps
#print axioms HeunSpectralTrees.LowRadial.chart_maps

#check HeunSpectralTrees.LowRadial.rescaledChart
#print HeunSpectralTrees.LowRadial.rescaledChart
#print axioms HeunSpectralTrees.LowRadial.rescaledChart

#check HeunSpectralTrees.LowRadial.rescaled_closed
#print HeunSpectralTrees.LowRadial.rescaled_closed
#print axioms HeunSpectralTrees.LowRadial.rescaled_closed

#check HeunSpectralTrees.LowRadial.rescaled_seam
#print HeunSpectralTrees.LowRadial.rescaled_seam
#print axioms HeunSpectralTrees.LowRadial.rescaled_seam

#check HeunSpectralTrees.LowRadial.rescaled_axis
#print HeunSpectralTrees.LowRadial.rescaled_axis
#print axioms HeunSpectralTrees.LowRadial.rescaled_axis

#check HeunSpectralTrees.LowRadial.rescaled_deriv
#print HeunSpectralTrees.LowRadial.rescaled_deriv
#print axioms HeunSpectralTrees.LowRadial.rescaled_deriv

#check HeunSpectralTrees.WidthClosure.unit_limit
#print HeunSpectralTrees.WidthClosure.unit_limit
#print axioms HeunSpectralTrees.WidthClosure.unit_limit

#check HeunSpectralTrees.WidthClosure.terminal_real
#print HeunSpectralTrees.WidthClosure.terminal_real
#print axioms HeunSpectralTrees.WidthClosure.terminal_real

#check HeunSpectralTrees.LowContact.Motion.Broken.phase_one_constant
#print HeunSpectralTrees.LowContact.Motion.Broken.phase_one_constant
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.phase_one_constant

#check HeunSpectralTrees.LowContact.Motion.Broken.regular_increment
#print HeunSpectralTrees.LowContact.Motion.Broken.regular_increment
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.regular_increment

#check HeunSpectralTrees.LowContact.Motion.Broken.successive_lifts
#print HeunSpectralTrees.LowContact.Motion.Broken.successive_lifts
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.successive_lifts

#check HeunSpectralTrees.LowContact.Motion.Broken.falling_pair
#print HeunSpectralTrees.LowContact.Motion.Broken.falling_pair
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.falling_pair

#check HeunSpectralTrees.LowContact.Motion.Broken.rising_pair
#print HeunSpectralTrees.LowContact.Motion.Broken.rising_pair
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.rising_pair

#check HeunSpectralTrees.Geometry.outerDomain_atZero
#print HeunSpectralTrees.Geometry.outerDomain_atZero
#print axioms HeunSpectralTrees.Geometry.outerDomain_atZero

#check HeunSpectralTrees.Geometry.IsShortestRay.outer_time
#print HeunSpectralTrees.Geometry.IsShortestRay.outer_time
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.outer_time

#check HeunSpectralTrees.Geometry.IsShortestRay.outer_exit
#print HeunSpectralTrees.Geometry.IsShortestRay.outer_exit
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.outer_exit

#check HeunSpectralTrees.Energy.endpoint_transport
#print HeunSpectralTrees.Energy.endpoint_transport
#print axioms HeunSpectralTrees.Energy.endpoint_transport

#check HeunSpectralTrees.Selection.AdjacentPair.mark_closure
#print HeunSpectralTrees.Selection.AdjacentPair.mark_closure
#print axioms HeunSpectralTrees.Selection.AdjacentPair.mark_closure

#check HeunSpectralTrees.Selection.AdjacentPair.punctured
#print HeunSpectralTrees.Selection.AdjacentPair.punctured
#print axioms HeunSpectralTrees.Selection.AdjacentPair.punctured

#check HeunSpectralTrees.Selection.ApexLines.edges
#print HeunSpectralTrees.Selection.ApexLines.edges
#print axioms HeunSpectralTrees.Selection.ApexLines.edges

#check HeunSpectralTrees.Selection.ApexLines.apex_cover
#print HeunSpectralTrees.Selection.ApexLines.apex_cover
#print axioms HeunSpectralTrees.Selection.ApexLines.apex_cover

#check HeunSpectralTrees.Selection.ApexLines.apex_band
#print HeunSpectralTrees.Selection.ApexLines.apex_band
#print axioms HeunSpectralTrees.Selection.ApexLines.apex_band

#check HeunSpectralTrees.Finite.High.Developing.ray_atlas
#print HeunSpectralTrees.Finite.High.Developing.ray_atlas
#print axioms HeunSpectralTrees.Finite.High.Developing.ray_atlas

#check HeunSpectralTrees.Finite.High.Developing.orientation
#print HeunSpectralTrees.Finite.High.Developing.orientation
#print axioms HeunSpectralTrees.Finite.High.Developing.orientation

#check HeunSpectralTrees.Finite.High.rate_uniform
#print HeunSpectralTrees.Finite.High.rate_uniform
#print axioms HeunSpectralTrees.Finite.High.rate_uniform

#check HeunSpectralTrees.Finite.High.Developing.rate_eq
#print HeunSpectralTrees.Finite.High.Developing.rate_eq
#print axioms HeunSpectralTrees.Finite.High.Developing.rate_eq

#check HeunSpectralTrees.Finite.Low.Five.level
#print HeunSpectralTrees.Finite.Low.Five.level
#print axioms HeunSpectralTrees.Finite.Low.Five.level

#check HeunSpectralTrees.Finite.Low.Five.rise
#print HeunSpectralTrees.Finite.Low.Five.rise
#print axioms HeunSpectralTrees.Finite.Low.Five.rise

#check HeunSpectralTrees.Finite.Low.Five.site_phase
#print HeunSpectralTrees.Finite.Low.Five.site_phase
#print axioms HeunSpectralTrees.Finite.Low.Five.site_phase

#check HeunSpectralTrees.Finite.Low.Five.exp_level
#print HeunSpectralTrees.Finite.Low.Five.exp_level
#print axioms HeunSpectralTrees.Finite.Low.Five.exp_level

#check HeunSpectralTrees.Finite.Low.Five.bearing_step
#print HeunSpectralTrees.Finite.Low.Five.bearing_step
#print axioms HeunSpectralTrees.Finite.Low.Five.bearing_step

#check HeunSpectralTrees.Finite.Low.Five.exp_rise
#print HeunSpectralTrees.Finite.Low.Five.exp_rise
#print axioms HeunSpectralTrees.Finite.Low.Five.exp_rise

#check HeunSpectralTrees.Finite.Low.Five.exp_view
#print HeunSpectralTrees.Finite.Low.Five.exp_view
#print axioms HeunSpectralTrees.Finite.Low.Five.exp_view

#check HeunSpectralTrees.Finite.Low.Five.view_rise
#print HeunSpectralTrees.Finite.Low.Five.view_rise
#print axioms HeunSpectralTrees.Finite.Low.Five.view_rise

#check HeunSpectralTrees.LowRadial.MovingAxes
#print HeunSpectralTrees.LowRadial.MovingAxes
#print axioms HeunSpectralTrees.LowRadial.MovingAxes

#check HeunSpectralTrees.LowRadial.MovingAxes.speedWeight
#print HeunSpectralTrees.LowRadial.MovingAxes.speedWeight
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.speedWeight

#check HeunSpectralTrees.LowRadial.MovingAxes.order
#print HeunSpectralTrees.LowRadial.MovingAxes.order
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.order

#check HeunSpectralTrees.LowRadial.MovingAxes.finish
#print HeunSpectralTrees.LowRadial.MovingAxes.finish
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.finish

#check HeunSpectralTrees.LowRadial.MovingAxes.tips
#print HeunSpectralTrees.LowRadial.MovingAxes.tips
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.tips

#check HeunSpectralTrees.LowRadial.MovingAxes.injective
#print HeunSpectralTrees.LowRadial.MovingAxes.injective
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.injective

#check HeunSpectralTrees.LowRadial.MovingAxes.nonzero
#print HeunSpectralTrees.LowRadial.MovingAxes.nonzero
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.nonzero

#check HeunSpectralTrees.LowRadial.MovingAxes.first
#print HeunSpectralTrees.LowRadial.MovingAxes.first
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.first

#check HeunSpectralTrees.LowRadial.MovingAxes.axes
#print HeunSpectralTrees.LowRadial.MovingAxes.axes
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.axes

#check HeunSpectralTrees.LowRadial.MovingAxes.factor_ne
#print HeunSpectralTrees.LowRadial.MovingAxes.factor_ne
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.factor_ne

#check HeunSpectralTrees.LowRadial.MovingAxes.weight_ne
#print HeunSpectralTrees.LowRadial.MovingAxes.weight_ne
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.weight_ne

#check HeunSpectralTrees.LowRadial.MovingAxes.weight_cont
#print HeunSpectralTrees.LowRadial.MovingAxes.weight_cont
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.weight_cont

#check HeunSpectralTrees.LowRadial.MovingAxes.lift
#print HeunSpectralTrees.LowRadial.MovingAxes.lift
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.lift

#check HeunSpectralTrees.WidthClosure.line_impossible
#print HeunSpectralTrees.WidthClosure.line_impossible
#print axioms HeunSpectralTrees.WidthClosure.line_impossible

#check HeunSpectralTrees.WidthClosure.no_large_collision
#print HeunSpectralTrees.WidthClosure.no_large_collision
#print axioms HeunSpectralTrees.WidthClosure.no_large_collision

#check HeunSpectralTrees.LowContact.Motion.Broken.Pole
#print HeunSpectralTrees.LowContact.Motion.Broken.Pole
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Pole

#check HeunSpectralTrees.LowContact.Motion.Broken.second
#print HeunSpectralTrees.LowContact.Motion.Broken.second
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.second

#check HeunSpectralTrees.LowContact.Motion.Broken.third
#print HeunSpectralTrees.LowContact.Motion.Broken.third
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.third

#check HeunSpectralTrees.LowContact.Motion.Broken.fourth
#print HeunSpectralTrees.LowContact.Motion.Broken.fourth
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.fourth

#check HeunSpectralTrees.LowContact.Motion.Broken.fifth
#print HeunSpectralTrees.LowContact.Motion.Broken.fifth
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.fifth

#check HeunSpectralTrees.LowContact.Motion.Broken.Face
#print HeunSpectralTrees.LowContact.Motion.Broken.Face
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face

#check HeunSpectralTrees.LowContact.Motion.Broken.opening
#print HeunSpectralTrees.LowContact.Motion.Broken.opening
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.opening

#check HeunSpectralTrees.LowContact.Motion.Broken.wrap
#print HeunSpectralTrees.LowContact.Motion.Broken.wrap
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.wrap

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.across
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.across
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.across

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.before
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.before
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.before

#check HeunSpectralTrees.LowContact.Motion.Broken.Ahead.extra
#print HeunSpectralTrees.LowContact.Motion.Broken.Ahead.extra
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Ahead.extra

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.adjacent
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.adjacent
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.adjacent

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.front
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.front
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.front

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.rear
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.rear
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.rear

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.front₁
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.front₁
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.front₁

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.rear₂
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.rear₂
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.rear₂

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.opening_sum
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.opening_sum
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.opening_sum

#check HeunSpectralTrees.Geometry.outerLift
#print HeunSpectralTrees.Geometry.outerLift
#print axioms HeunSpectralTrees.Geometry.outerLift

#check HeunSpectralTrees.Geometry.outerLift_regular
#print HeunSpectralTrees.Geometry.outerLift_regular
#print axioms HeunSpectralTrees.Geometry.outerLift_regular

#check HeunSpectralTrees.Geometry.moving_fixed_velocity
#print HeunSpectralTrees.Geometry.moving_fixed_velocity
#print axioms HeunSpectralTrees.Geometry.moving_fixed_velocity

#check HeunSpectralTrees.Geometry.OuterStem
#print HeunSpectralTrees.Geometry.OuterStem
#print axioms HeunSpectralTrees.Geometry.OuterStem

#check HeunSpectralTrees.Geometry.IsShortestRay.outer_stem
#print HeunSpectralTrees.Geometry.IsShortestRay.outer_stem
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.outer_stem

#check HeunSpectralTrees.Energy.Starts
#print HeunSpectralTrees.Energy.Starts
#print axioms HeunSpectralTrees.Energy.Starts

#check HeunSpectralTrees.Energy.phase_turn
#print HeunSpectralTrees.Energy.phase_turn
#print axioms HeunSpectralTrees.Energy.phase_turn

#check HeunSpectralTrees.Energy.Starts.turn
#print HeunSpectralTrees.Energy.Starts.turn
#print axioms HeunSpectralTrees.Energy.Starts.turn

#check HeunSpectralTrees.Energy.starts_arg
#print HeunSpectralTrees.Energy.starts_arg
#print axioms HeunSpectralTrees.Energy.starts_arg

#check HeunSpectralTrees.Energy.starts_after
#print HeunSpectralTrees.Energy.starts_after
#print axioms HeunSpectralTrees.Energy.starts_after

#check HeunSpectralTrees.Energy.starts_power
#print HeunSpectralTrees.Energy.starts_power
#print axioms HeunSpectralTrees.Energy.starts_power

#check HeunSpectralTrees.Energy.discrete_gap
#print HeunSpectralTrees.Energy.discrete_gap
#print axioms HeunSpectralTrees.Energy.discrete_gap

#check HeunSpectralTrees.Selection.wedgeLength
#print HeunSpectralTrees.Selection.wedgeLength
#print axioms HeunSpectralTrees.Selection.wedgeLength

#check HeunSpectralTrees.Selection.wedgeTip
#print HeunSpectralTrees.Selection.wedgeTip
#print axioms HeunSpectralTrees.Selection.wedgeTip

#check HeunSpectralTrees.Selection.bothTips
#print HeunSpectralTrees.Selection.bothTips
#print axioms HeunSpectralTrees.Selection.bothTips

#check HeunSpectralTrees.Selection.halfGap_bounds
#print HeunSpectralTrees.Selection.halfGap_bounds
#print axioms HeunSpectralTrees.Selection.halfGap_bounds

#check HeunSpectralTrees.Selection.flatGap_bounds
#print HeunSpectralTrees.Selection.flatGap_bounds
#print axioms HeunSpectralTrees.Selection.flatGap_bounds

#check HeunSpectralTrees.Selection.wedgeLength_pos
#print HeunSpectralTrees.Selection.wedgeLength_pos
#print axioms HeunSpectralTrees.Selection.wedgeLength_pos

#check HeunSpectralTrees.Selection.wedgeTip_conj
#print HeunSpectralTrees.Selection.wedgeTip_conj
#print axioms HeunSpectralTrees.Selection.wedgeTip_conj

#check HeunSpectralTrees.Selection.wedgeTip_width
#print HeunSpectralTrees.Selection.wedgeTip_width
#print axioms HeunSpectralTrees.Selection.wedgeTip_width

#check HeunSpectralTrees.Selection.wedgeTip_angle
#print HeunSpectralTrees.Selection.wedgeTip_angle
#print axioms HeunSpectralTrees.Selection.wedgeTip_angle

#check HeunSpectralTrees.Selection.seam_solution
#print HeunSpectralTrees.Selection.seam_solution
#print axioms HeunSpectralTrees.Selection.seam_solution

#check HeunSpectralTrees.Selection.ApexLines.apex_constant
#print HeunSpectralTrees.Selection.ApexLines.apex_constant
#print axioms HeunSpectralTrees.Selection.ApexLines.apex_constant

#check HeunSpectralTrees.Selection.AdjacentPair.constants
#print HeunSpectralTrees.Selection.AdjacentPair.constants
#print axioms HeunSpectralTrees.Selection.AdjacentPair.constants

#check HeunSpectralTrees.Finite.High.Developing.relative
#print HeunSpectralTrees.Finite.High.Developing.relative
#print axioms HeunSpectralTrees.Finite.High.Developing.relative

#check HeunSpectralTrees.Finite.High.Developing.relative_bot
#print HeunSpectralTrees.Finite.High.Developing.relative_bot
#print axioms HeunSpectralTrees.Finite.High.Developing.relative_bot

#check HeunSpectralTrees.Finite.High.Developing.relative_top
#print HeunSpectralTrees.Finite.High.Developing.relative_top
#print axioms HeunSpectralTrees.Finite.High.Developing.relative_top

#check HeunSpectralTrees.Finite.Low.Five.rootFactor
#print HeunSpectralTrees.Finite.Low.Five.rootFactor
#print axioms HeunSpectralTrees.Finite.Low.Five.rootFactor

#check HeunSpectralTrees.Finite.Low.Five.initialFactor
#print HeunSpectralTrees.Finite.Low.Five.initialFactor
#print axioms HeunSpectralTrees.Finite.Low.Five.initialFactor

#check HeunSpectralTrees.Finite.Low.Five.multiplier
#print HeunSpectralTrees.Finite.Low.Five.multiplier
#print axioms HeunSpectralTrees.Finite.Low.Five.multiplier

#check HeunSpectralTrees.Finite.Low.Five.root_ne
#print HeunSpectralTrees.Finite.Low.Five.root_ne
#print axioms HeunSpectralTrees.Finite.Low.Five.root_ne

#check HeunSpectralTrees.Finite.Low.Five.root_sub
#print HeunSpectralTrees.Finite.Low.Five.root_sub
#print axioms HeunSpectralTrees.Finite.Low.Five.root_sub

#check HeunSpectralTrees.Finite.Low.Five.root_view
#print HeunSpectralTrees.Finite.Low.Five.root_view
#print axioms HeunSpectralTrees.Finite.Low.Five.root_view

#check HeunSpectralTrees.Finite.Low.Five.phase_i
#print HeunSpectralTrees.Finite.Low.Five.phase_i
#print axioms HeunSpectralTrees.Finite.Low.Five.phase_i

#check HeunSpectralTrees.Finite.Low.Five.multiplier_ne
#print HeunSpectralTrees.Finite.Low.Five.multiplier_ne
#print axioms HeunSpectralTrees.Finite.Low.Five.multiplier_ne

#check HeunSpectralTrees.Finite.Low.Five.initial_step
#print HeunSpectralTrees.Finite.Low.Five.initial_step
#print axioms HeunSpectralTrees.Finite.Low.Five.initial_step

#check HeunSpectralTrees.LowRadial.rescaled_control
#print HeunSpectralTrees.LowRadial.rescaled_control
#print axioms HeunSpectralTrees.LowRadial.rescaled_control

#check HeunSpectralTrees.LowRadial.joint_axes_of_bound
#print HeunSpectralTrees.LowRadial.joint_axes_of_bound
#print axioms HeunSpectralTrees.LowRadial.joint_axes_of_bound

#check HeunSpectralTrees.LowRadial.joint_axes
#print HeunSpectralTrees.LowRadial.joint_axes
#print axioms HeunSpectralTrees.LowRadial.joint_axes

#check HeunSpectralTrees.LowRadial.MovingAxes.product
#print HeunSpectralTrees.LowRadial.MovingAxes.product
#print axioms HeunSpectralTrees.LowRadial.MovingAxes.product

#check HeunSpectralTrees.LowRadial.physical_contacts
#print HeunSpectralTrees.LowRadial.physical_contacts
#print axioms HeunSpectralTrees.LowRadial.physical_contacts

#check HeunSpectralTrees.WidthClosure.end_at_limit
#print HeunSpectralTrees.WidthClosure.end_at_limit
#print axioms HeunSpectralTrees.WidthClosure.end_at_limit

#check HeunSpectralTrees.WidthClosure.marked_at_limit
#print HeunSpectralTrees.WidthClosure.marked_at_limit
#print axioms HeunSpectralTrees.WidthClosure.marked_at_limit

#check HeunSpectralTrees.LowContact.Motion.Broken.frontSpan
#print HeunSpectralTrees.LowContact.Motion.Broken.frontSpan
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.frontSpan

#check HeunSpectralTrees.LowContact.Motion.Broken.rearSpan
#print HeunSpectralTrees.LowContact.Motion.Broken.rearSpan
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.rearSpan

#check HeunSpectralTrees.LowContact.Motion.Broken.two_gaps
#print HeunSpectralTrees.LowContact.Motion.Broken.two_gaps
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.two_gaps

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.span_sum
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.span_sum
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.span_sum

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.front_pos
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.front_pos
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.front_pos

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.rear_pos
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.rear_pos
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.rear_pos

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.mid_right
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.mid_right
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.mid_right

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.mid_left
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.mid_left
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.mid_left

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.front_mid
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.front_mid
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.front_mid

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.back_mid
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.back_mid
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.back_mid

#check HeunSpectralTrees.Geometry.moving_fixed_eval
#print HeunSpectralTrees.Geometry.moving_fixed_eval
#print axioms HeunSpectralTrees.Geometry.moving_fixed_eval

#check HeunSpectralTrees.Geometry.OuterStem.passage
#print HeunSpectralTrees.Geometry.OuterStem.passage
#print axioms HeunSpectralTrees.Geometry.OuterStem.passage

#check HeunSpectralTrees.Transfer.rootPhase
#print HeunSpectralTrees.Transfer.rootPhase
#print axioms HeunSpectralTrees.Transfer.rootPhase

#check HeunSpectralTrees.Transfer.RotationChart
#print HeunSpectralTrees.Transfer.RotationChart
#print axioms HeunSpectralTrees.Transfer.RotationChart

#check HeunSpectralTrees.Transfer.RegularMark.eventually
#print HeunSpectralTrees.Transfer.RegularMark.eventually
#print axioms HeunSpectralTrees.Transfer.RegularMark.eventually

#check HeunSpectralTrees.Transfer.rotation_chart
#print HeunSpectralTrees.Transfer.rotation_chart
#print axioms HeunSpectralTrees.Transfer.rotation_chart

#check HeunSpectralTrees.Transfer.RotationChart.locally_constant
#print HeunSpectralTrees.Transfer.RotationChart.locally_constant
#print axioms HeunSpectralTrees.Transfer.RotationChart.locally_constant

#check HeunSpectralTrees.Transfer.RotationChart.start
#print HeunSpectralTrees.Transfer.RotationChart.start
#print axioms HeunSpectralTrees.Transfer.RotationChart.start

#check HeunSpectralTrees.Transfer.RotationChart.rotate
#print HeunSpectralTrees.Transfer.RotationChart.rotate
#print axioms HeunSpectralTrees.Transfer.RotationChart.rotate

#check HeunSpectralTrees.Energy.boundaryKernel
#print HeunSpectralTrees.Energy.boundaryKernel
#print axioms HeunSpectralTrees.Energy.boundaryKernel

#check HeunSpectralTrees.Energy.kernel_angle
#print HeunSpectralTrees.Energy.kernel_angle
#print axioms HeunSpectralTrees.Energy.kernel_angle

#check HeunSpectralTrees.Energy.kernel_at
#print HeunSpectralTrees.Energy.kernel_at
#print axioms HeunSpectralTrees.Energy.kernel_at

#check HeunSpectralTrees.Energy.cone_period
#print HeunSpectralTrees.Energy.cone_period
#print axioms HeunSpectralTrees.Energy.cone_period

#check HeunSpectralTrees.Energy.kernel_jump
#print HeunSpectralTrees.Energy.kernel_jump
#print axioms HeunSpectralTrees.Energy.kernel_jump

#check HeunSpectralTrees.Energy.cone_rotation_ne
#print HeunSpectralTrees.Energy.cone_rotation_ne
#print axioms HeunSpectralTrees.Energy.cone_rotation_ne

#check HeunSpectralTrees.Energy.kernel_reverse
#print HeunSpectralTrees.Energy.kernel_reverse
#print axioms HeunSpectralTrees.Energy.kernel_reverse

#check HeunSpectralTrees.Energy.OrderedAngles
#print HeunSpectralTrees.Energy.OrderedAngles
#print axioms HeunSpectralTrees.Energy.OrderedAngles

#check HeunSpectralTrees.Energy.Follows
#print HeunSpectralTrees.Energy.Follows
#print axioms HeunSpectralTrees.Energy.Follows

#check HeunSpectralTrees.Energy.OrderedAngles.step
#print HeunSpectralTrees.Energy.OrderedAngles.step
#print axioms HeunSpectralTrees.Energy.OrderedAngles.step

#check HeunSpectralTrees.Energy.OrderedAngles.closing
#print HeunSpectralTrees.Energy.OrderedAngles.closing
#print axioms HeunSpectralTrees.Energy.OrderedAngles.closing

#check HeunSpectralTrees.Energy.OrderedAngles.propagate
#print HeunSpectralTrees.Energy.OrderedAngles.propagate
#print axioms HeunSpectralTrees.Energy.OrderedAngles.propagate

#check HeunSpectralTrees.Selection.upperStrip
#print HeunSpectralTrees.Selection.upperStrip
#print axioms HeunSpectralTrees.Selection.upperStrip

#check HeunSpectralTrees.Selection.modelHalf
#print HeunSpectralTrees.Selection.modelHalf
#print axioms HeunSpectralTrees.Selection.modelHalf

#check HeunSpectralTrees.Selection.modelSide
#print HeunSpectralTrees.Selection.modelSide
#print axioms HeunSpectralTrees.Selection.modelSide

#check HeunSpectralTrees.Selection.modelMap
#print HeunSpectralTrees.Selection.modelMap
#print axioms HeunSpectralTrees.Selection.modelMap

#check HeunSpectralTrees.Selection.lineChart
#print HeunSpectralTrees.Selection.lineChart
#print axioms HeunSpectralTrees.Selection.lineChart

#check HeunSpectralTrees.Selection.sideHalf
#print HeunSpectralTrees.Selection.sideHalf
#print axioms HeunSpectralTrees.Selection.sideHalf

#check HeunSpectralTrees.Selection.sideHalf_open
#print HeunSpectralTrees.Selection.sideHalf_open
#print axioms HeunSpectralTrees.Selection.sideHalf_open

#check HeunSpectralTrees.Selection.sideHalf_convex
#print HeunSpectralTrees.Selection.sideHalf_convex
#print axioms HeunSpectralTrees.Selection.sideHalf_convex

#check HeunSpectralTrees.Selection.lineChart.near
#print HeunSpectralTrees.Selection.lineChart.near
#print axioms HeunSpectralTrees.Selection.lineChart.near

#check HeunSpectralTrees.Selection.lineChart.unique
#print HeunSpectralTrees.Selection.lineChart.unique
#print axioms HeunSpectralTrees.Selection.lineChart.unique

#check HeunSpectralTrees.Selection.AdjacentPair.straight
#print HeunSpectralTrees.Selection.AdjacentPair.straight
#print axioms HeunSpectralTrees.Selection.AdjacentPair.straight

#check HeunSpectralTrees.Finite.Low.Five.multiplier_step
#print HeunSpectralTrees.Finite.Low.Five.multiplier_step
#print axioms HeunSpectralTrees.Finite.Low.Five.multiplier_step

#check HeunSpectralTrees.Finite.Low.Five.view_integral
#print HeunSpectralTrees.Finite.Low.Five.view_integral
#print axioms HeunSpectralTrees.Finite.Low.Five.view_integral

#check HeunSpectralTrees.Finite.Low.Five.view_root
#print HeunSpectralTrees.Finite.Low.Five.view_root
#print axioms HeunSpectralTrees.Finite.Low.Five.view_root

#check HeunSpectralTrees.LowRadial.moving_of_fan_of_bound
#print HeunSpectralTrees.LowRadial.moving_of_fan_of_bound
#print axioms HeunSpectralTrees.LowRadial.moving_of_fan_of_bound

#check HeunSpectralTrees.LowRadial.moving_of_fan
#print HeunSpectralTrees.LowRadial.moving_of_fan
#print axioms HeunSpectralTrees.LowRadial.moving_of_fan

#check HeunSpectralTrees.WidthClosure.full_seams
#print HeunSpectralTrees.WidthClosure.full_seams
#print axioms HeunSpectralTrees.WidthClosure.full_seams

#check HeunSpectralTrees.LowContact.Motion.Broken.mid_limits
#print HeunSpectralTrees.LowContact.Motion.Broken.mid_limits
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.mid_limits

#check HeunSpectralTrees.LowContact.Motion.Broken.split_first
#print HeunSpectralTrees.LowContact.Motion.Broken.split_first
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.split_first

#check HeunSpectralTrees.LowContact.Motion.Broken.split_second
#print HeunSpectralTrees.LowContact.Motion.Broken.split_second
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.split_second

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.common
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.common
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.common

#check HeunSpectralTrees.LowContact.Motion.Broken.arm_rotation
#print HeunSpectralTrees.LowContact.Motion.Broken.arm_rotation
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.arm_rotation

#check HeunSpectralTrees.LowContact.Motion.Broken.initial_lift
#print HeunSpectralTrees.LowContact.Motion.Broken.initial_lift
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.initial_lift

#check HeunSpectralTrees.LowContact.Motion.Broken.matches_initial
#print HeunSpectralTrees.LowContact.Motion.Broken.matches_initial
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matches_initial

#check HeunSpectralTrees.Geometry.rootValue
#print HeunSpectralTrees.Geometry.rootValue
#print axioms HeunSpectralTrees.Geometry.rootValue

#check HeunSpectralTrees.Geometry.rootBranch
#print HeunSpectralTrees.Geometry.rootBranch
#print axioms HeunSpectralTrees.Geometry.rootBranch

#check HeunSpectralTrees.Geometry.double_exp
#print HeunSpectralTrees.Geometry.double_exp
#print axioms HeunSpectralTrees.Geometry.double_exp

#check HeunSpectralTrees.Geometry.OverlapAt
#print HeunSpectralTrees.Geometry.OverlapAt
#print axioms HeunSpectralTrees.Geometry.OverlapAt

#check HeunSpectralTrees.Geometry.OverlapAt.evaluate
#print HeunSpectralTrees.Geometry.OverlapAt.evaluate
#print axioms HeunSpectralTrees.Geometry.OverlapAt.evaluate

#check HeunSpectralTrees.Geometry.matched_action
#print HeunSpectralTrees.Geometry.matched_action
#print axioms HeunSpectralTrees.Geometry.matched_action

#check HeunSpectralTrees.Transfer.common_labels
#print HeunSpectralTrees.Transfer.common_labels
#print axioms HeunSpectralTrees.Transfer.common_labels

#check HeunSpectralTrees.Transfer.rotating_chart
#print HeunSpectralTrees.Transfer.rotating_chart
#print axioms HeunSpectralTrees.Transfer.rotating_chart

#check HeunSpectralTrees.Energy.forwardGap
#print HeunSpectralTrees.Energy.forwardGap
#print axioms HeunSpectralTrees.Energy.forwardGap

#check HeunSpectralTrees.Energy.NextAngle
#print HeunSpectralTrees.Energy.NextAngle
#print axioms HeunSpectralTrees.Energy.NextAngle

#check HeunSpectralTrees.Energy.OrderedAngles.next_of_step
#print HeunSpectralTrees.Energy.OrderedAngles.next_of_step
#print axioms HeunSpectralTrees.Energy.OrderedAngles.next_of_step

#check HeunSpectralTrees.Energy.OrderedAngles.next_of_close
#print HeunSpectralTrees.Energy.OrderedAngles.next_of_close
#print axioms HeunSpectralTrees.Energy.OrderedAngles.next_of_close

#check HeunSpectralTrees.Selection.bothTips_norm
#print HeunSpectralTrees.Selection.bothTips_norm
#print axioms HeunSpectralTrees.Selection.bothTips_norm

#check HeunSpectralTrees.Selection.bothTips_ne
#print HeunSpectralTrees.Selection.bothTips_ne
#print axioms HeunSpectralTrees.Selection.bothTips_ne

#check HeunSpectralTrees.Selection.bothTips_pow
#print HeunSpectralTrees.Selection.bothTips_pow
#print axioms HeunSpectralTrees.Selection.bothTips_pow

#check HeunSpectralTrees.Selection.modelMap_power
#print HeunSpectralTrees.Selection.modelMap_power
#print axioms HeunSpectralTrees.Selection.modelMap_power

#check HeunSpectralTrees.Selection.modelMap_zero
#print HeunSpectralTrees.Selection.modelMap_zero
#print axioms HeunSpectralTrees.Selection.modelMap_zero

#check HeunSpectralTrees.Selection.modelMap_tip
#print HeunSpectralTrees.Selection.modelMap_tip
#print axioms HeunSpectralTrees.Selection.modelMap_tip

#check HeunSpectralTrees.Selection.modelMap_escape
#print HeunSpectralTrees.Selection.modelMap_escape
#print axioms HeunSpectralTrees.Selection.modelMap_escape

#check HeunSpectralTrees.Selection.HasSide
#print HeunSpectralTrees.Selection.HasSide
#print axioms HeunSpectralTrees.Selection.HasSide

#check HeunSpectralTrees.Selection.HasSide.near
#print HeunSpectralTrees.Selection.HasSide.near
#print axioms HeunSpectralTrees.Selection.HasSide.near

#check HeunSpectralTrees.Selection.HasSide.all_charts
#print HeunSpectralTrees.Selection.HasSide.all_charts
#print axioms HeunSpectralTrees.Selection.HasSide.all_charts

#check HeunSpectralTrees.Selection.HasSide.unique
#print HeunSpectralTrees.Selection.HasSide.unique
#print axioms HeunSpectralTrees.Selection.HasSide.unique

#check HeunSpectralTrees.Selection.AdjacentPair.has_side
#print HeunSpectralTrees.Selection.AdjacentPair.has_side
#print axioms HeunSpectralTrees.Selection.AdjacentPair.has_side

#check HeunSpectralTrees.Finite.Low.Five.stock_prod
#print HeunSpectralTrees.Finite.Low.Five.stock_prod
#print axioms HeunSpectralTrees.Finite.Low.Five.stock_prod

#check HeunSpectralTrees.Finite.Low.Five.body_prefix
#print HeunSpectralTrees.Finite.Low.Five.body_prefix
#print axioms HeunSpectralTrees.Finite.Low.Five.body_prefix

#check HeunSpectralTrees.Finite.Low.Five.body_scale
#print HeunSpectralTrees.Finite.Low.Five.body_scale
#print axioms HeunSpectralTrees.Finite.Low.Five.body_scale

#check HeunSpectralTrees.Finite.Low.Five.view_integrable
#print HeunSpectralTrees.Finite.Low.Five.view_integrable
#print axioms HeunSpectralTrees.Finite.Low.Five.view_integrable

#check HeunSpectralTrees.Finite.Low.Five.body_integrable
#print HeunSpectralTrees.Finite.Low.Five.body_integrable
#print axioms HeunSpectralTrees.Finite.Low.Five.body_integrable

#check HeunSpectralTrees.Finite.Low.Five.value_scaled
#print HeunSpectralTrees.Finite.Low.Five.value_scaled
#print axioms HeunSpectralTrees.Finite.Low.Five.value_scaled

#check HeunSpectralTrees.Finite.Low.normalized_hull
#print HeunSpectralTrees.Finite.Low.normalized_hull
#print axioms HeunSpectralTrees.Finite.Low.normalized_hull

#check HeunSpectralTrees.Finite.Low.LiftAxes
#print HeunSpectralTrees.Finite.Low.LiftAxes
#print axioms HeunSpectralTrees.Finite.Low.LiftAxes

#check HeunSpectralTrees.Finite.Low.axes_weight
#print HeunSpectralTrees.Finite.Low.axes_weight
#print axioms HeunSpectralTrees.Finite.Low.axes_weight

#check HeunSpectralTrees.Finite.Low.speed_phase
#print HeunSpectralTrees.Finite.Low.speed_phase
#print axioms HeunSpectralTrees.Finite.Low.speed_phase

#check HeunSpectralTrees.Finite.Low.physical_path
#print HeunSpectralTrees.Finite.Low.physical_path
#print axioms HeunSpectralTrees.Finite.Low.physical_path

#check HeunSpectralTrees.Finite.Model.half_eq
#print HeunSpectralTrees.Finite.Model.half_eq
#print axioms HeunSpectralTrees.Finite.Model.half_eq

#check HeunSpectralTrees.Finite.Model.tip_pos
#print HeunSpectralTrees.Finite.Model.tip_pos
#print axioms HeunSpectralTrees.Finite.Model.tip_pos

#check HeunSpectralTrees.Finite.Model.tip_im
#print HeunSpectralTrees.Finite.Model.tip_im
#print axioms HeunSpectralTrees.Finite.Model.tip_im

#check HeunSpectralTrees.Finite.Model.half_open
#print HeunSpectralTrees.Finite.Model.half_open
#print axioms HeunSpectralTrees.Finite.Model.half_open

#check HeunSpectralTrees.Finite.Model.half_convex
#print HeunSpectralTrees.Finite.Model.half_convex
#print axioms HeunSpectralTrees.Finite.Model.half_convex

#check HeunSpectralTrees.Finite.Model.model_convex
#print HeunSpectralTrees.Finite.Model.model_convex
#print axioms HeunSpectralTrees.Finite.Model.model_convex

#check HeunSpectralTrees.Finite.Model.model_base
#print HeunSpectralTrees.Finite.Model.model_base
#print axioms HeunSpectralTrees.Finite.Model.model_base

#check HeunSpectralTrees.Finite.Model.model_grid
#print HeunSpectralTrees.Finite.Model.model_grid
#print axioms HeunSpectralTrees.Finite.Model.model_grid

#check HeunSpectralTrees.Finite.Model.model_edge
#print HeunSpectralTrees.Finite.Model.model_edge
#print axioms HeunSpectralTrees.Finite.Model.model_edge

#check HeunSpectralTrees.Finite.Model.model_roof
#print HeunSpectralTrees.Finite.Model.model_roof
#print axioms HeunSpectralTrees.Finite.Model.model_roof

#check HeunSpectralTrees.Finite.Model.model_tip
#print HeunSpectralTrees.Finite.Model.model_tip
#print axioms HeunSpectralTrees.Finite.Model.model_tip

#check HeunSpectralTrees.Finite.Model.half_sub
#print HeunSpectralTrees.Finite.Model.half_sub
#print axioms HeunSpectralTrees.Finite.Model.half_sub

#check HeunSpectralTrees.Finite.Model.half_upper
#print HeunSpectralTrees.Finite.Model.half_upper
#print axioms HeunSpectralTrees.Finite.Model.half_upper

#check HeunSpectralTrees.Finite.Model.near_zero
#print HeunSpectralTrees.Finite.Model.near_zero
#print axioms HeunSpectralTrees.Finite.Model.near_zero

#check HeunSpectralTrees.Finite.Model.near_end
#print HeunSpectralTrees.Finite.Model.near_end
#print axioms HeunSpectralTrees.Finite.Model.near_end

#check HeunSpectralTrees.LowRadial.rotate_axes
#print HeunSpectralTrees.LowRadial.rotate_axes
#print axioms HeunSpectralTrees.LowRadial.rotate_axes

#check HeunSpectralTrees.WidthClosure.normalized_limit
#print HeunSpectralTrees.WidthClosure.normalized_limit
#print axioms HeunSpectralTrees.WidthClosure.normalized_limit

#check HeunSpectralTrees.WidthClosure.normalized_subseq
#print HeunSpectralTrees.WidthClosure.normalized_subseq
#print axioms HeunSpectralTrees.WidthClosure.normalized_subseq

#check HeunSpectralTrees.LowContact.Motion.Broken.Sample
#print HeunSpectralTrees.LowContact.Motion.Broken.Sample
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Sample

#check HeunSpectralTrees.LowContact.Motion.Broken.Rotation
#print HeunSpectralTrees.LowContact.Motion.Broken.Rotation
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Rotation

#check HeunSpectralTrees.LowContact.Motion.Broken.Rotation.bound
#print HeunSpectralTrees.LowContact.Motion.Broken.Rotation.bound
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Rotation.bound

#check HeunSpectralTrees.LowContact.Motion.Broken.rotation_interval
#print HeunSpectralTrees.LowContact.Motion.Broken.rotation_interval
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.rotation_interval

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.rotations
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.rotations
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.rotations

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.jump_bound
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.jump_bound
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.jump_bound

#check HeunSpectralTrees.Geometry.RootExpansion
#print HeunSpectralTrees.Geometry.RootExpansion
#print axioms HeunSpectralTrees.Geometry.RootExpansion

#check HeunSpectralTrees.Geometry.root_expansion
#print HeunSpectralTrees.Geometry.root_expansion
#print axioms HeunSpectralTrees.Geometry.root_expansion

#check HeunSpectralTrees.Geometry.RootExpansion.realized
#print HeunSpectralTrees.Geometry.RootExpansion.realized
#print axioms HeunSpectralTrees.Geometry.RootExpansion.realized

#check HeunSpectralTrees.Energy.NextAngle.kernel
#print HeunSpectralTrees.Energy.NextAngle.kernel
#print axioms HeunSpectralTrees.Energy.NextAngle.kernel

#check HeunSpectralTrees.Energy.tipModel
#print HeunSpectralTrees.Energy.tipModel
#print axioms HeunSpectralTrees.Energy.tipModel

#check HeunSpectralTrees.Energy.endModel
#print HeunSpectralTrees.Energy.endModel
#print axioms HeunSpectralTrees.Energy.endModel

#check HeunSpectralTrees.Energy.NextAngle.model
#print HeunSpectralTrees.Energy.NextAngle.model
#print axioms HeunSpectralTrees.Energy.NextAngle.model

#check HeunSpectralTrees.Energy.Follows.model
#print HeunSpectralTrees.Energy.Follows.model
#print axioms HeunSpectralTrees.Energy.Follows.model

#check HeunSpectralTrees.Selection.bothTips_off_real
#print HeunSpectralTrees.Selection.bothTips_off_real
#print axioms HeunSpectralTrees.Selection.bothTips_off_real

#check HeunSpectralTrees.Selection.modelMap_on_line
#print HeunSpectralTrees.Selection.modelMap_on_line
#print axioms HeunSpectralTrees.Selection.modelMap_on_line

#check HeunSpectralTrees.Selection.HasSide.from_band
#print HeunSpectralTrees.Selection.HasSide.from_band
#print axioms HeunSpectralTrees.Selection.HasSide.from_band

#check HeunSpectralTrees.Finite.Low.Five.back_step
#print HeunSpectralTrees.Finite.Low.Five.back_step
#print axioms HeunSpectralTrees.Finite.Low.Five.back_step

#check HeunSpectralTrees.Finite.Low.Five.multipliers
#print HeunSpectralTrees.Finite.Low.Five.multipliers
#print axioms HeunSpectralTrees.Finite.Low.Five.multipliers

#check HeunSpectralTrees.Finite.Low.Five.straight
#print HeunSpectralTrees.Finite.Low.Five.straight
#print axioms HeunSpectralTrees.Finite.Low.Five.straight

#check HeunSpectralTrees.Finite.Low.Five.switched
#print HeunSpectralTrees.Finite.Low.Five.switched
#print axioms HeunSpectralTrees.Finite.Low.Five.switched

#check HeunSpectralTrees.Finite.Model.power_cont
#print HeunSpectralTrees.Finite.Model.power_cont
#print axioms HeunSpectralTrees.Finite.Model.power_cont

#check HeunSpectralTrees.Finite.Model.tip_arg
#print HeunSpectralTrees.Finite.Model.tip_arg
#print axioms HeunSpectralTrees.Finite.Model.tip_arg

#check HeunSpectralTrees.Finite.Model.tip_ne
#print HeunSpectralTrees.Finite.Model.tip_ne
#print axioms HeunSpectralTrees.Finite.Model.tip_ne

#check HeunSpectralTrees.Finite.Model.closed_cone
#print HeunSpectralTrees.Finite.Model.closed_cone
#print axioms HeunSpectralTrees.Finite.Model.closed_cone

#check HeunSpectralTrees.Finite.Model.upper_cone
#print HeunSpectralTrees.Finite.Model.upper_cone
#print axioms HeunSpectralTrees.Finite.Model.upper_cone

#check HeunSpectralTrees.Finite.Model.tip_cut
#print HeunSpectralTrees.Finite.Model.tip_cut
#print axioms HeunSpectralTrees.Finite.Model.tip_cut

#check HeunSpectralTrees.WidthClosure.Realizes
#print HeunSpectralTrees.WidthClosure.Realizes
#print axioms HeunSpectralTrees.WidthClosure.Realizes

#check HeunSpectralTrees.WidthClosure.realizing_subseq
#print HeunSpectralTrees.WidthClosure.realizing_subseq
#print axioms HeunSpectralTrees.WidthClosure.realizing_subseq

#check HeunSpectralTrees.WidthClosure.closed_ends
#print HeunSpectralTrees.WidthClosure.closed_ends
#print axioms HeunSpectralTrees.WidthClosure.closed_ends

#check HeunSpectralTrees.WidthClosure.continuous_invariant
#print HeunSpectralTrees.WidthClosure.continuous_invariant
#print axioms HeunSpectralTrees.WidthClosure.continuous_invariant

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.toward_end
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.toward_end
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.toward_end

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.toward_start
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.toward_start
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.toward_start

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.increase
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.increase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.increase

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.decrease
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.decrease
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.decrease

#check HeunSpectralTrees.Geometry.branchRate
#print HeunSpectralTrees.Geometry.branchRate
#print axioms HeunSpectralTrees.Geometry.branchRate

#check HeunSpectralTrees.Geometry.rootBranch_an
#print HeunSpectralTrees.Geometry.rootBranch_an
#print axioms HeunSpectralTrees.Geometry.rootBranch_an

#check HeunSpectralTrees.Geometry.RootExpansion.branch_analytic
#print HeunSpectralTrees.Geometry.RootExpansion.branch_analytic
#print axioms HeunSpectralTrees.Geometry.RootExpansion.branch_analytic

#check HeunSpectralTrees.Geometry.branchScale_polar
#print HeunSpectralTrees.Geometry.branchScale_polar
#print axioms HeunSpectralTrees.Geometry.branchScale_polar

#check HeunSpectralTrees.Geometry.branchScale_one
#print HeunSpectralTrees.Geometry.branchScale_one
#print axioms HeunSpectralTrees.Geometry.branchScale_one

#check HeunSpectralTrees.Geometry.complex_dslope
#print HeunSpectralTrees.Geometry.complex_dslope
#print axioms HeunSpectralTrees.Geometry.complex_dslope

#check HeunSpectralTrees.Geometry.analytic_dslope_limit
#print HeunSpectralTrees.Geometry.analytic_dslope_limit
#print axioms HeunSpectralTrees.Geometry.analytic_dslope_limit

#check HeunSpectralTrees.Energy.circular_homogeneous
#print HeunSpectralTrees.Energy.circular_homogeneous
#print axioms HeunSpectralTrees.Energy.circular_homogeneous

#check HeunSpectralTrees.Energy.model_unique
#print HeunSpectralTrees.Energy.model_unique
#print axioms HeunSpectralTrees.Energy.model_unique

#check HeunSpectralTrees.Selection.AdjacentPair.correct_side
#print HeunSpectralTrees.Selection.AdjacentPair.correct_side
#print axioms HeunSpectralTrees.Selection.AdjacentPair.correct_side

#check HeunSpectralTrees.Selection.AdjacentPair.chart_side
#print HeunSpectralTrees.Selection.AdjacentPair.chart_side
#print axioms HeunSpectralTrees.Selection.AdjacentPair.chart_side

#check HeunSpectralTrees.Finite.Low.Five.prescribed_values
#print HeunSpectralTrees.Finite.Low.Five.prescribed_values
#print axioms HeunSpectralTrees.Finite.Low.Five.prescribed_values

#check HeunSpectralTrees.Finite.Model.upper_def
#print HeunSpectralTrees.Finite.Model.upper_def
#print axioms HeunSpectralTrees.Finite.Model.upper_def

#check HeunSpectralTrees.Finite.Model.reflect_closed
#print HeunSpectralTrees.Finite.Model.reflect_closed
#print axioms HeunSpectralTrees.Finite.Model.reflect_closed

#check HeunSpectralTrees.Finite.Model.reflect_side
#print HeunSpectralTrees.Finite.Model.reflect_side
#print axioms HeunSpectralTrees.Finite.Model.reflect_side

#check HeunSpectralTrees.Finite.Model.reflect_map
#print HeunSpectralTrees.Finite.Model.reflect_map
#print axioms HeunSpectralTrees.Finite.Model.reflect_map

#check HeunSpectralTrees.Finite.Model.map_im
#print HeunSpectralTrees.Finite.Model.map_im
#print axioms HeunSpectralTrees.Finite.Model.map_im

#check HeunSpectralTrees.Finite.Model.open_im
#print HeunSpectralTrees.Finite.Model.open_im
#print axioms HeunSpectralTrees.Finite.Model.open_im

#check HeunSpectralTrees.Finite.Model.map_im_lower
#print HeunSpectralTrees.Finite.Model.map_im_lower
#print axioms HeunSpectralTrees.Finite.Model.map_im_lower

#check HeunSpectralTrees.Finite.Model.open_im_lower
#print HeunSpectralTrees.Finite.Model.open_im_lower
#print axioms HeunSpectralTrees.Finite.Model.open_im_lower

#check HeunSpectralTrees.Finite.Model.separate
#print HeunSpectralTrees.Finite.Model.separate
#print axioms HeunSpectralTrees.Finite.Model.separate

#check HeunSpectralTrees.Finite.Model.inverse_upper
#print HeunSpectralTrees.Finite.Model.inverse_upper
#print axioms HeunSpectralTrees.Finite.Model.inverse_upper

#check HeunSpectralTrees.Finite.Model.injective_upper
#print HeunSpectralTrees.Finite.Model.injective_upper
#print axioms HeunSpectralTrees.Finite.Model.injective_upper

#check HeunSpectralTrees.Finite.Model.injective
#print HeunSpectralTrees.Finite.Model.injective
#print axioms HeunSpectralTrees.Finite.Model.injective

#check HeunSpectralTrees.WidthClosure.chamber_limit
#print HeunSpectralTrees.WidthClosure.chamber_limit
#print axioms HeunSpectralTrees.WidthClosure.chamber_limit

#check HeunSpectralTrees.WidthClosure.face_section
#print HeunSpectralTrees.WidthClosure.face_section
#print axioms HeunSpectralTrees.WidthClosure.face_section

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.no_crossing
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.no_crossing
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.no_crossing

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.crossing_le
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.crossing_le
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.crossing_le

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.force_rear
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.force_rear
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.force_rear

#check HeunSpectralTrees.LowContact.Motion.Broken.Face.force_front
#print HeunSpectralTrees.LowContact.Motion.Broken.Face.force_front
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Face.force_front

#check HeunSpectralTrees.Geometry.logLeading
#print HeunSpectralTrees.Geometry.logLeading
#print axioms HeunSpectralTrees.Geometry.logLeading

#check HeunSpectralTrees.Geometry.log_ray_zero
#print HeunSpectralTrees.Geometry.log_ray_zero
#print axioms HeunSpectralTrees.Geometry.log_ray_zero

#check HeunSpectralTrees.Geometry.log_coefficient_limit
#print HeunSpectralTrees.Geometry.log_coefficient_limit
#print axioms HeunSpectralTrees.Geometry.log_coefficient_limit

#check HeunSpectralTrees.Geometry.RootExpansion.log_deviation
#print HeunSpectralTrees.Geometry.RootExpansion.log_deviation
#print axioms HeunSpectralTrees.Geometry.RootExpansion.log_deviation

#check HeunSpectralTrees.Geometry.radialTerm
#print HeunSpectralTrees.Geometry.radialTerm
#print axioms HeunSpectralTrees.Geometry.radialTerm

#check HeunSpectralTrees.Geometry.RootExpansion.power_deviation
#print HeunSpectralTrees.Geometry.RootExpansion.power_deviation
#print axioms HeunSpectralTrees.Geometry.RootExpansion.power_deviation

#check HeunSpectralTrees.Geometry.rayLog_shift
#print HeunSpectralTrees.Geometry.rayLog_shift
#print axioms HeunSpectralTrees.Geometry.rayLog_shift

#check HeunSpectralTrees.Geometry.rootBranch_shift
#print HeunSpectralTrees.Geometry.rootBranch_shift
#print axioms HeunSpectralTrees.Geometry.rootBranch_shift

#check HeunSpectralTrees.Geometry.exp_angularRate
#print HeunSpectralTrees.Geometry.exp_angularRate
#print axioms HeunSpectralTrees.Geometry.exp_angularRate

#check HeunSpectralTrees.Geometry.annularValue_shift
#print HeunSpectralTrees.Geometry.annularValue_shift
#print axioms HeunSpectralTrees.Geometry.annularValue_shift

#check HeunSpectralTrees.Geometry.MatchesInterior.residue
#print HeunSpectralTrees.Geometry.MatchesInterior.residue
#print axioms HeunSpectralTrees.Geometry.MatchesInterior.residue

#check HeunSpectralTrees.Energy.boundary_values
#print HeunSpectralTrees.Energy.boundary_values
#print axioms HeunSpectralTrees.Energy.boundary_values

#check HeunSpectralTrees.Energy.discrete_energy
#print HeunSpectralTrees.Energy.discrete_energy
#print axioms HeunSpectralTrees.Energy.discrete_energy

#check HeunSpectralTrees.Selection.AdjacentPair.border
#print HeunSpectralTrees.Selection.AdjacentPair.border
#print axioms HeunSpectralTrees.Selection.AdjacentPair.border

#check HeunSpectralTrees.Selection.flatImage.pull
#print HeunSpectralTrees.Selection.flatImage.pull
#print axioms HeunSpectralTrees.Selection.flatImage.pull

#check HeunSpectralTrees.Selection.SectorDevelopment.radius_pull
#print HeunSpectralTrees.Selection.SectorDevelopment.radius_pull
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.radius_pull

#check HeunSpectralTrees.Finite.Low.Five.Clear
#print HeunSpectralTrees.Finite.Low.Five.Clear
#print axioms HeunSpectralTrees.Finite.Low.Five.Clear

#check HeunSpectralTrees.Finite.Low.Five.permute_prod
#print HeunSpectralTrees.Finite.Low.Five.permute_prod
#print axioms HeunSpectralTrees.Finite.Low.Five.permute_prod

#check HeunSpectralTrees.Finite.Low.Five.value_clear
#print HeunSpectralTrees.Finite.Low.Five.value_clear
#print axioms HeunSpectralTrees.Finite.Low.Five.value_clear

#check HeunSpectralTrees.Finite.Low.Five.separated
#print HeunSpectralTrees.Finite.Low.Five.separated
#print axioms HeunSpectralTrees.Finite.Low.Five.separated

#check HeunSpectralTrees.Finite.Model.same_edge
#print HeunSpectralTrees.Finite.Model.same_edge
#print axioms HeunSpectralTrees.Finite.Model.same_edge

#check HeunSpectralTrees.Finite.Model.along_edge
#print HeunSpectralTrees.Finite.Model.along_edge
#print axioms HeunSpectralTrees.Finite.Model.along_edge

#check HeunSpectralTrees.Finite.Model.along_roof
#print HeunSpectralTrees.Finite.Model.along_roof
#print axioms HeunSpectralTrees.Finite.Model.along_roof

#check HeunSpectralTrees.Finite.Model.root
#print HeunSpectralTrees.Finite.Model.root
#print axioms HeunSpectralTrees.Finite.Model.root

#check HeunSpectralTrees.Finite.Model.root_cone
#print HeunSpectralTrees.Finite.Model.root_cone
#print axioms HeunSpectralTrees.Finite.Model.root_cone

#check HeunSpectralTrees.Finite.Model.unfold_value
#print HeunSpectralTrees.Finite.Model.unfold_value
#print axioms HeunSpectralTrees.Finite.Model.unfold_value

#check HeunSpectralTrees.Finite.Model.upper_image
#print HeunSpectralTrees.Finite.Model.upper_image
#print axioms HeunSpectralTrees.Finite.Model.upper_image

#check HeunSpectralTrees.Finite.Model.slope_cut
#print HeunSpectralTrees.Finite.Model.slope_cut
#print axioms HeunSpectralTrees.Finite.Model.slope_cut

#check HeunSpectralTrees.Finite.Model.slit
#print HeunSpectralTrees.Finite.Model.slit
#print axioms HeunSpectralTrees.Finite.Model.slit

#check HeunSpectralTrees.Finite.Model.cont
#print HeunSpectralTrees.Finite.Model.cont
#print axioms HeunSpectralTrees.Finite.Model.cont

#check HeunSpectralTrees.Finite.Model.regular
#print HeunSpectralTrees.Finite.Model.regular
#print axioms HeunSpectralTrees.Finite.Model.regular

#check HeunSpectralTrees.WidthClosure.label_ends
#print HeunSpectralTrees.WidthClosure.label_ends
#print axioms HeunSpectralTrees.WidthClosure.label_ends

#check HeunSpectralTrees.WidthClosure.log_motion
#print HeunSpectralTrees.WidthClosure.log_motion
#print axioms HeunSpectralTrees.WidthClosure.log_motion

#check HeunSpectralTrees.LowContact.Motion.Broken.entry_left
#print HeunSpectralTrees.LowContact.Motion.Broken.entry_left
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.entry_left

#check HeunSpectralTrees.LowContact.Motion.Broken.entry_right
#print HeunSpectralTrees.LowContact.Motion.Broken.entry_right
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.entry_right

#check HeunSpectralTrees.Geometry.heightScale
#print HeunSpectralTrees.Geometry.heightScale
#print axioms HeunSpectralTrees.Geometry.heightScale

#check HeunSpectralTrees.Geometry.heightFactor
#print HeunSpectralTrees.Geometry.heightFactor
#print axioms HeunSpectralTrees.Geometry.heightFactor

#check HeunSpectralTrees.Geometry.root_exponent_le
#print HeunSpectralTrees.Geometry.root_exponent_le
#print axioms HeunSpectralTrees.Geometry.root_exponent_le

#check HeunSpectralTrees.Geometry.root_exponent_simple
#print HeunSpectralTrees.Geometry.root_exponent_simple
#print axioms HeunSpectralTrees.Geometry.root_exponent_simple

#check HeunSpectralTrees.Geometry.root_exponent_one_iff
#print HeunSpectralTrees.Geometry.root_exponent_one_iff
#print axioms HeunSpectralTrees.Geometry.root_exponent_one_iff

#check HeunSpectralTrees.Geometry.scale_log_top
#print HeunSpectralTrees.Geometry.scale_log_top
#print axioms HeunSpectralTrees.Geometry.scale_log_top

#check HeunSpectralTrees.Geometry.heightFactor_pos
#print HeunSpectralTrees.Geometry.heightFactor_pos
#print axioms HeunSpectralTrees.Geometry.heightFactor_pos

#check HeunSpectralTrees.Geometry.heightScale_pos
#print HeunSpectralTrees.Geometry.heightScale_pos
#print axioms HeunSpectralTrees.Geometry.heightScale_pos

#check HeunSpectralTrees.Geometry.heightScale_dominates
#print HeunSpectralTrees.Geometry.heightScale_dominates
#print axioms HeunSpectralTrees.Geometry.heightScale_dominates

#check HeunSpectralTrees.Geometry.logStrip
#print HeunSpectralTrees.Geometry.logStrip
#print axioms HeunSpectralTrees.Geometry.logStrip

#check HeunSpectralTrees.Geometry.logStrip_iff
#print HeunSpectralTrees.Geometry.logStrip_iff
#print axioms HeunSpectralTrees.Geometry.logStrip_iff

#check HeunSpectralTrees.Geometry.RootExpansion.strip_dilation
#print HeunSpectralTrees.Geometry.RootExpansion.strip_dilation
#print axioms HeunSpectralTrees.Geometry.RootExpansion.strip_dilation

#check HeunSpectralTrees.Geometry.RootExpansion.strip_residue
#print HeunSpectralTrees.Geometry.RootExpansion.strip_residue
#print axioms HeunSpectralTrees.Geometry.RootExpansion.strip_residue

#check HeunSpectralTrees.Energy.kernel_zero
#print HeunSpectralTrees.Energy.kernel_zero
#print axioms HeunSpectralTrees.Energy.kernel_zero

#check HeunSpectralTrees.Energy.kernel_return
#print HeunSpectralTrees.Energy.kernel_return
#print axioms HeunSpectralTrees.Energy.kernel_return

#check HeunSpectralTrees.Energy.distinct_rayMoment
#print HeunSpectralTrees.Energy.distinct_rayMoment
#print axioms HeunSpectralTrees.Energy.distinct_rayMoment

#check HeunSpectralTrees.Energy.active_at_tie
#print HeunSpectralTrees.Energy.active_at_tie
#print axioms HeunSpectralTrees.Energy.active_at_tie

#check HeunSpectralTrees.Selection.SingleFibre
#print HeunSpectralTrees.Selection.SingleFibre
#print axioms HeunSpectralTrees.Selection.SingleFibre

#check HeunSpectralTrees.Selection.ProperChart
#print HeunSpectralTrees.Selection.ProperChart
#print axioms HeunSpectralTrees.Selection.ProperChart

#check HeunSpectralTrees.Selection.ProperChart.control
#print HeunSpectralTrees.Selection.ProperChart.control
#print axioms HeunSpectralTrees.Selection.ProperChart.control

#check HeunSpectralTrees.Selection.ProperChart.inverse
#print HeunSpectralTrees.Selection.ProperChart.inverse
#print axioms HeunSpectralTrees.Selection.ProperChart.inverse

#check HeunSpectralTrees.Selection.ProperChart.surround
#print HeunSpectralTrees.Selection.ProperChart.surround
#print axioms HeunSpectralTrees.Selection.ProperChart.surround

#check HeunSpectralTrees.Selection.exp_leftEnd
#print HeunSpectralTrees.Selection.exp_leftEnd
#print axioms HeunSpectralTrees.Selection.exp_leftEnd

#check HeunSpectralTrees.Selection.ApexLines.radius_model
#print HeunSpectralTrees.Selection.ApexLines.radius_model
#print axioms HeunSpectralTrees.Selection.ApexLines.radius_model

#check HeunSpectralTrees.Selection.AdjacentPair.radius_apex
#print HeunSpectralTrees.Selection.AdjacentPair.radius_apex
#print axioms HeunSpectralTrees.Selection.AdjacentPair.radius_apex

#check HeunSpectralTrees.Selection.AdjacentPair.seam_chart
#print HeunSpectralTrees.Selection.AdjacentPair.seam_chart
#print axioms HeunSpectralTrees.Selection.AdjacentPair.seam_chart

#check HeunSpectralTrees.Selection.AdjacentPair.radius_seam
#print HeunSpectralTrees.Selection.AdjacentPair.radius_seam
#print axioms HeunSpectralTrees.Selection.AdjacentPair.radius_seam

#check HeunSpectralTrees.Selection.constant_root_ratio
#print HeunSpectralTrees.Selection.constant_root_ratio
#print axioms HeunSpectralTrees.Selection.constant_root_ratio

#check HeunSpectralTrees.Selection.OneLowerSide.of_flat
#print HeunSpectralTrees.Selection.OneLowerSide.of_flat
#print axioms HeunSpectralTrees.Selection.OneLowerSide.of_flat

#check HeunSpectralTrees.Finite.Low.Five.Closed.value_A
#print HeunSpectralTrees.Finite.Low.Five.Closed.value_A
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.value_A

#check HeunSpectralTrees.Finite.Low.Five.Closed.value_Z
#print HeunSpectralTrees.Finite.Low.Five.Closed.value_Z
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.value_Z

#check HeunSpectralTrees.Finite.Low.Five.Closed.value_Y
#print HeunSpectralTrees.Finite.Low.Five.Closed.value_Y
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.value_Y

#check HeunSpectralTrees.Finite.Low.Five.Closed.value_B
#print HeunSpectralTrees.Finite.Low.Five.Closed.value_B
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.value_B

#check HeunSpectralTrees.Finite.Model.base_avoid
#print HeunSpectralTrees.Finite.Model.base_avoid
#print axioms HeunSpectralTrees.Finite.Model.base_avoid

#check HeunSpectralTrees.WidthClosure.realizes_of_ends
#print HeunSpectralTrees.WidthClosure.realizes_of_ends
#print axioms HeunSpectralTrees.WidthClosure.realizes_of_ends

#check HeunSpectralTrees.WidthClosure.local_realization
#print HeunSpectralTrees.WidthClosure.local_realization
#print axioms HeunSpectralTrees.WidthClosure.local_realization

#check HeunSpectralTrees.WidthClosure.open_ends
#print HeunSpectralTrees.WidthClosure.open_ends
#print axioms HeunSpectralTrees.WidthClosure.open_ends

#check HeunSpectralTrees.WidthClosure.all_ends
#print HeunSpectralTrees.WidthClosure.all_ends
#print axioms HeunSpectralTrees.WidthClosure.all_ends

#check HeunSpectralTrees.LowContact.Motion.Broken.transportExponent
#print HeunSpectralTrees.LowContact.Motion.Broken.transportExponent
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.transportExponent

#check HeunSpectralTrees.LowContact.Motion.Broken.base_change
#print HeunSpectralTrees.LowContact.Motion.Broken.base_change
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.base_change

#check HeunSpectralTrees.LowContact.Motion.Broken.normal_change
#print HeunSpectralTrees.LowContact.Motion.Broken.normal_change
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.normal_change

#check HeunSpectralTrees.LowContact.Motion.Broken.phase_normal
#print HeunSpectralTrees.LowContact.Motion.Broken.phase_normal
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.phase_normal

#check HeunSpectralTrees.LowContact.Motion.Broken.lift_step
#print HeunSpectralTrees.LowContact.Motion.Broken.lift_step
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.lift_step

#check HeunSpectralTrees.Geometry.circularResidue
#print HeunSpectralTrees.Geometry.circularResidue
#print axioms HeunSpectralTrees.Geometry.circularResidue

#check HeunSpectralTrees.Geometry.slitDensity
#print HeunSpectralTrees.Geometry.slitDensity
#print axioms HeunSpectralTrees.Geometry.slitDensity

#check HeunSpectralTrees.Geometry.RootExpansion.circular_residue
#print HeunSpectralTrees.Geometry.RootExpansion.circular_residue
#print axioms HeunSpectralTrees.Geometry.RootExpansion.circular_residue

#check HeunSpectralTrees.Geometry.angularTerm
#print HeunSpectralTrees.Geometry.angularTerm
#print axioms HeunSpectralTrees.Geometry.angularTerm

#check HeunSpectralTrees.Geometry.scaled_additive
#print HeunSpectralTrees.Geometry.scaled_additive
#print axioms HeunSpectralTrees.Geometry.scaled_additive

#check HeunSpectralTrees.Geometry.radialTerm_limit
#print HeunSpectralTrees.Geometry.radialTerm_limit
#print axioms HeunSpectralTrees.Geometry.radialTerm_limit

#check HeunSpectralTrees.Geometry.logLeading_limit
#print HeunSpectralTrees.Geometry.logLeading_limit
#print axioms HeunSpectralTrees.Geometry.logLeading_limit

#check HeunSpectralTrees.Geometry.RootExpansion.branch_limit
#print HeunSpectralTrees.Geometry.RootExpansion.branch_limit
#print axioms HeunSpectralTrees.Geometry.RootExpansion.branch_limit

#check HeunSpectralTrees.limit_from_multiplicity
#print HeunSpectralTrees.limit_from_multiplicity
#print axioms HeunSpectralTrees.limit_from_multiplicity

#check HeunSpectralTrees.limit_from_geometry
#print HeunSpectralTrees.limit_from_geometry
#print axioms HeunSpectralTrees.limit_from_geometry

#check HeunSpectralTrees.recovery_from_limit
#print HeunSpectralTrees.recovery_from_limit
#print axioms HeunSpectralTrees.recovery_from_limit

#check HeunSpectralTrees.support_from_limit
#print HeunSpectralTrees.support_from_limit
#print axioms HeunSpectralTrees.support_from_limit

#check HeunSpectralTrees.independent_of_lower_terms
#print HeunSpectralTrees.independent_of_lower_terms
#print axioms HeunSpectralTrees.independent_of_lower_terms

#check HeunSpectralTrees.Energy.rays_ne
#print HeunSpectralTrees.Energy.rays_ne
#print axioms HeunSpectralTrees.Energy.rays_ne

#check HeunSpectralTrees.Energy.triple_energy
#print HeunSpectralTrees.Energy.triple_energy
#print axioms HeunSpectralTrees.Energy.triple_energy

#check HeunSpectralTrees.Selection.closedRadius
#print HeunSpectralTrees.Selection.closedRadius
#print axioms HeunSpectralTrees.Selection.closedRadius

#check HeunSpectralTrees.Selection.SectorDevelopment.radius_inner
#print HeunSpectralTrees.Selection.SectorDevelopment.radius_inner
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.radius_inner

#check HeunSpectralTrees.Selection.AdjacentPair.radius_closed
#print HeunSpectralTrees.Selection.AdjacentPair.radius_closed
#print axioms HeunSpectralTrees.Selection.AdjacentPair.radius_closed

#check HeunSpectralTrees.Selection.AdjacentPair.radius_proper
#print HeunSpectralTrees.Selection.AdjacentPair.radius_proper
#print axioms HeunSpectralTrees.Selection.AdjacentPair.radius_proper

#check HeunSpectralTrees.Selection.ProperChart.frequently_single
#print HeunSpectralTrees.Selection.ProperChart.frequently_single
#print axioms HeunSpectralTrees.Selection.ProperChart.frequently_single

#check HeunSpectralTrees.Selection.ProperChart.single_over
#print HeunSpectralTrees.Selection.ProperChart.single_over
#print axioms HeunSpectralTrees.Selection.ProperChart.single_over

#check HeunSpectralTrees.Selection.SectorDevelopment.field_power
#print HeunSpectralTrees.Selection.SectorDevelopment.field_power
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.field_power

#check HeunSpectralTrees.Selection.SectorDevelopment.power_pull
#print HeunSpectralTrees.Selection.SectorDevelopment.power_pull
#print axioms HeunSpectralTrees.Selection.SectorDevelopment.power_pull

#check HeunSpectralTrees.Selection.initialWedge
#print HeunSpectralTrees.Selection.initialWedge
#print axioms HeunSpectralTrees.Selection.initialWedge

#check HeunSpectralTrees.Selection.flatGap_le_pi
#print HeunSpectralTrees.Selection.flatGap_le_pi
#print axioms HeunSpectralTrees.Selection.flatGap_le_pi

#check HeunSpectralTrees.Selection.initialWedge_open
#print HeunSpectralTrees.Selection.initialWedge_open
#print axioms HeunSpectralTrees.Selection.initialWedge_open

#check HeunSpectralTrees.Selection.initialWedge_convex
#print HeunSpectralTrees.Selection.initialWedge_convex
#print axioms HeunSpectralTrees.Selection.initialWedge_convex

#check HeunSpectralTrees.Selection.initialWedge_exp
#print HeunSpectralTrees.Selection.initialWedge_exp
#print axioms HeunSpectralTrees.Selection.initialWedge_exp

#check HeunSpectralTrees.Selection.initialWedge_log
#print HeunSpectralTrees.Selection.initialWedge_log
#print axioms HeunSpectralTrees.Selection.initialWedge_log

#check HeunSpectralTrees.Selection.initialWedge_closure
#print HeunSpectralTrees.Selection.initialWedge_closure
#print axioms HeunSpectralTrees.Selection.initialWedge_closure

#check HeunSpectralTrees.Selection.terminalSimplex
#print HeunSpectralTrees.Selection.terminalSimplex
#print axioms HeunSpectralTrees.Selection.terminalSimplex

#check HeunSpectralTrees.Selection.terminalSimplex_convex
#print HeunSpectralTrees.Selection.terminalSimplex_convex
#print axioms HeunSpectralTrees.Selection.terminalSimplex_convex

#check HeunSpectralTrees.Selection.prescribedEnds
#print HeunSpectralTrees.Selection.prescribedEnds
#print axioms HeunSpectralTrees.Selection.prescribedEnds

#check HeunSpectralTrees.Selection.continuous_prescribedEnds
#print HeunSpectralTrees.Selection.continuous_prescribedEnds
#print axioms HeunSpectralTrees.Selection.continuous_prescribedEnds

#check HeunSpectralTrees.Selection.tie_angles
#print HeunSpectralTrees.Selection.tie_angles
#print axioms HeunSpectralTrees.Selection.tie_angles

#check HeunSpectralTrees.Finite.Model.fold
#print HeunSpectralTrees.Finite.Model.fold
#print axioms HeunSpectralTrees.Finite.Model.fold

#check HeunSpectralTrees.Finite.Model.fold_cont
#print HeunSpectralTrees.Finite.Model.fold_cont
#print axioms HeunSpectralTrees.Finite.Model.fold_cont

#check HeunSpectralTrees.Finite.Model.fold_upper
#print HeunSpectralTrees.Finite.Model.fold_upper
#print axioms HeunSpectralTrees.Finite.Model.fold_upper

#check HeunSpectralTrees.Finite.Model.fold_lower
#print HeunSpectralTrees.Finite.Model.fold_lower
#print axioms HeunSpectralTrees.Finite.Model.fold_lower

#check HeunSpectralTrees.Finite.Model.fold_nonneg
#print HeunSpectralTrees.Finite.Model.fold_nonneg
#print axioms HeunSpectralTrees.Finite.Model.fold_nonneg

#check HeunSpectralTrees.Finite.Model.inverse_cont
#print HeunSpectralTrees.Finite.Model.inverse_cont
#print axioms HeunSpectralTrees.Finite.Model.inverse_cont

#check HeunSpectralTrees.Finite.Model.folded_image
#print HeunSpectralTrees.Finite.Model.folded_image
#print axioms HeunSpectralTrees.Finite.Model.folded_image

#check HeunSpectralTrees.Finite.Model.image_open
#print HeunSpectralTrees.Finite.Model.image_open
#print axioms HeunSpectralTrees.Finite.Model.image_open

#check HeunSpectralTrees.LowRadial.seam_closed
#print HeunSpectralTrees.LowRadial.seam_closed
#print axioms HeunSpectralTrees.LowRadial.seam_closed

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.later
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.later
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.later

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.span
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.span
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.span

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.small
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.small
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.small

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.outer
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.outer
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.outer

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.mid₁
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.mid₁
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.mid₁

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.mid₂
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.mid₂
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.mid₂

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.tail
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.tail
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.tail

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.cyclic
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.cyclic
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.cyclic

#check HeunSpectralTrees.Geometry.scaledHeight
#print HeunSpectralTrees.Geometry.scaledHeight
#print axioms HeunSpectralTrees.Geometry.scaledHeight

#check HeunSpectralTrees.Geometry.terminal_real
#print HeunSpectralTrees.Geometry.terminal_real
#print axioms HeunSpectralTrees.Geometry.terminal_real

#check HeunSpectralTrees.Geometry.SignedLimit.height
#print HeunSpectralTrees.Geometry.SignedLimit.height
#print axioms HeunSpectralTrees.Geometry.SignedLimit.height

#check HeunSpectralTrees.Periods.ordinaryPoint
#print HeunSpectralTrees.Periods.ordinaryPoint
#print axioms HeunSpectralTrees.Periods.ordinaryPoint

#check HeunSpectralTrees.Periods.pair_exists
#print HeunSpectralTrees.Periods.pair_exists
#print axioms HeunSpectralTrees.Periods.pair_exists

#check HeunSpectralTrees.Periods.rotation_on_edge
#print HeunSpectralTrees.Periods.rotation_on_edge
#print axioms HeunSpectralTrees.Periods.rotation_on_edge

#check HeunSpectralTrees.Periods.quartic_arm_period
#print HeunSpectralTrees.Periods.quartic_arm_period
#print axioms HeunSpectralTrees.Periods.quartic_arm_period

#check HeunSpectralTrees.compact_spectralTree
#print HeunSpectralTrees.compact_spectralTree
#print axioms HeunSpectralTrees.compact_spectralTree

#check HeunSpectralTrees.spectral_height_identity
#print HeunSpectralTrees.spectral_height_identity
#print axioms HeunSpectralTrees.spectral_height_identity

#check HeunSpectralTrees.area_zero_of_separation
#print HeunSpectralTrees.area_zero_of_separation
#print axioms HeunSpectralTrees.area_zero_of_separation

#check HeunSpectralTrees.Energy.three_gaps
#print HeunSpectralTrees.Energy.three_gaps
#print axioms HeunSpectralTrees.Energy.three_gaps

#check HeunSpectralTrees.Energy.exists_long_gap
#print HeunSpectralTrees.Energy.exists_long_gap
#print axioms HeunSpectralTrees.Energy.exists_long_gap

#check HeunSpectralTrees.Selection.AdjacentPair.open_sector
#print HeunSpectralTrees.Selection.AdjacentPair.open_sector
#print axioms HeunSpectralTrees.Selection.AdjacentPair.open_sector

#check HeunSpectralTrees.Selection.AdjacentPair.regular_interior
#print HeunSpectralTrees.Selection.AdjacentPair.regular_interior
#print axioms HeunSpectralTrees.Selection.AdjacentPair.regular_interior

#check HeunSpectralTrees.Selection.AdjacentPair.lower_interior
#print HeunSpectralTrees.Selection.AdjacentPair.lower_interior
#print axioms HeunSpectralTrees.Selection.AdjacentPair.lower_interior

#check HeunSpectralTrees.Selection.bothTips_side
#print HeunSpectralTrees.Selection.bothTips_side
#print axioms HeunSpectralTrees.Selection.bothTips_side

#check HeunSpectralTrees.Selection.AdjacentPair.lower_seam
#print HeunSpectralTrees.Selection.AdjacentPair.lower_seam
#print axioms HeunSpectralTrees.Selection.AdjacentPair.lower_seam

#check HeunSpectralTrees.LowRadial.continuous_seams
#print HeunSpectralTrees.LowRadial.continuous_seams
#print axioms HeunSpectralTrees.LowRadial.continuous_seams

#check HeunSpectralTrees.LowContact.Motion.Broken.step_left
#print HeunSpectralTrees.LowContact.Motion.Broken.step_left
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.step_left

#check HeunSpectralTrees.LowContact.Motion.Broken.step_right
#print HeunSpectralTrees.LowContact.Motion.Broken.step_right
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.step_right

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_left
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_left
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_left

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_right
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_right
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_right

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.tight_middle
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.tight_middle
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.tight_middle

#check HeunSpectralTrees.Geometry.IsShortestRay.scaled_trial
#print HeunSpectralTrees.Geometry.IsShortestRay.scaled_trial
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.scaled_trial

#check HeunSpectralTrees.Geometry.relative_phase_limit
#print HeunSpectralTrees.Geometry.relative_phase_limit
#print axioms HeunSpectralTrees.Geometry.relative_phase_limit

#check HeunSpectralTrees.Periods.sides_of_pair
#print HeunSpectralTrees.Periods.sides_of_pair
#print axioms HeunSpectralTrees.Periods.sides_of_pair

#check HeunSpectralTrees.Periods.integral_at_ordinary_point
#print HeunSpectralTrees.Periods.integral_at_ordinary_point
#print axioms HeunSpectralTrees.Periods.integral_at_ordinary_point

#check HeunSpectralTrees.Periods.integral_off_tree
#print HeunSpectralTrees.Periods.integral_off_tree
#print axioms HeunSpectralTrees.Periods.integral_off_tree

#check HeunSpectralTrees.Periods.regular_edge_uncountable
#print HeunSpectralTrees.Periods.regular_edge_uncountable
#print axioms HeunSpectralTrees.Periods.regular_edge_uncountable

#check HeunSpectralTrees.Periods.unit_avoid_countable
#print HeunSpectralTrees.Periods.unit_avoid_countable
#print axioms HeunSpectralTrees.Periods.unit_avoid_countable

#check HeunSpectralTrees.Periods.rotation_misses_edge
#print HeunSpectralTrees.Periods.rotation_misses_edge
#print axioms HeunSpectralTrees.Periods.rotation_misses_edge

#check HeunSpectralTrees.active_pair_of_nondifferentiable
#print HeunSpectralTrees.active_pair_of_nondifferentiable
#print axioms HeunSpectralTrees.active_pair_of_nondifferentiable

#check HeunSpectralTrees.singular_envelope_dimension
#print HeunSpectralTrees.singular_envelope_dimension
#print axioms HeunSpectralTrees.singular_envelope_dimension

#check HeunSpectralTrees.spectral_tree_dimension
#print HeunSpectralTrees.spectral_tree_dimension
#print axioms HeunSpectralTrees.spectral_tree_dimension

#check HeunSpectralTrees.Energy.periodRatio
#print HeunSpectralTrees.Energy.periodRatio
#print axioms HeunSpectralTrees.Energy.periodRatio

#check HeunSpectralTrees.Energy.periodRatio_bound
#print HeunSpectralTrees.Energy.periodRatio_bound
#print axioms HeunSpectralTrees.Energy.periodRatio_bound

#check HeunSpectralTrees.Selection.wedgeTip_inside
#print HeunSpectralTrees.Selection.wedgeTip_inside
#print axioms HeunSpectralTrees.Selection.wedgeTip_inside

#check HeunSpectralTrees.Selection.log_leftEnd
#print HeunSpectralTrees.Selection.log_leftEnd
#print axioms HeunSpectralTrees.Selection.log_leftEnd

#check HeunSpectralTrees.Selection.wedge_slice
#print HeunSpectralTrees.Selection.wedge_slice
#print axioms HeunSpectralTrees.Selection.wedge_slice

#check HeunSpectralTrees.LowRadial.departure_labels
#print HeunSpectralTrees.LowRadial.departure_labels
#print axioms HeunSpectralTrees.LowRadial.departure_labels

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_open
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_open
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.middle_open

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.strict_bound
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.strict_bound
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.strict_bound

#check HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.impossible
#print HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.impossible
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.TwoFaces.impossible

#check HeunSpectralTrees.LowContact.Motion.Broken.single_four
#print HeunSpectralTrees.LowContact.Motion.Broken.single_four
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.single_four

#check HeunSpectralTrees.Periods.IntegralPeriod.congr
#print HeunSpectralTrees.Periods.IntegralPeriod.congr
#print axioms HeunSpectralTrees.Periods.IntegralPeriod.congr

#check HeunSpectralTrees.Periods.IntegralBranch.cut
#print HeunSpectralTrees.Periods.IntegralBranch.cut
#print axioms HeunSpectralTrees.Periods.IntegralBranch.cut

#check HeunSpectralTrees.Periods.RelativeIntegral
#print HeunSpectralTrees.Periods.RelativeIntegral
#print axioms HeunSpectralTrees.Periods.RelativeIntegral

#check HeunSpectralTrees.Periods.IntegralBranch.relative
#print HeunSpectralTrees.Periods.IntegralBranch.relative
#print axioms HeunSpectralTrees.Periods.IntegralBranch.relative

#check HeunSpectralTrees.Periods.RelativeIntegral.sub_cycle
#print HeunSpectralTrees.Periods.RelativeIntegral.sub_cycle
#print axioms HeunSpectralTrees.Periods.RelativeIntegral.sub_cycle

#check HeunSpectralTrees.Periods.RelativeIntegral.change
#print HeunSpectralTrees.Periods.RelativeIntegral.change
#print axioms HeunSpectralTrees.Periods.RelativeIntegral.change

#check HeunSpectralTrees.spectral_consequences
#print HeunSpectralTrees.spectral_consequences
#print axioms HeunSpectralTrees.spectral_consequences

#check HeunSpectralTrees.Transfer.momentBranch
#print HeunSpectralTrees.Transfer.momentBranch
#print axioms HeunSpectralTrees.Transfer.momentBranch

#check HeunSpectralTrees.Transfer.ratioBranch
#print HeunSpectralTrees.Transfer.ratioBranch
#print axioms HeunSpectralTrees.Transfer.ratioBranch

#check HeunSpectralTrees.Transfer.FirstVariation.moment
#print HeunSpectralTrees.Transfer.FirstVariation.moment
#print axioms HeunSpectralTrees.Transfer.FirstVariation.moment

#check HeunSpectralTrees.Transfer.analytic_momentBranch
#print HeunSpectralTrees.Transfer.analytic_momentBranch
#print axioms HeunSpectralTrees.Transfer.analytic_momentBranch

#check HeunSpectralTrees.Transfer.LongTriple
#print HeunSpectralTrees.Transfer.LongTriple
#print axioms HeunSpectralTrees.Transfer.LongTriple

#check HeunSpectralTrees.Transfer.LongTriple.distinct
#print HeunSpectralTrees.Transfer.LongTriple.distinct
#print axioms HeunSpectralTrees.Transfer.LongTriple.distinct

#check HeunSpectralTrees.Transfer.LongTriple.rotate
#print HeunSpectralTrees.Transfer.LongTriple.rotate
#print axioms HeunSpectralTrees.Transfer.LongTriple.rotate

#check HeunSpectralTrees.Transfer.analytic_ratio
#print HeunSpectralTrees.Transfer.analytic_ratio
#print axioms HeunSpectralTrees.Transfer.analytic_ratio

#check HeunSpectralTrees.Selection.AdjacentPair.lower_apex
#print HeunSpectralTrees.Selection.AdjacentPair.lower_apex
#print axioms HeunSpectralTrees.Selection.AdjacentPair.lower_apex

#check HeunSpectralTrees.LowRadial.SortedEnds
#print HeunSpectralTrees.LowRadial.SortedEnds
#print axioms HeunSpectralTrees.LowRadial.SortedEnds

#check HeunSpectralTrees.LowRadial.SortedEnds.injective
#print HeunSpectralTrees.LowRadial.SortedEnds.injective
#print axioms HeunSpectralTrees.LowRadial.SortedEnds.injective

#check HeunSpectralTrees.LowRadial.SortedEnds.one
#print HeunSpectralTrees.LowRadial.SortedEnds.one
#print axioms HeunSpectralTrees.LowRadial.SortedEnds.one

#check HeunSpectralTrees.LowRadial.SortedEnds.unit_norm
#print HeunSpectralTrees.LowRadial.SortedEnds.unit_norm
#print axioms HeunSpectralTrees.LowRadial.SortedEnds.unit_norm

#check HeunSpectralTrees.LowRadial.fan_from_ends
#print HeunSpectralTrees.LowRadial.fan_from_ends
#print axioms HeunSpectralTrees.LowRadial.fan_from_ends

#check HeunSpectralTrees.LowContact.Motion.Broken.fourth_phase
#print HeunSpectralTrees.LowContact.Motion.Broken.fourth_phase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.fourth_phase

#check HeunSpectralTrees.LowContact.Motion.Broken.weightedBase
#print HeunSpectralTrees.LowContact.Motion.Broken.weightedBase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.weightedBase

#check HeunSpectralTrees.LowContact.Motion.Broken.weightedBase_ne
#print HeunSpectralTrees.LowContact.Motion.Broken.weightedBase_ne
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.weightedBase_ne

#check HeunSpectralTrees.LowContact.Motion.Broken.tiedBase
#print HeunSpectralTrees.LowContact.Motion.Broken.tiedBase
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.tiedBase

#check HeunSpectralTrees.LowContact.Motion.Broken.radial_projection
#print HeunSpectralTrees.LowContact.Motion.Broken.radial_projection
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.radial_projection

#check HeunSpectralTrees.LowContact.Motion.Broken.project_vector
#print HeunSpectralTrees.LowContact.Motion.Broken.project_vector
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.project_vector

#check HeunSpectralTrees.Periods.IntegralBranch.closed_difference
#print HeunSpectralTrees.Periods.IntegralBranch.closed_difference
#print axioms HeunSpectralTrees.Periods.IntegralBranch.closed_difference

#check HeunSpectralTrees.Periods.integral_moment_difference
#print HeunSpectralTrees.Periods.integral_moment_difference
#print axioms HeunSpectralTrees.Periods.integral_moment_difference

#check HeunSpectralTrees.Periods.quartic_arm_cycle
#print HeunSpectralTrees.Periods.quartic_arm_cycle
#print axioms HeunSpectralTrees.Periods.quartic_arm_cycle

#check HeunSpectralTrees.Periods.TipCut.germ
#print HeunSpectralTrees.Periods.TipCut.germ
#print axioms HeunSpectralTrees.Periods.TipCut.germ

#check HeunSpectralTrees.Transfer.periodSet
#print HeunSpectralTrees.Transfer.periodSet
#print axioms HeunSpectralTrees.Transfer.periodSet

#check HeunSpectralTrees.Transfer.Branches
#print HeunSpectralTrees.Transfer.Branches
#print axioms HeunSpectralTrees.Transfer.Branches

#check HeunSpectralTrees.Transfer.branches
#print HeunSpectralTrees.Transfer.branches
#print axioms HeunSpectralTrees.Transfer.branches

#check HeunSpectralTrees.Transfer.actionArray
#print HeunSpectralTrees.Transfer.actionArray
#print axioms HeunSpectralTrees.Transfer.actionArray

#check HeunSpectralTrees.Transfer.Branches.function_at
#print HeunSpectralTrees.Transfer.Branches.function_at
#print axioms HeunSpectralTrees.Transfer.Branches.function_at

#check HeunSpectralTrees.Transfer.Branches.period_germ
#print HeunSpectralTrees.Transfer.Branches.period_germ
#print axioms HeunSpectralTrees.Transfer.Branches.period_germ

#check HeunSpectralTrees.Transfer.stepAngle
#print HeunSpectralTrees.Transfer.stepAngle
#print axioms HeunSpectralTrees.Transfer.stepAngle

#check HeunSpectralTrees.Transfer.stepAngle_pos
#print HeunSpectralTrees.Transfer.stepAngle_pos
#print axioms HeunSpectralTrees.Transfer.stepAngle_pos

#check HeunSpectralTrees.Transfer.gap_number
#print HeunSpectralTrees.Transfer.gap_number
#print axioms HeunSpectralTrees.Transfer.gap_number

#check HeunSpectralTrees.Transfer.full_numbering
#print HeunSpectralTrees.Transfer.full_numbering
#print axioms HeunSpectralTrees.Transfer.full_numbering

#check HeunSpectralTrees.Selection.AdjacentPair.connected_sector
#print HeunSpectralTrees.Selection.AdjacentPair.connected_sector
#print axioms HeunSpectralTrees.Selection.AdjacentPair.connected_sector

#check HeunSpectralTrees.Selection.AdjacentPair.no_holes
#print HeunSpectralTrees.Selection.AdjacentPair.no_holes
#print axioms HeunSpectralTrees.Selection.AdjacentPair.no_holes

#check HeunSpectralTrees.Selection.AdjacentPair.unique_zero
#print HeunSpectralTrees.Selection.AdjacentPair.unique_zero
#print axioms HeunSpectralTrees.Selection.AdjacentPair.unique_zero

#check HeunSpectralTrees.Selection.AdjacentPair.development_nonzero
#print HeunSpectralTrees.Selection.AdjacentPair.development_nonzero
#print axioms HeunSpectralTrees.Selection.AdjacentPair.development_nonzero

#check HeunSpectralTrees.LowContact.Motion.Broken.three_signs
#print HeunSpectralTrees.LowContact.Motion.Broken.three_signs
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.three_signs

#check HeunSpectralTrees.Periods.RelativeIntegral.equation
#print HeunSpectralTrees.Periods.RelativeIntegral.equation
#print axioms HeunSpectralTrees.Periods.RelativeIntegral.equation

#check HeunSpectralTrees.Periods.MarkedArc
#print HeunSpectralTrees.Periods.MarkedArc
#print axioms HeunSpectralTrees.Periods.MarkedArc

#check HeunSpectralTrees.Periods.OrdinaryArc.action_base
#print HeunSpectralTrees.Periods.OrdinaryArc.action_base
#print axioms HeunSpectralTrees.Periods.OrdinaryArc.action_base

#check HeunSpectralTrees.Periods.OrdinaryArc.action_smooth
#print HeunSpectralTrees.Periods.OrdinaryArc.action_smooth
#print axioms HeunSpectralTrees.Periods.OrdinaryArc.action_smooth

#check HeunSpectralTrees.Periods.OrdinaryArc.variation
#print HeunSpectralTrees.Periods.OrdinaryArc.variation
#print axioms HeunSpectralTrees.Periods.OrdinaryArc.variation

#check HeunSpectralTrees.Periods.primitive_congr
#print HeunSpectralTrees.Periods.primitive_congr
#print axioms HeunSpectralTrees.Periods.primitive_congr

#check HeunSpectralTrees.Transfer.Branches.upper
#print HeunSpectralTrees.Transfer.Branches.upper
#print axioms HeunSpectralTrees.Transfer.Branches.upper

#check HeunSpectralTrees.Transfer.period_closed
#print HeunSpectralTrees.Transfer.period_closed
#print axioms HeunSpectralTrees.Transfer.period_closed

#check HeunSpectralTrees.Transfer.periodSet_bound
#print HeunSpectralTrees.Transfer.periodSet_bound
#print axioms HeunSpectralTrees.Transfer.periodSet_bound

#check HeunSpectralTrees.Transfer.imageRay
#print HeunSpectralTrees.Transfer.imageRay
#print axioms HeunSpectralTrees.Transfer.imageRay

#check HeunSpectralTrees.Transfer.imageRay_angle
#print HeunSpectralTrees.Transfer.imageRay_angle
#print axioms HeunSpectralTrees.Transfer.imageRay_angle

#check HeunSpectralTrees.Transfer.imageRay_moment
#print HeunSpectralTrees.Transfer.imageRay_moment
#print axioms HeunSpectralTrees.Transfer.imageRay_moment

#check HeunSpectralTrees.Transfer.imageRay_ratio
#print HeunSpectralTrees.Transfer.imageRay_ratio
#print axioms HeunSpectralTrees.Transfer.imageRay_ratio

#check HeunSpectralTrees.Transfer.LongTriple.image
#print HeunSpectralTrees.Transfer.LongTriple.image
#print axioms HeunSpectralTrees.Transfer.LongTriple.image

#check HeunSpectralTrees.Transfer.similar_periods
#print HeunSpectralTrees.Transfer.similar_periods
#print axioms HeunSpectralTrees.Transfer.similar_periods

#check HeunSpectralTrees.Transfer.scale_periods
#print HeunSpectralTrees.Transfer.scale_periods
#print axioms HeunSpectralTrees.Transfer.scale_periods

#check HeunSpectralTrees.Selection.Unfolding
#print HeunSpectralTrees.Selection.Unfolding
#print axioms HeunSpectralTrees.Selection.Unfolding

#check HeunSpectralTrees.Selection.AdjacentPair.unfolding
#print HeunSpectralTrees.Selection.AdjacentPair.unfolding
#print axioms HeunSpectralTrees.Selection.AdjacentPair.unfolding

#check HeunSpectralTrees.LowContact.Motion.Broken.uncut_true
#print HeunSpectralTrees.LowContact.Motion.Broken.uncut_true
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.uncut_true

#check HeunSpectralTrees.LowContact.Motion.Broken.uncut_false
#print HeunSpectralTrees.LowContact.Motion.Broken.uncut_false
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.uncut_false

#check HeunSpectralTrees.LowContact.Motion.Broken.unchanged
#print HeunSpectralTrees.LowContact.Motion.Broken.unchanged
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.unchanged

#check HeunSpectralTrees.Periods.CutAction
#print HeunSpectralTrees.Periods.CutAction
#print axioms HeunSpectralTrees.Periods.CutAction

#check HeunSpectralTrees.Periods.liftedAction
#print HeunSpectralTrees.Periods.liftedAction
#print axioms HeunSpectralTrees.Periods.liftedAction

#check HeunSpectralTrees.Periods.IntegralBranch.cut_action
#print HeunSpectralTrees.Periods.IntegralBranch.cut_action
#print axioms HeunSpectralTrees.Periods.IntegralBranch.cut_action

#check HeunSpectralTrees.Periods.TipCut.small_root
#print HeunSpectralTrees.Periods.TipCut.small_root
#print axioms HeunSpectralTrees.Periods.TipCut.small_root

#check HeunSpectralTrees.Periods.initial_marked_arc
#print HeunSpectralTrees.Periods.initial_marked_arc
#print axioms HeunSpectralTrees.Periods.initial_marked_arc

#check HeunSpectralTrees.Periods.same_tip_action
#print HeunSpectralTrees.Periods.same_tip_action
#print axioms HeunSpectralTrees.Periods.same_tip_action

#check HeunSpectralTrees.Periods.join_initial_marked
#print HeunSpectralTrees.Periods.join_initial_marked
#print axioms HeunSpectralTrees.Periods.join_initial_marked

#check HeunSpectralTrees.Periods.RelativeIntegral.congr
#print HeunSpectralTrees.Periods.RelativeIntegral.congr
#print axioms HeunSpectralTrees.Periods.RelativeIntegral.congr

#check HeunSpectralTrees.Periods.selected_off_tree
#print HeunSpectralTrees.Periods.selected_off_tree
#print axioms HeunSpectralTrees.Periods.selected_off_tree

#check HeunSpectralTrees.Periods.selected_jump
#print HeunSpectralTrees.Periods.selected_jump
#print axioms HeunSpectralTrees.Periods.selected_jump

#check HeunSpectralTrees.Periods.noncollinear_uniqueness
#print HeunSpectralTrees.Periods.noncollinear_uniqueness
#print axioms HeunSpectralTrees.Periods.noncollinear_uniqueness

#check HeunSpectralTrees.Periods.selected_star
#print HeunSpectralTrees.Periods.selected_star
#print axioms HeunSpectralTrees.Periods.selected_star

#check HeunSpectralTrees.Periods.PairedPeriod
#print HeunSpectralTrees.Periods.PairedPeriod
#print axioms HeunSpectralTrees.Periods.PairedPeriod

#check HeunSpectralTrees.Periods.paired_four
#print HeunSpectralTrees.Periods.paired_four
#print axioms HeunSpectralTrees.Periods.paired_four

#check HeunSpectralTrees.Periods.PairedPeriod.of_eq
#print HeunSpectralTrees.Periods.PairedPeriod.of_eq
#print axioms HeunSpectralTrees.Periods.PairedPeriod.of_eq

#check HeunSpectralTrees.Periods.PairedPeriod.integral
#print HeunSpectralTrees.Periods.PairedPeriod.integral
#print axioms HeunSpectralTrees.Periods.PairedPeriod.integral

#check HeunSpectralTrees.Periods.terminalRadius.omega_primitive
#print HeunSpectralTrees.Periods.terminalRadius.omega_primitive
#print axioms HeunSpectralTrees.Periods.terminalRadius.omega_primitive

#check HeunSpectralTrees.Periods.endAction_value
#print HeunSpectralTrees.Periods.endAction_value
#print axioms HeunSpectralTrees.Periods.endAction_value

#check HeunSpectralTrees.Transfer.failedMarks
#print HeunSpectralTrees.Transfer.failedMarks
#print axioms HeunSpectralTrees.Transfer.failedMarks

#check HeunSpectralTrees.Transfer.badMark
#print HeunSpectralTrees.Transfer.badMark
#print axioms HeunSpectralTrees.Transfer.badMark

#check HeunSpectralTrees.Transfer.cost
#print HeunSpectralTrees.Transfer.cost
#print axioms HeunSpectralTrees.Transfer.cost

#check HeunSpectralTrees.Transfer.regular_simple
#print HeunSpectralTrees.Transfer.regular_simple
#print axioms HeunSpectralTrees.Transfer.regular_simple

#check HeunSpectralTrees.Transfer.closed_failedMarks
#print HeunSpectralTrees.Transfer.closed_failedMarks
#print axioms HeunSpectralTrees.Transfer.closed_failedMarks

#check HeunSpectralTrees.Transfer.scaled_mark
#print HeunSpectralTrees.Transfer.scaled_mark
#print axioms HeunSpectralTrees.Transfer.scaled_mark

#check HeunSpectralTrees.Transfer.cost_maximum
#print HeunSpectralTrees.Transfer.cost_maximum
#print axioms HeunSpectralTrees.Transfer.cost_maximum

#check HeunSpectralTrees.Selection.modelMap_power_mul
#print HeunSpectralTrees.Selection.modelMap_power_mul
#print axioms HeunSpectralTrees.Selection.modelMap_power_mul

#check HeunSpectralTrees.Selection.Unfolding.model_power
#print HeunSpectralTrees.Selection.Unfolding.model_power
#print axioms HeunSpectralTrees.Selection.Unfolding.model_power

#check HeunSpectralTrees.Selection.Unfolding.not_zero
#print HeunSpectralTrees.Selection.Unfolding.not_zero
#print axioms HeunSpectralTrees.Selection.Unfolding.not_zero

#check HeunSpectralTrees.Selection.Unfolding.rotate
#print HeunSpectralTrees.Selection.Unfolding.rotate
#print axioms HeunSpectralTrees.Selection.Unfolding.rotate

#check HeunSpectralTrees.LowContact.Motion.Broken.impossible_forward
#print HeunSpectralTrees.LowContact.Motion.Broken.impossible_forward
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.impossible_forward

#check HeunSpectralTrees.LowContact.Motion.Broken.impossible_backward
#print HeunSpectralTrees.LowContact.Motion.Broken.impossible_backward
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.impossible_backward

#check HeunSpectralTrees.Periods.quartic_uniqueness
#print HeunSpectralTrees.Periods.quartic_uniqueness
#print axioms HeunSpectralTrees.Periods.quartic_uniqueness

#check HeunSpectralTrees.Periods.join_terminal_marked
#print HeunSpectralTrees.Periods.join_terminal_marked
#print axioms HeunSpectralTrees.Periods.join_terminal_marked

#check HeunSpectralTrees.Transfer.raisedPeak
#print HeunSpectralTrees.Transfer.raisedPeak
#print axioms HeunSpectralTrees.Transfer.raisedPeak

#check HeunSpectralTrees.Transfer.positive_peak
#print HeunSpectralTrees.Transfer.positive_peak
#print axioms HeunSpectralTrees.Transfer.positive_peak

#check HeunSpectralTrees.Transfer.attained_peak
#print HeunSpectralTrees.Transfer.attained_peak
#print axioms HeunSpectralTrees.Transfer.attained_peak

#check HeunSpectralTrees.Transfer.multiplier
#print HeunSpectralTrees.Transfer.multiplier
#print axioms HeunSpectralTrees.Transfer.multiplier

#check HeunSpectralTrees.Transfer.multiplier_norm
#print HeunSpectralTrees.Transfer.multiplier_norm
#print axioms HeunSpectralTrees.Transfer.multiplier_norm

#check HeunSpectralTrees.Transfer.analytic_multiplier
#print HeunSpectralTrees.Transfer.analytic_multiplier
#print axioms HeunSpectralTrees.Transfer.analytic_multiplier

#check HeunSpectralTrees.Transfer.constant_im_of_localMax
#print HeunSpectralTrees.Transfer.constant_im_of_localMax
#print axioms HeunSpectralTrees.Transfer.constant_im_of_localMax

#check HeunSpectralTrees.Transfer.barrier_eq_of_weight
#print HeunSpectralTrees.Transfer.barrier_eq_of_weight
#print axioms HeunSpectralTrees.Transfer.barrier_eq_of_weight

#check HeunSpectralTrees.Transfer.tilted_rigidity
#print HeunSpectralTrees.Transfer.tilted_rigidity
#print axioms HeunSpectralTrees.Transfer.tilted_rigidity

#check HeunSpectralTrees.Selection.ApexLines.unfold_power
#print HeunSpectralTrees.Selection.ApexLines.unfold_power
#print axioms HeunSpectralTrees.Selection.ApexLines.unfold_power

#check HeunSpectralTrees.Selection.root_on_patch
#print HeunSpectralTrees.Selection.root_on_patch
#print axioms HeunSpectralTrees.Selection.root_on_patch

#check HeunSpectralTrees.Selection.Unfolding.seam_branch
#print HeunSpectralTrees.Selection.Unfolding.seam_branch
#print axioms HeunSpectralTrees.Selection.Unfolding.seam_branch

#check HeunSpectralTrees.Selection.Unfolding.regular_everywhere
#print HeunSpectralTrees.Selection.Unfolding.regular_everywhere
#print axioms HeunSpectralTrees.Selection.Unfolding.regular_everywhere

#check HeunSpectralTrees.LowContact.Motion.Broken.not_both
#print HeunSpectralTrees.LowContact.Motion.Broken.not_both
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.not_both

#check HeunSpectralTrees.Periods.CutAction.paired
#print HeunSpectralTrees.Periods.CutAction.paired
#print axioms HeunSpectralTrees.Periods.CutAction.paired

#check HeunSpectralTrees.Periods.IntegralBranch.paired
#print HeunSpectralTrees.Periods.IntegralBranch.paired
#print axioms HeunSpectralTrees.Periods.IntegralBranch.paired

#check HeunSpectralTrees.Transfer.origin_actions
#print HeunSpectralTrees.Transfer.origin_actions
#print axioms HeunSpectralTrees.Transfer.origin_actions

#check HeunSpectralTrees.Transfer.raisedPeak.full
#print HeunSpectralTrees.Transfer.raisedPeak.full
#print axioms HeunSpectralTrees.Transfer.raisedPeak.full

#check HeunSpectralTrees.Selection.ApexLines.normalized_unfolding
#print HeunSpectralTrees.Selection.ApexLines.normalized_unfolding
#print axioms HeunSpectralTrees.Selection.ApexLines.normalized_unfolding

#check HeunSpectralTrees.Finite.Low.Five.Closed.no_triple
#print HeunSpectralTrees.Finite.Low.Five.Closed.no_triple
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.no_triple

#check HeunSpectralTrees.Finite.Low.Five.Closed.strict_chord
#print HeunSpectralTrees.Finite.Low.Five.Closed.strict_chord
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.strict_chord

#check HeunSpectralTrees.Finite.Low.Five.Closed.all_separate
#print HeunSpectralTrees.Finite.Low.Five.Closed.all_separate
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.all_separate

#check HeunSpectralTrees.Finite.Low.Five.Closed.strict_sum
#print HeunSpectralTrees.Finite.Low.Five.Closed.strict_sum
#print axioms HeunSpectralTrees.Finite.Low.Five.Closed.strict_sum

#check HeunSpectralTrees.LowContact.Motion.Broken.taken
#print HeunSpectralTrees.LowContact.Motion.Broken.taken
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.taken

#check HeunSpectralTrees.LowContact.Motion.Broken.taken_pos
#print HeunSpectralTrees.LowContact.Motion.Broken.taken_pos
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.taken_pos

#check HeunSpectralTrees.LowContact.Motion.Broken.viewed_real
#print HeunSpectralTrees.LowContact.Motion.Broken.viewed_real
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.viewed_real

#check HeunSpectralTrees.LowContact.Motion.Broken.viewed_negative
#print HeunSpectralTrees.LowContact.Motion.Broken.viewed_negative
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.viewed_negative

#check HeunSpectralTrees.LowContact.Motion.Broken.inverse_power
#print HeunSpectralTrees.LowContact.Motion.Broken.inverse_power
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.inverse_power

#check HeunSpectralTrees.LowContact.Motion.Broken.stock_pos
#print HeunSpectralTrees.LowContact.Motion.Broken.stock_pos
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stock_pos

#check HeunSpectralTrees.LowContact.Motion.Broken.pair_factor
#print HeunSpectralTrees.LowContact.Motion.Broken.pair_factor
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.pair_factor

#check HeunSpectralTrees.LowContact.Motion.Broken.before_stock
#print HeunSpectralTrees.LowContact.Motion.Broken.before_stock
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.before_stock

#check HeunSpectralTrees.Periods.RelativeIntegral.action
#print HeunSpectralTrees.Periods.RelativeIntegral.action
#print axioms HeunSpectralTrees.Periods.RelativeIntegral.action

#check HeunSpectralTrees.Periods.RelativeIntegral.pair
#print HeunSpectralTrees.Periods.RelativeIntegral.pair
#print axioms HeunSpectralTrees.Periods.RelativeIntegral.pair

#check HeunSpectralTrees.Periods.jumpEta
#print HeunSpectralTrees.Periods.jumpEta
#print axioms HeunSpectralTrees.Periods.jumpEta

#check HeunSpectralTrees.Periods.TwoBranches.tangent
#print HeunSpectralTrees.Periods.TwoBranches.tangent
#print axioms HeunSpectralTrees.Periods.TwoBranches.tangent

#check HeunSpectralTrees.Periods.TwoBranches.jump_period
#print HeunSpectralTrees.Periods.TwoBranches.jump_period
#print axioms HeunSpectralTrees.Periods.TwoBranches.jump_period

#check HeunSpectralTrees.Transfer.split_tangent
#print HeunSpectralTrees.Transfer.split_tangent
#print axioms HeunSpectralTrees.Transfer.split_tangent

#check HeunSpectralTrees.Transfer.split_path
#print HeunSpectralTrees.Transfer.split_path
#print axioms HeunSpectralTrees.Transfer.split_path

#check HeunSpectralTrees.Selection.Unfolding.continuous_extension
#print HeunSpectralTrees.Selection.Unfolding.continuous_extension
#print axioms HeunSpectralTrees.Selection.Unfolding.continuous_extension

#check HeunSpectralTrees.Selection.Unfolding.boundary_power
#print HeunSpectralTrees.Selection.Unfolding.boundary_power
#print axioms HeunSpectralTrees.Selection.Unfolding.boundary_power

#check HeunSpectralTrees.Selection.Unfolding.boundary
#print HeunSpectralTrees.Selection.Unfolding.boundary
#print axioms HeunSpectralTrees.Selection.Unfolding.boundary

#check HeunSpectralTrees.Selection.Unfolding.seam_exact
#print HeunSpectralTrees.Selection.Unfolding.seam_exact
#print axioms HeunSpectralTrees.Selection.Unfolding.seam_exact

#check HeunSpectralTrees.LowContact.Motion.Broken.stepAngle
#print HeunSpectralTrees.LowContact.Motion.Broken.stepAngle
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stepAngle

#check HeunSpectralTrees.LowContact.Motion.Broken.Step
#print HeunSpectralTrees.LowContact.Motion.Broken.Step
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Step

#check HeunSpectralTrees.LowContact.Motion.Broken.step_turn
#print HeunSpectralTrees.LowContact.Motion.Broken.step_turn
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.step_turn

#check HeunSpectralTrees.LowContact.Motion.Broken.stock_neg
#print HeunSpectralTrees.LowContact.Motion.Broken.stock_neg
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stock_neg

#check HeunSpectralTrees.LowContact.Motion.Broken.after_stock
#print HeunSpectralTrees.LowContact.Motion.Broken.after_stock
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.after_stock

#check HeunSpectralTrees.Periods.complete_jump
#print HeunSpectralTrees.Periods.complete_jump
#print axioms HeunSpectralTrees.Periods.complete_jump

#check HeunSpectralTrees.Periods.relative_integral_of_arc
#print HeunSpectralTrees.Periods.relative_integral_of_arc
#print axioms HeunSpectralTrees.Periods.relative_integral_of_arc

#check HeunSpectralTrees.Transfer.StrictFullRatios
#print HeunSpectralTrees.Transfer.StrictFullRatios
#print axioms HeunSpectralTrees.Transfer.StrictFullRatios

#check HeunSpectralTrees.Transfer.simple_transfer
#print HeunSpectralTrees.Transfer.simple_transfer
#print axioms HeunSpectralTrees.Transfer.simple_transfer

#check HeunSpectralTrees.Transfer.strict_on_disk
#print HeunSpectralTrees.Transfer.strict_on_disk
#print axioms HeunSpectralTrees.Transfer.strict_on_disk

#check HeunSpectralTrees.Transfer.origin_transfer
#print HeunSpectralTrees.Transfer.origin_transfer
#print axioms HeunSpectralTrees.Transfer.origin_transfer

#check HeunSpectralTrees.Transfer.ratio_transfer
#print HeunSpectralTrees.Transfer.ratio_transfer
#print axioms HeunSpectralTrees.Transfer.ratio_transfer

#check HeunSpectralTrees.Selection.Developed
#print HeunSpectralTrees.Selection.Developed
#print axioms HeunSpectralTrees.Selection.Developed

#check HeunSpectralTrees.Selection.ApexLines.developed
#print HeunSpectralTrees.Selection.ApexLines.developed
#print axioms HeunSpectralTrees.Selection.ApexLines.developed

#check HeunSpectralTrees.Selection.Developed.limit
#print HeunSpectralTrees.Selection.Developed.limit
#print axioms HeunSpectralTrees.Selection.Developed.limit

#check HeunSpectralTrees.Selection.Developed.boundary
#print HeunSpectralTrees.Selection.Developed.boundary
#print axioms HeunSpectralTrees.Selection.Developed.boundary

#check HeunSpectralTrees.Selection.Developed.radius
#print HeunSpectralTrees.Selection.Developed.radius
#print axioms HeunSpectralTrees.Selection.Developed.radius

#check HeunSpectralTrees.LowContact.Motion.Broken.weighted_site
#print HeunSpectralTrees.LowContact.Motion.Broken.weighted_site
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.weighted_site

#check HeunSpectralTrees.LowContact.Motion.Broken.StockPair
#print HeunSpectralTrees.LowContact.Motion.Broken.StockPair
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.StockPair

#check HeunSpectralTrees.Transfer.FullOrientation
#print HeunSpectralTrees.Transfer.FullOrientation
#print axioms HeunSpectralTrees.Transfer.FullOrientation

#check HeunSpectralTrees.Transfer.FullOrientation.strict
#print HeunSpectralTrees.Transfer.FullOrientation.strict
#print axioms HeunSpectralTrees.Transfer.FullOrientation.strict

#check HeunSpectralTrees.Transfer.long_area
#print HeunSpectralTrees.Transfer.long_area
#print axioms HeunSpectralTrees.Transfer.long_area

#check HeunSpectralTrees.Selection.Developed.proper
#print HeunSpectralTrees.Selection.Developed.proper
#print axioms HeunSpectralTrees.Selection.Developed.proper

#check HeunSpectralTrees.Selection.Developed.single_tip
#print HeunSpectralTrees.Selection.Developed.single_tip
#print axioms HeunSpectralTrees.Selection.Developed.single_tip

#check HeunSpectralTrees.LowContact.Motion.Broken.StockPair.prefix_eq
#print HeunSpectralTrees.LowContact.Motion.Broken.StockPair.prefix_eq
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.StockPair.prefix_eq

#check HeunSpectralTrees.LowContact.Motion.Broken.StockPair.second_eq
#print HeunSpectralTrees.LowContact.Motion.Broken.StockPair.second_eq
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.StockPair.second_eq

#check HeunSpectralTrees.Transfer.orientation_departure
#print HeunSpectralTrees.Transfer.orientation_departure
#print axioms HeunSpectralTrees.Transfer.orientation_departure

#check HeunSpectralTrees.Transfer.terminal_order
#print HeunSpectralTrees.Transfer.terminal_order
#print axioms HeunSpectralTrees.Transfer.terminal_order

#check HeunSpectralTrees.Transfer.orientation_terminal
#print HeunSpectralTrees.Transfer.orientation_terminal
#print axioms HeunSpectralTrees.Transfer.orientation_terminal

#check HeunSpectralTrees.Selection.Developed.single_model
#print HeunSpectralTrees.Selection.Developed.single_model
#print axioms HeunSpectralTrees.Selection.Developed.single_model

#check HeunSpectralTrees.Selection.physical
#print HeunSpectralTrees.Selection.physical
#print axioms HeunSpectralTrees.Selection.physical

#check HeunSpectralTrees.Selection.physical_real
#print HeunSpectralTrees.Selection.physical_real
#print axioms HeunSpectralTrees.Selection.physical_real

#check HeunSpectralTrees.Selection.Developed.physical_in
#print HeunSpectralTrees.Selection.Developed.physical_in
#print axioms HeunSpectralTrees.Selection.Developed.physical_in

#check HeunSpectralTrees.Selection.Developed.physical_eq
#print HeunSpectralTrees.Selection.Developed.physical_eq
#print axioms HeunSpectralTrees.Selection.Developed.physical_eq

#check HeunSpectralTrees.Finite.High.FullDevelopment
#print HeunSpectralTrees.Finite.High.FullDevelopment
#print axioms HeunSpectralTrees.Finite.High.FullDevelopment

#check HeunSpectralTrees.Finite.High.full_of_box
#print HeunSpectralTrees.Finite.High.full_of_box
#print axioms HeunSpectralTrees.Finite.High.full_of_box

#check HeunSpectralTrees.LowContact.Motion.Broken.cut_after
#print HeunSpectralTrees.LowContact.Motion.Broken.cut_after
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.cut_after

#check HeunSpectralTrees.LowContact.Motion.Broken.StockPair.first_value
#print HeunSpectralTrees.LowContact.Motion.Broken.StockPair.first_value
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.StockPair.first_value

#check HeunSpectralTrees.LowContact.Motion.Broken.StockPair.last_value
#print HeunSpectralTrees.LowContact.Motion.Broken.StockPair.last_value
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.StockPair.last_value

#check HeunSpectralTrees.Planar.gapAngle
#print HeunSpectralTrees.Planar.gapAngle
#print axioms HeunSpectralTrees.Planar.gapAngle

#check HeunSpectralTrees.Planar.unit_phase
#print HeunSpectralTrees.Planar.unit_phase
#print axioms HeunSpectralTrees.Planar.unit_phase

#check HeunSpectralTrees.Planar.gapAngle_phase
#print HeunSpectralTrees.Planar.gapAngle_phase
#print axioms HeunSpectralTrees.Planar.gapAngle_phase

#check HeunSpectralTrees.Planar.advance_angle
#print HeunSpectralTrees.Planar.advance_angle
#print axioms HeunSpectralTrees.Planar.advance_angle

#check HeunSpectralTrees.Planar.gapAngle_bounds
#print HeunSpectralTrees.Planar.gapAngle_bounds
#print axioms HeunSpectralTrees.Planar.gapAngle_bounds

#check HeunSpectralTrees.Planar.gapAngle_injective
#print HeunSpectralTrees.Planar.gapAngle_injective
#print axioms HeunSpectralTrees.Planar.gapAngle_injective

#check HeunSpectralTrees.Planar.signedArea_swap
#print HeunSpectralTrees.Planar.signedArea_swap
#print axioms HeunSpectralTrees.Planar.signedArea_swap

#check HeunSpectralTrees.Planar.LocalRay
#print HeunSpectralTrees.Planar.LocalRay
#print axioms HeunSpectralTrees.Planar.LocalRay

#check HeunSpectralTrees.Planar.exitAngle
#print HeunSpectralTrees.Planar.exitAngle
#print axioms HeunSpectralTrees.Planar.exitAngle

#check HeunSpectralTrees.Selection.Developed.physical_closed
#print HeunSpectralTrees.Selection.Developed.physical_closed
#print axioms HeunSpectralTrees.Selection.Developed.physical_closed

#check HeunSpectralTrees.Selection.Developed.physical_injective
#print HeunSpectralTrees.Selection.Developed.physical_injective
#print axioms HeunSpectralTrees.Selection.Developed.physical_injective

#check HeunSpectralTrees.Selection.Developed.physical_separate
#print HeunSpectralTrees.Selection.Developed.physical_separate
#print axioms HeunSpectralTrees.Selection.Developed.physical_separate

#check HeunSpectralTrees.Selection.Developed.physical_match
#print HeunSpectralTrees.Selection.Developed.physical_match
#print axioms HeunSpectralTrees.Selection.Developed.physical_match

#check HeunSpectralTrees.Selection.Developed.physical_axis
#print HeunSpectralTrees.Selection.Developed.physical_axis
#print axioms HeunSpectralTrees.Selection.Developed.physical_axis

#check HeunSpectralTrees.Selection.Developed.physical_roof
#print HeunSpectralTrees.Selection.Developed.physical_roof
#print axioms HeunSpectralTrees.Selection.Developed.physical_roof

#check HeunSpectralTrees.Selection.Developed.physical_branch
#print HeunSpectralTrees.Selection.Developed.physical_branch
#print axioms HeunSpectralTrees.Selection.Developed.physical_branch

#check HeunSpectralTrees.Selection.Developed.physical_continuous_side
#print HeunSpectralTrees.Selection.Developed.physical_continuous_side
#print axioms HeunSpectralTrees.Selection.Developed.physical_continuous_side

#check HeunSpectralTrees.Selection.Developed.physical_extension
#print HeunSpectralTrees.Selection.Developed.physical_extension
#print axioms HeunSpectralTrees.Selection.Developed.physical_extension

#check HeunSpectralTrees.Selection.half_avoids_tip
#print HeunSpectralTrees.Selection.half_avoids_tip
#print axioms HeunSpectralTrees.Selection.half_avoids_tip

#check HeunSpectralTrees.Selection.Developed.physical_analytic
#print HeunSpectralTrees.Selection.Developed.physical_analytic
#print axioms HeunSpectralTrees.Selection.Developed.physical_analytic

#check HeunSpectralTrees.Selection.modelSide_sign
#print HeunSpectralTrees.Selection.modelSide_sign
#print axioms HeunSpectralTrees.Selection.modelSide_sign

#check HeunSpectralTrees.Selection.Developed.physical_seam
#print HeunSpectralTrees.Selection.Developed.physical_seam
#print axioms HeunSpectralTrees.Selection.Developed.physical_seam

#check HeunSpectralTrees.Selection.cut_simple
#print HeunSpectralTrees.Selection.cut_simple
#print axioms HeunSpectralTrees.Selection.cut_simple

#check HeunSpectralTrees.Selection.inverse_simple
#print HeunSpectralTrees.Selection.inverse_simple
#print axioms HeunSpectralTrees.Selection.inverse_simple

#check HeunSpectralTrees.Selection.apexPower_eq
#print HeunSpectralTrees.Selection.apexPower_eq
#print axioms HeunSpectralTrees.Selection.apexPower_eq

#check HeunSpectralTrees.Selection.AdjacentPair.real_apex
#print HeunSpectralTrees.Selection.AdjacentPair.real_apex
#print axioms HeunSpectralTrees.Selection.AdjacentPair.real_apex

#check HeunSpectralTrees.Selection.AdjacentPair.real_cylinder
#print HeunSpectralTrees.Selection.AdjacentPair.real_cylinder
#print axioms HeunSpectralTrees.Selection.AdjacentPair.real_cylinder

#check HeunSpectralTrees.Finite.Fan.rad
#print HeunSpectralTrees.Finite.Fan.rad
#print axioms HeunSpectralTrees.Finite.Fan.rad

#check HeunSpectralTrees.Finite.Fan.cylinder
#print HeunSpectralTrees.Finite.Fan.cylinder
#print axioms HeunSpectralTrees.Finite.Fan.cylinder

#check HeunSpectralTrees.Finite.Cycle.develop
#print HeunSpectralTrees.Finite.Cycle.develop
#print axioms HeunSpectralTrees.Finite.Cycle.develop

#check HeunSpectralTrees.Finite.AdjacentCharts.development
#print HeunSpectralTrees.Finite.AdjacentCharts.development
#print axioms HeunSpectralTrees.Finite.AdjacentCharts.development

#check HeunSpectralTrees.Finite.AdjacentCharts.orientation
#print HeunSpectralTrees.Finite.AdjacentCharts.orientation
#print axioms HeunSpectralTrees.Finite.AdjacentCharts.orientation

#check HeunSpectralTrees.LowContact.Motion.Broken.forward_step
#print HeunSpectralTrees.LowContact.Motion.Broken.forward_step
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.forward_step

#check HeunSpectralTrees.LowContact.Motion.Broken.reverse_step
#print HeunSpectralTrees.LowContact.Motion.Broken.reverse_step
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.reverse_step

#check HeunSpectralTrees.LowContact.Motion.Broken.stock_five
#print HeunSpectralTrees.LowContact.Motion.Broken.stock_five
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stock_five

#check HeunSpectralTrees.LowContact.Motion.Broken.slanted_stock
#print HeunSpectralTrees.LowContact.Motion.Broken.slanted_stock
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.slanted_stock

#check HeunSpectralTrees.Planar.SideField
#print HeunSpectralTrees.Planar.SideField
#print axioms HeunSpectralTrees.Planar.SideField

#check HeunSpectralTrees.Planar.exists_sideField
#print HeunSpectralTrees.Planar.exists_sideField
#print axioms HeunSpectralTrees.Planar.exists_sideField

#check HeunSpectralTrees.Planar.Consecutive
#print HeunSpectralTrees.Planar.Consecutive
#print axioms HeunSpectralTrees.Planar.Consecutive

#check HeunSpectralTrees.Planar.angle_bound
#print HeunSpectralTrees.Planar.angle_bound
#print axioms HeunSpectralTrees.Planar.angle_bound

#check HeunSpectralTrees.Planar.exitAngle_inj
#print HeunSpectralTrees.Planar.exitAngle_inj
#print axioms HeunSpectralTrees.Planar.exitAngle_inj

#check HeunSpectralTrees.Planar.corner_order
#print HeunSpectralTrees.Planar.corner_order
#print axioms HeunSpectralTrees.Planar.corner_order

#check HeunSpectralTrees.Planar.corner_regular
#print HeunSpectralTrees.Planar.corner_regular
#print axioms HeunSpectralTrees.Planar.corner_regular

#check HeunSpectralTrees.Selection.Developed.continuous_punctured
#print HeunSpectralTrees.Selection.Developed.continuous_punctured
#print axioms HeunSpectralTrees.Selection.Developed.continuous_punctured

#check HeunSpectralTrees.Selection.real_germ
#print HeunSpectralTrees.Selection.real_germ
#print axioms HeunSpectralTrees.Selection.real_germ

#check HeunSpectralTrees.Finite.Cycle.axisIntegral
#print HeunSpectralTrees.Finite.Cycle.axisIntegral
#print axioms HeunSpectralTrees.Finite.Cycle.axisIntegral

#check HeunSpectralTrees.Finite.Cycle.moments
#print HeunSpectralTrees.Finite.Cycle.moments
#print axioms HeunSpectralTrees.Finite.Cycle.moments

#check HeunSpectralTrees.Finite.Cycle.arclength
#print HeunSpectralTrees.Finite.Cycle.arclength
#print axioms HeunSpectralTrees.Finite.Cycle.arclength

#check HeunSpectralTrees.Finite.Cycle.high
#print HeunSpectralTrees.Finite.Cycle.high
#print axioms HeunSpectralTrees.Finite.Cycle.high

#check HeunSpectralTrees.LowContact.Motion.Broken.product_YX
#print HeunSpectralTrees.LowContact.Motion.Broken.product_YX
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.product_YX

#check HeunSpectralTrees.LowContact.Motion.Broken.product_XB
#print HeunSpectralTrees.LowContact.Motion.Broken.product_XB
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.product_XB

#check HeunSpectralTrees.Planar.nextFin
#print HeunSpectralTrees.Planar.nextFin
#print axioms HeunSpectralTrees.Planar.nextFin

#check HeunSpectralTrees.Planar.ForwardAngle
#print HeunSpectralTrees.Planar.ForwardAngle
#print axioms HeunSpectralTrees.Planar.ForwardAngle

#check HeunSpectralTrees.Planar.forward_bounds
#print HeunSpectralTrees.Planar.forward_bounds
#print axioms HeunSpectralTrees.Planar.forward_bounds

#check HeunSpectralTrees.Planar.nextFin_ne
#print HeunSpectralTrees.Planar.nextFin_ne
#print axioms HeunSpectralTrees.Planar.nextFin_ne

#check HeunSpectralTrees.Planar.next_first
#print HeunSpectralTrees.Planar.next_first
#print axioms HeunSpectralTrees.Planar.next_first

#check HeunSpectralTrees.Planar.turnTable
#print HeunSpectralTrees.Planar.turnTable
#print axioms HeunSpectralTrees.Planar.turnTable

#check HeunSpectralTrees.Planar.turnTable_difference
#print HeunSpectralTrees.Planar.turnTable_difference
#print axioms HeunSpectralTrees.Planar.turnTable_difference

#check HeunSpectralTrees.Planar.forward_argument
#print HeunSpectralTrees.Planar.forward_argument
#print axioms HeunSpectralTrees.Planar.forward_argument

#check HeunSpectralTrees.Planar.eq_height_of_terminal
#print HeunSpectralTrees.Planar.eq_height_of_terminal
#print axioms HeunSpectralTrees.Planar.eq_height_of_terminal

#check HeunSpectralTrees.Planar.SideField.tie
#print HeunSpectralTrees.Planar.SideField.tie
#print axioms HeunSpectralTrees.Planar.SideField.tie

#check HeunSpectralTrees.Planar.SideField.pair
#print HeunSpectralTrees.Planar.SideField.pair
#print axioms HeunSpectralTrees.Planar.SideField.pair

#check HeunSpectralTrees.Selection.Developed.physical_power
#print HeunSpectralTrees.Selection.Developed.physical_power
#print axioms HeunSpectralTrees.Selection.Developed.physical_power

#check HeunSpectralTrees.Selection.Developed.propagate
#print HeunSpectralTrees.Selection.Developed.propagate
#print axioms HeunSpectralTrees.Selection.Developed.propagate

#check HeunSpectralTrees.Finite.Low.axisValue
#print HeunSpectralTrees.Finite.Low.axisValue
#print axioms HeunSpectralTrees.Finite.Low.axisValue

#check HeunSpectralTrees.Finite.Low.axes_integrable
#print HeunSpectralTrees.Finite.Low.axes_integrable
#print axioms HeunSpectralTrees.Finite.Low.axes_integrable

#check HeunSpectralTrees.Finite.Low.axes_eta
#print HeunSpectralTrees.Finite.Low.axes_eta
#print axioms HeunSpectralTrees.Finite.Low.axes_eta

#check HeunSpectralTrees.Finite.Low.from_moments
#print HeunSpectralTrees.Finite.Low.from_moments
#print axioms HeunSpectralTrees.Finite.Low.from_moments

#check HeunSpectralTrees.Finite.Low.measured_sign
#print HeunSpectralTrees.Finite.Low.measured_sign
#print axioms HeunSpectralTrees.Finite.Low.measured_sign

#check HeunSpectralTrees.LowContact.Motion.Broken.stock_YX
#print HeunSpectralTrees.LowContact.Motion.Broken.stock_YX
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stock_YX

#check HeunSpectralTrees.LowContact.Motion.Broken.stock_XY
#print HeunSpectralTrees.LowContact.Motion.Broken.stock_XY
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stock_XY

#check HeunSpectralTrees.LowContact.Motion.Broken.stock_XB
#print HeunSpectralTrees.LowContact.Motion.Broken.stock_XB
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.stock_XB

#check HeunSpectralTrees.Planar.OutgoingList
#print HeunSpectralTrees.Planar.OutgoingList
#print axioms HeunSpectralTrees.Planar.OutgoingList

#check HeunSpectralTrees.Planar.outgoing_list
#print HeunSpectralTrees.Planar.outgoing_list
#print axioms HeunSpectralTrees.Planar.outgoing_list

#check HeunSpectralTrees.Planar.OutgoingList.index
#print HeunSpectralTrees.Planar.OutgoingList.index
#print axioms HeunSpectralTrees.Planar.OutgoingList.index

#check HeunSpectralTrees.Planar.quotient_phase
#print HeunSpectralTrees.Planar.quotient_phase
#print axioms HeunSpectralTrees.Planar.quotient_phase

#check HeunSpectralTrees.Planar.moving_phase
#print HeunSpectralTrees.Planar.moving_phase
#print axioms HeunSpectralTrees.Planar.moving_phase

#check HeunSpectralTrees.Planar.SideField.oriented
#print HeunSpectralTrees.Planar.SideField.oriented
#print axioms HeunSpectralTrees.Planar.SideField.oriented

#check HeunSpectralTrees.Planar.TurnOrder
#print HeunSpectralTrees.Planar.TurnOrder
#print axioms HeunSpectralTrees.Planar.TurnOrder

#check HeunSpectralTrees.Planar.TipOrder
#print HeunSpectralTrees.Planar.TipOrder
#print axioms HeunSpectralTrees.Planar.TipOrder

#check HeunSpectralTrees.Planar.TurnOrder.step
#print HeunSpectralTrees.Planar.TurnOrder.step
#print axioms HeunSpectralTrees.Planar.TurnOrder.step

#check HeunSpectralTrees.Planar.turn_wrap
#print HeunSpectralTrees.Planar.turn_wrap
#print axioms HeunSpectralTrees.Planar.turn_wrap

#check HeunSpectralTrees.Planar.TipNearest
#print HeunSpectralTrees.Planar.TipNearest
#print axioms HeunSpectralTrees.Planar.TipNearest

#check HeunSpectralTrees.Planar.tipMiddle
#print HeunSpectralTrees.Planar.tipMiddle
#print axioms HeunSpectralTrees.Planar.tipMiddle

#check HeunSpectralTrees.Planar.tipRadius
#print HeunSpectralTrees.Planar.tipRadius
#print axioms HeunSpectralTrees.Planar.tipRadius

#check HeunSpectralTrees.Planar.turn_next_phase
#print HeunSpectralTrees.Planar.turn_next_phase
#print axioms HeunSpectralTrees.Planar.turn_next_phase

#check HeunSpectralTrees.Planar.TipOrder.initial_next
#print HeunSpectralTrees.Planar.TipOrder.initial_next
#print axioms HeunSpectralTrees.Planar.TipOrder.initial_next

#check HeunSpectralTrees.Planar.TipOrder.terminal_next
#print HeunSpectralTrees.Planar.TipOrder.terminal_next
#print axioms HeunSpectralTrees.Planar.TipOrder.terminal_next

#check HeunSpectralTrees.Selection.half_slit
#print HeunSpectralTrees.Selection.half_slit
#print axioms HeunSpectralTrees.Selection.half_slit

#check HeunSpectralTrees.Selection.apexPower_pos
#print HeunSpectralTrees.Selection.apexPower_pos
#print axioms HeunSpectralTrees.Selection.apexPower_pos

#check HeunSpectralTrees.Selection.power_tendsto
#print HeunSpectralTrees.Selection.power_tendsto
#print axioms HeunSpectralTrees.Selection.power_tendsto

#check HeunSpectralTrees.Selection.Developed.apex_model
#print HeunSpectralTrees.Selection.Developed.apex_model
#print axioms HeunSpectralTrees.Selection.Developed.apex_model

#check HeunSpectralTrees.Selection.exp_right_end
#print HeunSpectralTrees.Selection.exp_right_end
#print axioms HeunSpectralTrees.Selection.exp_right_end

#check HeunSpectralTrees.Selection.Developed.cylinder_model
#print HeunSpectralTrees.Selection.Developed.cylinder_model
#print axioms HeunSpectralTrees.Selection.Developed.cylinder_model

#check HeunSpectralTrees.Finite.Low.PathData.follow
#print HeunSpectralTrees.Finite.Low.PathData.follow
#print axioms HeunSpectralTrees.Finite.Low.PathData.follow

#check HeunSpectralTrees.LowContact.Motion.Broken.exceptional_XB
#print HeunSpectralTrees.LowContact.Motion.Broken.exceptional_XB
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.exceptional_XB

#check HeunSpectralTrees.LowContact.Motion.Broken.exceptional_YX
#print HeunSpectralTrees.LowContact.Motion.Broken.exceptional_YX
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.exceptional_YX

#check HeunSpectralTrees.Planar.FollowsSide
#print HeunSpectralTrees.Planar.FollowsSide
#print axioms HeunSpectralTrees.Planar.FollowsSide

#check HeunSpectralTrees.Planar.FollowsSide.on_half
#print HeunSpectralTrees.Planar.FollowsSide.on_half
#print axioms HeunSpectralTrees.Planar.FollowsSide.on_half

#check HeunSpectralTrees.Planar.FollowsSide.injective
#print HeunSpectralTrees.Planar.FollowsSide.injective
#print axioms HeunSpectralTrees.Planar.FollowsSide.injective

#check HeunSpectralTrees.Planar.FollowsSide.gap
#print HeunSpectralTrees.Planar.FollowsSide.gap
#print axioms HeunSpectralTrees.Planar.FollowsSide.gap

#check HeunSpectralTrees.Planar.SideField.shape
#print HeunSpectralTrees.Planar.SideField.shape
#print axioms HeunSpectralTrees.Planar.SideField.shape

#check HeunSpectralTrees.Planar.OrientedPair.ne
#print HeunSpectralTrees.Planar.OrientedPair.ne
#print axioms HeunSpectralTrees.Planar.OrientedPair.ne

#check HeunSpectralTrees.Planar.OrientedPair.mem
#print HeunSpectralTrees.Planar.OrientedPair.mem
#print axioms HeunSpectralTrees.Planar.OrientedPair.mem

#check HeunSpectralTrees.Planar.OrientedPair.unique
#print HeunSpectralTrees.Planar.OrientedPair.unique
#print axioms HeunSpectralTrees.Planar.OrientedPair.unique

#check HeunSpectralTrees.Planar.leftIndex
#print HeunSpectralTrees.Planar.leftIndex
#print axioms HeunSpectralTrees.Planar.leftIndex

#check HeunSpectralTrees.Planar.rightIndex
#print HeunSpectralTrees.Planar.rightIndex
#print axioms HeunSpectralTrees.Planar.rightIndex

#check HeunSpectralTrees.Planar.OrientedPair.cases
#print HeunSpectralTrees.Planar.OrientedPair.cases
#print axioms HeunSpectralTrees.Planar.OrientedPair.cases

#check HeunSpectralTrees.Planar.OrientedPair.index_ne
#print HeunSpectralTrees.Planar.OrientedPair.index_ne
#print axioms HeunSpectralTrees.Planar.OrientedPair.index_ne

#check HeunSpectralTrees.Planar.OrientedPair.winners
#print HeunSpectralTrees.Planar.OrientedPair.winners
#print axioms HeunSpectralTrees.Planar.OrientedPair.winners

#check HeunSpectralTrees.Planar.OrientedPair.branches
#print HeunSpectralTrees.Planar.OrientedPair.branches
#print axioms HeunSpectralTrees.Planar.OrientedPair.branches

#check HeunSpectralTrees.Planar.liftedAngle
#print HeunSpectralTrees.Planar.liftedAngle
#print axioms HeunSpectralTrees.Planar.liftedAngle

#check HeunSpectralTrees.Planar.TurnOrder.lift
#print HeunSpectralTrees.Planar.TurnOrder.lift
#print axioms HeunSpectralTrees.Planar.TurnOrder.lift

#check HeunSpectralTrees.Planar.TurnOrder.step_bounds
#print HeunSpectralTrees.Planar.TurnOrder.step_bounds
#print axioms HeunSpectralTrees.Planar.TurnOrder.step_bounds

#check HeunSpectralTrees.Planar.TurnOrder.radius
#print HeunSpectralTrees.Planar.TurnOrder.radius
#print axioms HeunSpectralTrees.Planar.TurnOrder.radius

#check HeunSpectralTrees.Planar.tip_left_eq
#print HeunSpectralTrees.Planar.tip_left_eq
#print axioms HeunSpectralTrees.Planar.tip_left_eq

#check HeunSpectralTrees.Planar.tip_right_eq
#print HeunSpectralTrees.Planar.tip_right_eq
#print axioms HeunSpectralTrees.Planar.tip_right_eq

#check HeunSpectralTrees.Planar.TipOrder.no_inside
#print HeunSpectralTrees.Planar.TipOrder.no_inside
#print axioms HeunSpectralTrees.Planar.TipOrder.no_inside

#check HeunSpectralTrees.Planar.TurnOrder.middle_ne
#print HeunSpectralTrees.Planar.TurnOrder.middle_ne
#print axioms HeunSpectralTrees.Planar.TurnOrder.middle_ne

#check HeunSpectralTrees.Planar.TurnOrder.midpoints
#print HeunSpectralTrees.Planar.TurnOrder.midpoints
#print axioms HeunSpectralTrees.Planar.TurnOrder.midpoints

#check HeunSpectralTrees.Planar.initial_labels
#print HeunSpectralTrees.Planar.initial_labels
#print axioms HeunSpectralTrees.Planar.initial_labels

#check HeunSpectralTrees.Planar.turn_table_order
#print HeunSpectralTrees.Planar.turn_table_order
#print axioms HeunSpectralTrees.Planar.turn_table_order

#check HeunSpectralTrees.Planar.turn_table_angle
#print HeunSpectralTrees.Planar.turn_table_angle
#print axioms HeunSpectralTrees.Planar.turn_table_angle

#check HeunSpectralTrees.Planar.tip_order
#print HeunSpectralTrees.Planar.tip_order
#print axioms HeunSpectralTrees.Planar.tip_order

#check HeunSpectralTrees.Selection.Developed.continuous_half
#print HeunSpectralTrees.Selection.Developed.continuous_half
#print axioms HeunSpectralTrees.Selection.Developed.continuous_half

#check HeunSpectralTrees.Selection.Developed.end_models
#print HeunSpectralTrees.Selection.Developed.end_models
#print axioms HeunSpectralTrees.Selection.Developed.end_models

#check HeunSpectralTrees.Selection.Developed.open_half
#print HeunSpectralTrees.Selection.Developed.open_half
#print axioms HeunSpectralTrees.Selection.Developed.open_half

#check HeunSpectralTrees.Finite.Low.acts_cont
#print HeunSpectralTrees.Finite.Low.acts_cont
#print axioms HeunSpectralTrees.Finite.Low.acts_cont

#check HeunSpectralTrees.Finite.Low.axis_continuous
#print HeunSpectralTrees.Finite.Low.axis_continuous
#print axioms HeunSpectralTrees.Finite.Low.axis_continuous

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.zero
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.zero
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.zero

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.nonneg
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.nonneg
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.nonneg

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.under
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.under
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.under

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.on_ray
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.on_ray
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.on_ray

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.ordered
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.ordered
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.ordered

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.frame
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.frame
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.frame

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.x_pos
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.x_pos
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.x_pos

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.y_lt
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.y_lt
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.y_lt

#check HeunSpectralTrees.Planar.nonroot_side_cover
#print HeunSpectralTrees.Planar.nonroot_side_cover
#print axioms HeunSpectralTrees.Planar.nonroot_side_cover

#check HeunSpectralTrees.Planar.rayGap
#print HeunSpectralTrees.Planar.rayGap
#print axioms HeunSpectralTrees.Planar.rayGap

#check HeunSpectralTrees.Planar.OrientedPair.gap
#print HeunSpectralTrees.Planar.OrientedPair.gap
#print axioms HeunSpectralTrees.Planar.OrientedPair.gap

#check HeunSpectralTrees.Planar.OrientedPair.reversed
#print HeunSpectralTrees.Planar.OrientedPair.reversed
#print axioms HeunSpectralTrees.Planar.OrientedPair.reversed

#check HeunSpectralTrees.Planar.gap_eq
#print HeunSpectralTrees.Planar.gap_eq
#print axioms HeunSpectralTrees.Planar.gap_eq

#check HeunSpectralTrees.Planar.OrientedPair.gap_reverse
#print HeunSpectralTrees.Planar.OrientedPair.gap_reverse
#print axioms HeunSpectralTrees.Planar.OrientedPair.gap_reverse

#check HeunSpectralTrees.Planar.TipOrder.radius_le
#print HeunSpectralTrees.Planar.TipOrder.radius_le
#print axioms HeunSpectralTrees.Planar.TipOrder.radius_le

#check HeunSpectralTrees.Planar.TipOrder.nearest_left
#print HeunSpectralTrees.Planar.TipOrder.nearest_left
#print axioms HeunSpectralTrees.Planar.TipOrder.nearest_left

#check HeunSpectralTrees.Planar.TipOrder.nearest_right
#print HeunSpectralTrees.Planar.TipOrder.nearest_right
#print axioms HeunSpectralTrees.Planar.TipOrder.nearest_right

#check HeunSpectralTrees.Planar.TipNearest.abs_eq
#print HeunSpectralTrees.Planar.TipNearest.abs_eq
#print axioms HeunSpectralTrees.Planar.TipNearest.abs_eq

#check HeunSpectralTrees.Planar.TipOrder.nearest_iff
#print HeunSpectralTrees.Planar.TipOrder.nearest_iff
#print axioms HeunSpectralTrees.Planar.TipOrder.nearest_iff

#check HeunSpectralTrees.Selection.Developed.oneSector
#print HeunSpectralTrees.Selection.Developed.oneSector
#print axioms HeunSpectralTrees.Selection.Developed.oneSector

#check HeunSpectralTrees.Selection.AdjacentPair.physical_sector
#print HeunSpectralTrees.Selection.AdjacentPair.physical_sector
#print axioms HeunSpectralTrees.Selection.AdjacentPair.physical_sector

#check HeunSpectralTrees.Selection.adjacent_charts
#print HeunSpectralTrees.Selection.adjacent_charts
#print axioms HeunSpectralTrees.Selection.adjacent_charts

#check HeunSpectralTrees.Finite.Low.regular_complex
#print HeunSpectralTrees.Finite.Low.regular_complex
#print axioms HeunSpectralTrees.Finite.Low.regular_complex

#check HeunSpectralTrees.Finite.Low.initial_turns
#print HeunSpectralTrees.Finite.Low.initial_turns
#print axioms HeunSpectralTrees.Finite.Low.initial_turns

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.Z_value
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.Z_value
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.Z_value

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.products
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.products
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.products

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.pair
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.pair
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.pair

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.AB
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.AB
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.AB

#check HeunSpectralTrees.Planar.nonroot_chart
#print HeunSpectralTrees.Planar.nonroot_chart
#print axioms HeunSpectralTrees.Planar.nonroot_chart

#check HeunSpectralTrees.Planar.OrientedPair.continued
#print HeunSpectralTrees.Planar.OrientedPair.continued
#print axioms HeunSpectralTrees.Planar.OrientedPair.continued

#check HeunSpectralTrees.Planar.gap_change
#print HeunSpectralTrees.Planar.gap_change
#print axioms HeunSpectralTrees.Planar.gap_change

#check HeunSpectralTrees.Planar.TipOrder.two_signed
#print HeunSpectralTrees.Planar.TipOrder.two_signed
#print axioms HeunSpectralTrees.Planar.TipOrder.two_signed

#check HeunSpectralTrees.Planar.TipOrder.two_nearest
#print HeunSpectralTrees.Planar.TipOrder.two_nearest
#print axioms HeunSpectralTrees.Planar.TipOrder.two_nearest

#check HeunSpectralTrees.Selection.modelDomain
#print HeunSpectralTrees.Selection.modelDomain
#print axioms HeunSpectralTrees.Selection.modelDomain

#check HeunSpectralTrees.Selection.Developed.closed_image
#print HeunSpectralTrees.Selection.Developed.closed_image
#print axioms HeunSpectralTrees.Selection.Developed.closed_image

#check HeunSpectralTrees.Selection.Developed.image_iff
#print HeunSpectralTrees.Selection.Developed.image_iff
#print axioms HeunSpectralTrees.Selection.Developed.image_iff

#check HeunSpectralTrees.Selection.Developed.onto_model
#print HeunSpectralTrees.Selection.Developed.onto_model
#print axioms HeunSpectralTrees.Selection.Developed.onto_model

#check HeunSpectralTrees.Finite.Fan.physical
#print HeunSpectralTrees.Finite.Fan.physical
#print axioms HeunSpectralTrees.Finite.Fan.physical

#check HeunSpectralTrees.LowContact.Motion.Broken.fourLifts
#print HeunSpectralTrees.LowContact.Motion.Broken.fourLifts
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.fourLifts

#check HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.identities
#print HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.identities
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.ZeroGap.identities

#check HeunSpectralTrees.Periods.sector_indicator
#print HeunSpectralTrees.Periods.sector_indicator
#print axioms HeunSpectralTrees.Periods.sector_indicator

#check HeunSpectralTrees.Periods.auxiliary_sector_mass
#print HeunSpectralTrees.Periods.auxiliary_sector_mass
#print axioms HeunSpectralTrees.Periods.auxiliary_sector_mass

#check HeunSpectralTrees.Planar.arcParameter
#print HeunSpectralTrees.Planar.arcParameter
#print axioms HeunSpectralTrees.Planar.arcParameter

#check HeunSpectralTrees.Planar.arcParameter_deriv
#print HeunSpectralTrees.Planar.arcParameter_deriv
#print axioms HeunSpectralTrees.Planar.arcParameter_deriv

#check HeunSpectralTrees.Planar.arcParameter_analytic
#print HeunSpectralTrees.Planar.arcParameter_analytic
#print axioms HeunSpectralTrees.Planar.arcParameter_analytic

#check HeunSpectralTrees.Planar.arcParameter_pos
#print HeunSpectralTrees.Planar.arcParameter_pos
#print axioms HeunSpectralTrees.Planar.arcParameter_pos

#check HeunSpectralTrees.Planar.oriented_coordinate
#print HeunSpectralTrees.Planar.oriented_coordinate
#print axioms HeunSpectralTrees.Planar.oriented_coordinate

#check HeunSpectralTrees.Selection.SectorChart
#print HeunSpectralTrees.Selection.SectorChart
#print axioms HeunSpectralTrees.Selection.SectorChart

#check HeunSpectralTrees.Selection.AdjacentPair.chart
#print HeunSpectralTrees.Selection.AdjacentPair.chart
#print axioms HeunSpectralTrees.Selection.AdjacentPair.chart

#check HeunSpectralTrees.Selection.SectorChart.bijective
#print HeunSpectralTrees.Selection.SectorChart.bijective
#print axioms HeunSpectralTrees.Selection.SectorChart.bijective

#check HeunSpectralTrees.Selection.SectorChart.transfer
#print HeunSpectralTrees.Selection.SectorChart.transfer
#print axioms HeunSpectralTrees.Selection.SectorChart.transfer

#check HeunSpectralTrees.Selection.SectorChart.transfer_spec
#print HeunSpectralTrees.Selection.SectorChart.transfer_spec
#print axioms HeunSpectralTrees.Selection.SectorChart.transfer_spec

#check HeunSpectralTrees.Selection.SectorChart.transfer_analytic
#print HeunSpectralTrees.Selection.SectorChart.transfer_analytic
#print axioms HeunSpectralTrees.Selection.SectorChart.transfer_analytic

#check HeunSpectralTrees.Selection.SectorChart.transfer_zero
#print HeunSpectralTrees.Selection.SectorChart.transfer_zero
#print axioms HeunSpectralTrees.Selection.SectorChart.transfer_zero

#check HeunSpectralTrees.Finite.Cycle.high_turns
#print HeunSpectralTrees.Finite.Cycle.high_turns
#print axioms HeunSpectralTrees.Finite.Cycle.high_turns

#check HeunSpectralTrees.Finite.high_orientation
#print HeunSpectralTrees.Finite.high_orientation
#print axioms HeunSpectralTrees.Finite.high_orientation

#check HeunSpectralTrees.Finite.Low.low_moving
#print HeunSpectralTrees.Finite.Low.low_moving
#print axioms HeunSpectralTrees.Finite.Low.low_moving

#check HeunSpectralTrees.Finite.Cycle.last_axes
#print HeunSpectralTrees.Finite.Cycle.last_axes
#print axioms HeunSpectralTrees.Finite.Cycle.last_axes

#check HeunSpectralTrees.Finite.Cycle.low_turns
#print HeunSpectralTrees.Finite.Cycle.low_turns
#print axioms HeunSpectralTrees.Finite.Cycle.low_turns

#check HeunSpectralTrees.Geometry.angular_strict
#print HeunSpectralTrees.Geometry.angular_strict
#print axioms HeunSpectralTrees.Geometry.angular_strict

#check HeunSpectralTrees.Geometry.SignedLimit.nearest
#print HeunSpectralTrees.Geometry.SignedLimit.nearest
#print axioms HeunSpectralTrees.Geometry.SignedLimit.nearest

#check HeunSpectralTrees.Periods.line_arm_side
#print HeunSpectralTrees.Periods.line_arm_side
#print axioms HeunSpectralTrees.Periods.line_arm_side

#check HeunSpectralTrees.Periods.line_arm_bound
#print HeunSpectralTrees.Periods.line_arm_bound
#print axioms HeunSpectralTrees.Periods.line_arm_bound

#check HeunSpectralTrees.Periods.ordinary_of_straight
#print HeunSpectralTrees.Periods.ordinary_of_straight
#print axioms HeunSpectralTrees.Periods.ordinary_of_straight

#check HeunSpectralTrees.Planar.recover_on_curve
#print HeunSpectralTrees.Planar.recover_on_curve
#print axioms HeunSpectralTrees.Planar.recover_on_curve

#check HeunSpectralTrees.Planar.edgeCurve_injective
#print HeunSpectralTrees.Planar.edgeCurve_injective
#print axioms HeunSpectralTrees.Planar.edgeCurve_injective

#check HeunSpectralTrees.Selection.SectorChart.straighten
#print HeunSpectralTrees.Selection.SectorChart.straighten
#print axioms HeunSpectralTrees.Selection.SectorChart.straighten

#check HeunSpectralTrees.Selection.SectorChart.transfer_seam
#print HeunSpectralTrees.Selection.SectorChart.transfer_seam
#print axioms HeunSpectralTrees.Selection.SectorChart.transfer_seam

#check HeunSpectralTrees.Finite.Low.Five.entrance
#print HeunSpectralTrees.Finite.Low.Five.entrance
#print axioms HeunSpectralTrees.Finite.Low.Five.entrance

#check HeunSpectralTrees.Finite.Low.contact_tests
#print HeunSpectralTrees.Finite.Low.contact_tests
#print axioms HeunSpectralTrees.Finite.Low.contact_tests

#check HeunSpectralTrees.Finite.Cycle.third_turns
#print HeunSpectralTrees.Finite.Cycle.third_turns
#print axioms HeunSpectralTrees.Finite.Cycle.third_turns

#check HeunSpectralTrees.Geometry.RootInput
#print HeunSpectralTrees.Geometry.RootInput
#print axioms HeunSpectralTrees.Geometry.RootInput

#check HeunSpectralTrees.Geometry.RootInput.nearest
#print HeunSpectralTrees.Geometry.RootInput.nearest
#print axioms HeunSpectralTrees.Geometry.RootInput.nearest

#check HeunSpectralTrees.Geometry.bad_ultrafilter
#print HeunSpectralTrees.Geometry.bad_ultrafilter
#print axioms HeunSpectralTrees.Geometry.bad_ultrafilter

#check HeunSpectralTrees.Geometry.RootInput.tie_limit
#print HeunSpectralTrees.Geometry.RootInput.tie_limit
#print axioms HeunSpectralTrees.Geometry.RootInput.tie_limit

#check HeunSpectralTrees.Geometry.RootInput.tie_cover
#print HeunSpectralTrees.Geometry.RootInput.tie_cover
#print axioms HeunSpectralTrees.Geometry.RootInput.tie_cover

#check HeunSpectralTrees.Periods.positive_real_arm
#print HeunSpectralTrees.Periods.positive_real_arm
#print axioms HeunSpectralTrees.Periods.positive_real_arm

#check HeunSpectralTrees.Periods.vertical_ordinary
#print HeunSpectralTrees.Periods.vertical_ordinary
#print axioms HeunSpectralTrees.Periods.vertical_ordinary

#check HeunSpectralTrees.Planar.flux_local
#print HeunSpectralTrees.Planar.flux_local
#print axioms HeunSpectralTrees.Planar.flux_local

#check HeunSpectralTrees.Selection.fan_cover
#print HeunSpectralTrees.Selection.fan_cover
#print axioms HeunSpectralTrees.Selection.fan_cover

#check HeunSpectralTrees.Selection.sector_off_rays
#print HeunSpectralTrees.Selection.sector_off_rays
#print axioms HeunSpectralTrees.Selection.sector_off_rays

#check HeunSpectralTrees.Selection.fan_cases
#print HeunSpectralTrees.Selection.fan_cases
#print axioms HeunSpectralTrees.Selection.fan_cases

#check HeunSpectralTrees.LowContact.Motion.Broken.actual_zero
#print HeunSpectralTrees.LowContact.Motion.Broken.actual_zero
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.actual_zero

#check HeunSpectralTrees.LowContact.Motion.Broken.original_identities
#print HeunSpectralTrees.LowContact.Motion.Broken.original_identities
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.original_identities

#check HeunSpectralTrees.Geometry.nearest_sides
#print HeunSpectralTrees.Geometry.nearest_sides
#print axioms HeunSpectralTrees.Geometry.nearest_sides

#check HeunSpectralTrees.Geometry.phase_side
#print HeunSpectralTrees.Geometry.phase_side
#print axioms HeunSpectralTrees.Geometry.phase_side

#check HeunSpectralTrees.Geometry.departureSide
#print HeunSpectralTrees.Geometry.departureSide
#print axioms HeunSpectralTrees.Geometry.departureSide

#check HeunSpectralTrees.Geometry.RootInput.side
#print HeunSpectralTrees.Geometry.RootInput.side
#print axioms HeunSpectralTrees.Geometry.RootInput.side

#check HeunSpectralTrees.Periods.quartic_star_selection
#print HeunSpectralTrees.Periods.quartic_star_selection
#print axioms HeunSpectralTrees.Periods.quartic_star_selection

#check HeunSpectralTrees.Periods.vertical_period
#print HeunSpectralTrees.Periods.vertical_period
#print axioms HeunSpectralTrees.Periods.vertical_period

#check HeunSpectralTrees.Planar.cumulative
#print HeunSpectralTrees.Planar.cumulative
#print axioms HeunSpectralTrees.Planar.cumulative

#check HeunSpectralTrees.Planar.cumulative_add
#print HeunSpectralTrees.Planar.cumulative_add
#print axioms HeunSpectralTrees.Planar.cumulative_add

#check HeunSpectralTrees.Planar.cumulative_zero
#print HeunSpectralTrees.Planar.cumulative_zero
#print axioms HeunSpectralTrees.Planar.cumulative_zero

#check HeunSpectralTrees.Selection.MatchedFans
#print HeunSpectralTrees.Selection.MatchedFans
#print axioms HeunSpectralTrees.Selection.MatchedFans

#check HeunSpectralTrees.Selection.MatchedFans.swap
#print HeunSpectralTrees.Selection.MatchedFans.swap
#print axioms HeunSpectralTrees.Selection.MatchedFans.swap

#check HeunSpectralTrees.Selection.MatchedFans.width
#print HeunSpectralTrees.Selection.MatchedFans.width
#print axioms HeunSpectralTrees.Selection.MatchedFans.width

#check HeunSpectralTrees.Selection.MatchedFans.meeting
#print HeunSpectralTrees.Selection.MatchedFans.meeting
#print axioms HeunSpectralTrees.Selection.MatchedFans.meeting

#check HeunSpectralTrees.Selection.MatchedFans.inside
#print HeunSpectralTrees.Selection.MatchedFans.inside
#print axioms HeunSpectralTrees.Selection.MatchedFans.inside

#check HeunSpectralTrees.Selection.MatchedFans.at_point
#print HeunSpectralTrees.Selection.MatchedFans.at_point
#print axioms HeunSpectralTrees.Selection.MatchedFans.at_point

#check HeunSpectralTrees.Selection.MatchedFans.plane
#print HeunSpectralTrees.Selection.MatchedFans.plane
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane

#check HeunSpectralTrees.Selection.MatchedFans.plane_inside
#print HeunSpectralTrees.Selection.MatchedFans.plane_inside
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_inside

#check HeunSpectralTrees.Selection.MatchedFans.plane_on_ray
#print HeunSpectralTrees.Selection.MatchedFans.plane_on_ray
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_on_ray

#check HeunSpectralTrees.Selection.MatchedFans.plane_zero
#print HeunSpectralTrees.Selection.MatchedFans.plane_zero
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_zero

#check HeunSpectralTrees.Selection.MatchedFans.plane_left
#print HeunSpectralTrees.Selection.MatchedFans.plane_left
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_left

#check HeunSpectralTrees.Geometry.towardAngle
#print HeunSpectralTrees.Geometry.towardAngle
#print axioms HeunSpectralTrees.Geometry.towardAngle

#check HeunSpectralTrees.Geometry.towardAngle_iff
#print HeunSpectralTrees.Geometry.towardAngle_iff
#print axioms HeunSpectralTrees.Geometry.towardAngle_iff

#check HeunSpectralTrees.Geometry.polar_direction
#print HeunSpectralTrees.Geometry.polar_direction
#print axioms HeunSpectralTrees.Geometry.polar_direction

#check HeunSpectralTrees.Geometry.polar_limit
#print HeunSpectralTrees.Geometry.polar_limit
#print axioms HeunSpectralTrees.Geometry.polar_limit

#check HeunSpectralTrees.Geometry.sector_extract
#print HeunSpectralTrees.Geometry.sector_extract
#print axioms HeunSpectralTrees.Geometry.sector_extract

#check HeunSpectralTrees.Geometry.continuousAt_initial
#print HeunSpectralTrees.Geometry.continuousAt_initial
#print axioms HeunSpectralTrees.Geometry.continuousAt_initial

#check HeunSpectralTrees.Periods.sectorFraction
#print HeunSpectralTrees.Periods.sectorFraction
#print axioms HeunSpectralTrees.Periods.sectorFraction

#check HeunSpectralTrees.Periods.sector_variation
#print HeunSpectralTrees.Periods.sector_variation
#print axioms HeunSpectralTrees.Periods.sector_variation

#check HeunSpectralTrees.Planar.constant_on_arc
#print HeunSpectralTrees.Planar.constant_on_arc
#print axioms HeunSpectralTrees.Planar.constant_on_arc

#check HeunSpectralTrees.Planar.flux_extended
#print HeunSpectralTrees.Planar.flux_extended
#print axioms HeunSpectralTrees.Planar.flux_extended

#check HeunSpectralTrees.Selection.MatchedFans.plane_seam
#print HeunSpectralTrees.Selection.MatchedFans.plane_seam
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_seam

#check HeunSpectralTrees.Geometry.RootInput.bisector_choice
#print HeunSpectralTrees.Geometry.RootInput.bisector_choice
#print axioms HeunSpectralTrees.Geometry.RootInput.bisector_choice

#check HeunSpectralTrees.Geometry.SignedLimit.departure_neg
#print HeunSpectralTrees.Geometry.SignedLimit.departure_neg
#print axioms HeunSpectralTrees.Geometry.SignedLimit.departure_neg

#check HeunSpectralTrees.Geometry.SignedLimit.departure_pos
#print HeunSpectralTrees.Geometry.SignedLimit.departure_pos
#print axioms HeunSpectralTrees.Geometry.SignedLimit.departure_pos

#check HeunSpectralTrees.Geometry.RootInput.no_zero_side
#print HeunSpectralTrees.Geometry.RootInput.no_zero_side
#print axioms HeunSpectralTrees.Geometry.RootInput.no_zero_side

#check HeunSpectralTrees.Periods.crossEnd
#print HeunSpectralTrees.Periods.crossEnd
#print axioms HeunSpectralTrees.Periods.crossEnd

#check HeunSpectralTrees.Periods.angular_arc
#print HeunSpectralTrees.Periods.angular_arc
#print axioms HeunSpectralTrees.Periods.angular_arc

#check HeunSpectralTrees.Planar.isGap
#print HeunSpectralTrees.Planar.isGap
#print axioms HeunSpectralTrees.Planar.isGap

#check HeunSpectralTrees.Planar.isGap.mem
#print HeunSpectralTrees.Planar.isGap.mem
#print axioms HeunSpectralTrees.Planar.isGap.mem

#check HeunSpectralTrees.Planar.isGap.bounds
#print HeunSpectralTrees.Planar.isGap.bounds
#print axioms HeunSpectralTrees.Planar.isGap.bounds

#check HeunSpectralTrees.Planar.isGap.rev
#print HeunSpectralTrees.Planar.isGap.rev
#print axioms HeunSpectralTrees.Planar.isGap.rev

#check HeunSpectralTrees.Planar.isGap.compare
#print HeunSpectralTrees.Planar.isGap.compare
#print axioms HeunSpectralTrees.Planar.isGap.compare

#check HeunSpectralTrees.Planar.ArmChart.law
#print HeunSpectralTrees.Planar.ArmChart.law
#print axioms HeunSpectralTrees.Planar.ArmChart.law

#check HeunSpectralTrees.Selection.MatchedFans.plane_regular
#print HeunSpectralTrees.Selection.MatchedFans.plane_regular
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_regular

#check HeunSpectralTrees.Selection.MatchedFans.plane_entire
#print HeunSpectralTrees.Selection.MatchedFans.plane_entire
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_entire

#check HeunSpectralTrees.Geometry.RootInput.side_at_angle
#print HeunSpectralTrees.Geometry.RootInput.side_at_angle
#print axioms HeunSpectralTrees.Geometry.RootInput.side_at_angle

#check HeunSpectralTrees.Geometry.RootInput.tie_exists
#print HeunSpectralTrees.Geometry.RootInput.tie_exists
#print axioms HeunSpectralTrees.Geometry.RootInput.tie_exists

#check HeunSpectralTrees.Periods.cylinder_patch
#print HeunSpectralTrees.Periods.cylinder_patch
#print axioms HeunSpectralTrees.Periods.cylinder_patch

#check HeunSpectralTrees.Periods.cylinder_level
#print HeunSpectralTrees.Periods.cylinder_level
#print axioms HeunSpectralTrees.Periods.cylinder_level

#check HeunSpectralTrees.Planar.relWindow
#print HeunSpectralTrees.Planar.relWindow
#print axioms HeunSpectralTrees.Planar.relWindow

#check HeunSpectralTrees.Planar.ArmChart.mem
#print HeunSpectralTrees.Planar.ArmChart.mem
#print axioms HeunSpectralTrees.Planar.ArmChart.mem

#check HeunSpectralTrees.Planar.ArmChart.ne
#print HeunSpectralTrees.Planar.ArmChart.ne
#print axioms HeunSpectralTrees.Planar.ArmChart.ne

#check HeunSpectralTrees.Planar.ArmChart.avoid
#print HeunSpectralTrees.Planar.ArmChart.avoid
#print axioms HeunSpectralTrees.Planar.ArmChart.avoid

#check HeunSpectralTrees.Planar.ArmChart.open_small
#print HeunSpectralTrees.Planar.ArmChart.open_small
#print axioms HeunSpectralTrees.Planar.ArmChart.open_small

#check HeunSpectralTrees.Selection.MatchedFans.plane_id
#print HeunSpectralTrees.Selection.MatchedFans.plane_id
#print axioms HeunSpectralTrees.Selection.MatchedFans.plane_id

#check HeunSpectralTrees.Selection.MatchedFans.ray_eq
#print HeunSpectralTrees.Selection.MatchedFans.ray_eq
#print axioms HeunSpectralTrees.Selection.MatchedFans.ray_eq

#check HeunSpectralTrees.Selection.matched_fans_unique
#print HeunSpectralTrees.Selection.matched_fans_unique
#print axioms HeunSpectralTrees.Selection.matched_fans_unique

#check HeunSpectralTrees.Geometry.RootExpansion.branch_endpoint
#print HeunSpectralTrees.Geometry.RootExpansion.branch_endpoint
#print axioms HeunSpectralTrees.Geometry.RootExpansion.branch_endpoint

#check HeunSpectralTrees.Geometry.im_sign_of_scale
#print HeunSpectralTrees.Geometry.im_sign_of_scale
#print axioms HeunSpectralTrees.Geometry.im_sign_of_scale

#check HeunSpectralTrees.Geometry.angular_lower
#print HeunSpectralTrees.Geometry.angular_lower
#print axioms HeunSpectralTrees.Geometry.angular_lower

#check HeunSpectralTrees.Geometry.RootExpansion.power_transverse
#print HeunSpectralTrees.Geometry.RootExpansion.power_transverse
#print axioms HeunSpectralTrees.Geometry.RootExpansion.power_transverse

#check HeunSpectralTrees.Periods.sectorAngle
#print HeunSpectralTrees.Periods.sectorAngle
#print axioms HeunSpectralTrees.Periods.sectorAngle

#check HeunSpectralTrees.Periods.sectorAngle_info
#print HeunSpectralTrees.Periods.sectorAngle_info
#print axioms HeunSpectralTrees.Periods.sectorAngle_info

#check HeunSpectralTrees.Periods.cross_end_corners
#print HeunSpectralTrees.Periods.cross_end_corners
#print axioms HeunSpectralTrees.Periods.cross_end_corners

#check HeunSpectralTrees.Planar.Chart
#print HeunSpectralTrees.Planar.Chart
#print axioms HeunSpectralTrees.Planar.Chart

#check HeunSpectralTrees.Planar.chart_of_arm
#print HeunSpectralTrees.Planar.chart_of_arm
#print axioms HeunSpectralTrees.Planar.chart_of_arm

#check HeunSpectralTrees.Planar.Chart.turn
#print HeunSpectralTrees.Planar.Chart.turn
#print axioms HeunSpectralTrees.Planar.Chart.turn

#check HeunSpectralTrees.Planar.Chart.ends
#print HeunSpectralTrees.Planar.Chart.ends
#print axioms HeunSpectralTrees.Planar.Chart.ends

#check HeunSpectralTrees.Planar.Chart.ends_finite
#print HeunSpectralTrees.Planar.Chart.ends_finite
#print axioms HeunSpectralTrees.Planar.Chart.ends_finite

#check HeunSpectralTrees.Planar.Chart.ends_subset
#print HeunSpectralTrees.Planar.Chart.ends_subset
#print axioms HeunSpectralTrees.Planar.Chart.ends_subset

#check HeunSpectralTrees.Planar.Chart.cover
#print HeunSpectralTrees.Planar.Chart.cover
#print axioms HeunSpectralTrees.Planar.Chart.cover

#check HeunSpectralTrees.Planar.Chart.mem_cover
#print HeunSpectralTrees.Planar.Chart.mem_cover
#print axioms HeunSpectralTrees.Planar.Chart.mem_cover

#check HeunSpectralTrees.Planar.Chart.clean
#print HeunSpectralTrees.Planar.Chart.clean
#print axioms HeunSpectralTrees.Planar.Chart.clean

#check HeunSpectralTrees.Planar.finite_marks
#print HeunSpectralTrees.Planar.finite_marks
#print axioms HeunSpectralTrees.Planar.finite_marks

#check HeunSpectralTrees.LowRadial.sorted_realization
#print HeunSpectralTrees.LowRadial.sorted_realization
#print axioms HeunSpectralTrees.LowRadial.sorted_realization

#check HeunSpectralTrees.LowRadial.sorted_unique
#print HeunSpectralTrees.LowRadial.sorted_unique
#print axioms HeunSpectralTrees.LowRadial.sorted_unique

#check HeunSpectralTrees.LowRadial.continuous_of_rigidity
#print HeunSpectralTrees.LowRadial.continuous_of_rigidity
#print axioms HeunSpectralTrees.LowRadial.continuous_of_rigidity

#check HeunSpectralTrees.LowRadial.moving_of_rigidity
#print HeunSpectralTrees.LowRadial.moving_of_rigidity
#print axioms HeunSpectralTrees.LowRadial.moving_of_rigidity

#check HeunSpectralTrees.Geometry.negative_linear_term
#print HeunSpectralTrees.Geometry.negative_linear_term
#print axioms HeunSpectralTrees.Geometry.negative_linear_term

#check HeunSpectralTrees.Geometry.RootExpansion.shift_transverse
#print HeunSpectralTrees.Geometry.RootExpansion.shift_transverse
#print axioms HeunSpectralTrees.Geometry.RootExpansion.shift_transverse

#check HeunSpectralTrees.Periods.raySheet
#print HeunSpectralTrees.Periods.raySheet
#print axioms HeunSpectralTrees.Periods.raySheet

#check HeunSpectralTrees.Periods.sectorIntegral
#print HeunSpectralTrees.Periods.sectorIntegral
#print axioms HeunSpectralTrees.Periods.sectorIntegral

#check HeunSpectralTrees.Periods.ray_sheet_cover
#print HeunSpectralTrees.Periods.ray_sheet_cover
#print axioms HeunSpectralTrees.Periods.ray_sheet_cover

#check HeunSpectralTrees.Periods.ray_sheet_integral
#print HeunSpectralTrees.Periods.ray_sheet_integral
#print axioms HeunSpectralTrees.Periods.ray_sheet_integral

#check HeunSpectralTrees.Periods.SectorCycle
#print HeunSpectralTrees.Periods.SectorCycle
#print axioms HeunSpectralTrees.Periods.SectorCycle

#check HeunSpectralTrees.Periods.sector_angle_integral
#print HeunSpectralTrees.Periods.sector_angle_integral
#print axioms HeunSpectralTrees.Periods.sector_angle_integral

#check HeunSpectralTrees.Planar.Chart.marks
#print HeunSpectralTrees.Planar.Chart.marks
#print axioms HeunSpectralTrees.Planar.Chart.marks

#check HeunSpectralTrees.Planar.Chart.marks_finite
#print HeunSpectralTrees.Planar.Chart.marks_finite
#print axioms HeunSpectralTrees.Planar.Chart.marks_finite

#check HeunSpectralTrees.Planar.Piece
#print HeunSpectralTrees.Planar.Piece
#print axioms HeunSpectralTrees.Planar.Piece

#check HeunSpectralTrees.Planar.Chart.split_at
#print HeunSpectralTrees.Planar.Chart.split_at
#print axioms HeunSpectralTrees.Planar.Chart.split_at

#check HeunSpectralTrees.Planar.Piece.nonempty
#print HeunSpectralTrees.Planar.Piece.nonempty
#print axioms HeunSpectralTrees.Planar.Piece.nonempty

#check HeunSpectralTrees.Planar.Piece.window
#print HeunSpectralTrees.Planar.Piece.window
#print axioms HeunSpectralTrees.Planar.Piece.window

#check HeunSpectralTrees.Planar.Piece.continuous
#print HeunSpectralTrees.Planar.Piece.continuous
#print axioms HeunSpectralTrees.Planar.Piece.continuous

#check HeunSpectralTrees.Planar.Piece.connected
#print HeunSpectralTrees.Planar.Piece.connected
#print axioms HeunSpectralTrees.Planar.Piece.connected

#check HeunSpectralTrees.Planar.Piece.closure
#print HeunSpectralTrees.Planar.Piece.closure
#print axioms HeunSpectralTrees.Planar.Piece.closure

#check HeunSpectralTrees.Selection.equal_widths
#print HeunSpectralTrees.Selection.equal_widths
#print axioms HeunSpectralTrees.Selection.equal_widths

#check HeunSpectralTrees.Selection.shifted_fan
#print HeunSpectralTrees.Selection.shifted_fan
#print axioms HeunSpectralTrees.Selection.shifted_fan

#check HeunSpectralTrees.Selection.rotated_fan
#print HeunSpectralTrees.Selection.rotated_fan
#print axioms HeunSpectralTrees.Selection.rotated_fan

#check HeunSpectralTrees.Selection.equal_length_rotation
#print HeunSpectralTrees.Selection.equal_length_rotation
#print axioms HeunSpectralTrees.Selection.equal_length_rotation

#check HeunSpectralTrees.Selection.sorted_prescribed
#print HeunSpectralTrees.Selection.sorted_prescribed
#print axioms HeunSpectralTrees.Selection.sorted_prescribed

#check HeunSpectralTrees.Selection.realize_simplex
#print HeunSpectralTrees.Selection.realize_simplex
#print axioms HeunSpectralTrees.Selection.realize_simplex

#check HeunSpectralTrees.Selection.ties_connected
#print HeunSpectralTrees.Selection.ties_connected
#print axioms HeunSpectralTrees.Selection.ties_connected

#check HeunSpectralTrees.Selection.joint_connected
#print HeunSpectralTrees.Selection.joint_connected
#print axioms HeunSpectralTrees.Selection.joint_connected

#check HeunSpectralTrees.LowRadial.beforeAngle
#print HeunSpectralTrees.LowRadial.beforeAngle
#print axioms HeunSpectralTrees.LowRadial.beforeAngle

#check HeunSpectralTrees.LowRadial.assignedEnd
#print HeunSpectralTrees.LowRadial.assignedEnd
#print axioms HeunSpectralTrees.LowRadial.assignedEnd

#check HeunSpectralTrees.LowRadial.before_zero
#print HeunSpectralTrees.LowRadial.before_zero
#print axioms HeunSpectralTrees.LowRadial.before_zero

#check HeunSpectralTrees.LowRadial.before_strict
#print HeunSpectralTrees.LowRadial.before_strict
#print axioms HeunSpectralTrees.LowRadial.before_strict

#check HeunSpectralTrees.LowRadial.before_total
#print HeunSpectralTrees.LowRadial.before_total
#print axioms HeunSpectralTrees.LowRadial.before_total

#check HeunSpectralTrees.LowRadial.assigned_sorted
#print HeunSpectralTrees.LowRadial.assigned_sorted
#print axioms HeunSpectralTrees.LowRadial.assigned_sorted

#check HeunSpectralTrees.LowRadial.before_next
#print HeunSpectralTrees.LowRadial.before_next
#print axioms HeunSpectralTrees.LowRadial.before_next

#check HeunSpectralTrees.LowRadial.assigned_next
#print HeunSpectralTrees.LowRadial.assigned_next
#print axioms HeunSpectralTrees.LowRadial.assigned_next

#check HeunSpectralTrees.Geometry.TipPairAt
#print HeunSpectralTrees.Geometry.TipPairAt
#print axioms HeunSpectralTrees.Geometry.TipPairAt

#check HeunSpectralTrees.Geometry.TipPair
#print HeunSpectralTrees.Geometry.TipPair
#print axioms HeunSpectralTrees.Geometry.TipPair

#check HeunSpectralTrees.Geometry.next_antipode
#print HeunSpectralTrees.Geometry.next_antipode
#print axioms HeunSpectralTrees.Geometry.next_antipode

#check HeunSpectralTrees.Geometry.RootInput.tip_pair
#print HeunSpectralTrees.Geometry.RootInput.tip_pair
#print axioms HeunSpectralTrees.Geometry.RootInput.tip_pair

#check HeunSpectralTrees.Periods.sector_cycles
#print HeunSpectralTrees.Periods.sector_cycles
#print axioms HeunSpectralTrees.Periods.sector_cycles

#check HeunSpectralTrees.Periods.mass_period
#print HeunSpectralTrees.Periods.mass_period
#print axioms HeunSpectralTrees.Periods.mass_period

#check HeunSpectralTrees.Planar.subwindow
#print HeunSpectralTrees.Planar.subwindow
#print axioms HeunSpectralTrees.Planar.subwindow

#check HeunSpectralTrees.Planar.Piece.start
#print HeunSpectralTrees.Planar.Piece.start
#print axioms HeunSpectralTrees.Planar.Piece.start

#check HeunSpectralTrees.Planar.Piece.stop
#print HeunSpectralTrees.Planar.Piece.stop
#print axioms HeunSpectralTrees.Planar.Piece.stop

#check HeunSpectralTrees.Planar.Piece.ends_ne
#print HeunSpectralTrees.Planar.Piece.ends_ne
#print axioms HeunSpectralTrees.Planar.Piece.ends_ne

#check HeunSpectralTrees.Planar.Piece.endpoint
#print HeunSpectralTrees.Planar.Piece.endpoint
#print axioms HeunSpectralTrees.Planar.Piece.endpoint

#check HeunSpectralTrees.Planar.Piece.subset
#print HeunSpectralTrees.Planar.Piece.subset
#print axioms HeunSpectralTrees.Planar.Piece.subset

#check HeunSpectralTrees.Planar.Piece.maximal
#print HeunSpectralTrees.Planar.Piece.maximal
#print axioms HeunSpectralTrees.Planar.Piece.maximal

#check HeunSpectralTrees.Planar.Piece.eq_of_common
#print HeunSpectralTrees.Planar.Piece.eq_of_common
#print axioms HeunSpectralTrees.Planar.Piece.eq_of_common

#check HeunSpectralTrees.spectral_limit
#print HeunSpectralTrees.spectral_limit
#print axioms HeunSpectralTrees.spectral_limit

#check HeunSpectralTrees.spectral_selection
#print HeunSpectralTrees.spectral_selection
#print axioms HeunSpectralTrees.spectral_selection

#check HeunSpectralTrees.Selection.stieltjes_counts
#print HeunSpectralTrees.Selection.stieltjes_counts
#print axioms HeunSpectralTrees.Selection.stieltjes_counts

#check HeunSpectralTrees.Selection.tip_power
#print HeunSpectralTrees.Selection.tip_power
#print axioms HeunSpectralTrees.Selection.tip_power

#check HeunSpectralTrees.Selection.axis_ratio_deriv
#print HeunSpectralTrees.Selection.axis_ratio_deriv
#print axioms HeunSpectralTrees.Selection.axis_ratio_deriv

#check HeunSpectralTrees.Selection.axis_ratio_zero
#print HeunSpectralTrees.Selection.axis_ratio_zero
#print axioms HeunSpectralTrees.Selection.axis_ratio_zero

#check HeunSpectralTrees.Selection.power_imaginary_bound
#print HeunSpectralTrees.Selection.power_imaginary_bound
#print axioms HeunSpectralTrees.Selection.power_imaginary_bound

#check HeunSpectralTrees.Selection.polynomial_drift_real
#print HeunSpectralTrees.Selection.polynomial_drift_real
#print axioms HeunSpectralTrees.Selection.polynomial_drift_real

#check HeunSpectralTrees.Selection.phase_step_pow
#print HeunSpectralTrees.Selection.phase_step_pow
#print axioms HeunSpectralTrees.Selection.phase_step_pow

#check HeunSpectralTrees.Selection.regular_polynomial
#print HeunSpectralTrees.Selection.regular_polynomial
#print axioms HeunSpectralTrees.Selection.regular_polynomial

#check HeunSpectralTrees.LowRadial.pathWidth
#print HeunSpectralTrees.LowRadial.pathWidth
#print axioms HeunSpectralTrees.LowRadial.pathWidth

#check HeunSpectralTrees.LowRadial.pathEnd
#print HeunSpectralTrees.LowRadial.pathEnd
#print axioms HeunSpectralTrees.LowRadial.pathEnd

#check HeunSpectralTrees.LowRadial.pathWidth_pos
#print HeunSpectralTrees.LowRadial.pathWidth_pos
#print axioms HeunSpectralTrees.LowRadial.pathWidth_pos

#check HeunSpectralTrees.LowRadial.pathWidth_total
#print HeunSpectralTrees.LowRadial.pathWidth_total
#print axioms HeunSpectralTrees.LowRadial.pathWidth_total

#check HeunSpectralTrees.LowRadial.pathEnd_sorted
#print HeunSpectralTrees.LowRadial.pathEnd_sorted
#print axioms HeunSpectralTrees.LowRadial.pathEnd_sorted

#check HeunSpectralTrees.LowRadial.pathEnd_continuous
#print HeunSpectralTrees.LowRadial.pathEnd_continuous
#print axioms HeunSpectralTrees.LowRadial.pathEnd_continuous

#check HeunSpectralTrees.LowRadial.pathWidth_small
#print HeunSpectralTrees.LowRadial.pathWidth_small
#print axioms HeunSpectralTrees.LowRadial.pathWidth_small

#check HeunSpectralTrees.Geometry.real_contact
#print HeunSpectralTrees.Geometry.real_contact
#print axioms HeunSpectralTrees.Geometry.real_contact

#check HeunSpectralTrees.Geometry.winner_germ
#print HeunSpectralTrees.Geometry.winner_germ
#print axioms HeunSpectralTrees.Geometry.winner_germ

#check HeunSpectralTrees.Planar.edgeSet
#print HeunSpectralTrees.Planar.edgeSet
#print axioms HeunSpectralTrees.Planar.edgeSet

#check HeunSpectralTrees.Planar.edge
#print HeunSpectralTrees.Planar.edge
#print axioms HeunSpectralTrees.Planar.edge

#check HeunSpectralTrees.Planar.Subdivision
#print HeunSpectralTrees.Planar.Subdivision
#print axioms HeunSpectralTrees.Planar.Subdivision

#check HeunSpectralTrees.Planar.exists_subdivision
#print HeunSpectralTrees.Planar.exists_subdivision
#print axioms HeunSpectralTrees.Planar.exists_subdivision

#check HeunSpectralTrees.Planar.Subdivision.covers
#print HeunSpectralTrees.Planar.Subdivision.covers
#print axioms HeunSpectralTrees.Planar.Subdivision.covers

#check HeunSpectralTrees.Planar.edge_disjoint
#print HeunSpectralTrees.Planar.edge_disjoint
#print axioms HeunSpectralTrees.Planar.edge_disjoint

#check HeunSpectralTrees.Planar.edgeStart
#print HeunSpectralTrees.Planar.edgeStart
#print axioms HeunSpectralTrees.Planar.edgeStart

#check HeunSpectralTrees.Planar.edgeStop
#print HeunSpectralTrees.Planar.edgeStop
#print axioms HeunSpectralTrees.Planar.edgeStop

#check HeunSpectralTrees.Planar.edge_ends_ne
#print HeunSpectralTrees.Planar.edge_ends_ne
#print axioms HeunSpectralTrees.Planar.edge_ends_ne

#check HeunSpectralTrees.Planar.edge_endpoint
#print HeunSpectralTrees.Planar.edge_endpoint
#print axioms HeunSpectralTrees.Planar.edge_endpoint

#check HeunSpectralTrees.exterior_branch
#print HeunSpectralTrees.exterior_branch
#print axioms HeunSpectralTrees.exterior_branch

#check HeunSpectralTrees.spectral_jump
#print HeunSpectralTrees.spectral_jump
#print axioms HeunSpectralTrees.spectral_jump

#check HeunSpectralTrees.spectral_height
#print HeunSpectralTrees.spectral_height
#print axioms HeunSpectralTrees.spectral_height

#check HeunSpectralTrees.weak_and_hausdorff
#print HeunSpectralTrees.weak_and_hausdorff
#print axioms HeunSpectralTrees.weak_and_hausdorff

#check HeunSpectralTrees.uniform_determinant
#print HeunSpectralTrees.uniform_determinant
#print axioms HeunSpectralTrees.uniform_determinant

#check HeunSpectralTrees.joint_lines
#print HeunSpectralTrees.joint_lines
#print axioms HeunSpectralTrees.joint_lines

#check HeunSpectralTrees.eventual_joint_lines
#print HeunSpectralTrees.eventual_joint_lines
#print axioms HeunSpectralTrees.eventual_joint_lines

#check HeunSpectralTrees.Selection.uniform_ray_property
#print HeunSpectralTrees.Selection.uniform_ray_property
#print axioms HeunSpectralTrees.Selection.uniform_ray_property

#check HeunSpectralTrees.Selection.RayMotion
#print HeunSpectralTrees.Selection.RayMotion
#print axioms HeunSpectralTrees.Selection.RayMotion

#check HeunSpectralTrees.Selection.moving_offset
#print HeunSpectralTrees.Selection.moving_offset
#print axioms HeunSpectralTrees.Selection.moving_offset

#check HeunSpectralTrees.Selection.RayMotion.avoid
#print HeunSpectralTrees.Selection.RayMotion.avoid
#print axioms HeunSpectralTrees.Selection.RayMotion.avoid

#check HeunSpectralTrees.Selection.axis_real_ratio
#print HeunSpectralTrees.Selection.axis_real_ratio
#print axioms HeunSpectralTrees.Selection.axis_real_ratio

#check HeunSpectralTrees.Selection.axis_direction_constant
#print HeunSpectralTrees.Selection.axis_direction_constant
#print axioms HeunSpectralTrees.Selection.axis_direction_constant

#check HeunSpectralTrees.Selection.axis_positive_factor
#print HeunSpectralTrees.Selection.axis_positive_factor
#print axioms HeunSpectralTrees.Selection.axis_positive_factor

#check HeunSpectralTrees.LowRadial.rescale_fan
#print HeunSpectralTrees.LowRadial.rescale_fan
#print axioms HeunSpectralTrees.LowRadial.rescale_fan

#check HeunSpectralTrees.LowRadial.fan_full
#print HeunSpectralTrees.LowRadial.fan_full
#print axioms HeunSpectralTrees.LowRadial.fan_full

#check HeunSpectralTrees.LowRadial.normalize_fan
#print HeunSpectralTrees.LowRadial.normalize_fan
#print axioms HeunSpectralTrees.LowRadial.normalize_fan

#check HeunSpectralTrees.Geometry.RootInput.moment_of_winner
#print HeunSpectralTrees.Geometry.RootInput.moment_of_winner
#print axioms HeunSpectralTrees.Geometry.RootInput.moment_of_winner

#check HeunSpectralTrees.Geometry.TipPairAt.swap
#print HeunSpectralTrees.Geometry.TipPairAt.swap
#print axioms HeunSpectralTrees.Geometry.TipPairAt.swap

#check HeunSpectralTrees.Periods.selected_variation
#print HeunSpectralTrees.Periods.selected_variation
#print axioms HeunSpectralTrees.Periods.selected_variation

#check HeunSpectralTrees.Planar.Arc
#print HeunSpectralTrees.Planar.Arc
#print axioms HeunSpectralTrees.Planar.Arc

#check HeunSpectralTrees.Planar.Arc.reverse
#print HeunSpectralTrees.Planar.Arc.reverse
#print axioms HeunSpectralTrees.Planar.Arc.reverse

#check HeunSpectralTrees.Planar.stretch
#print HeunSpectralTrees.Planar.stretch
#print axioms HeunSpectralTrees.Planar.stretch

#check HeunSpectralTrees.Planar.stretch_zero
#print HeunSpectralTrees.Planar.stretch_zero
#print axioms HeunSpectralTrees.Planar.stretch_zero

#check HeunSpectralTrees.Planar.stretch_one
#print HeunSpectralTrees.Planar.stretch_one
#print axioms HeunSpectralTrees.Planar.stretch_one

#check HeunSpectralTrees.Planar.stretch_strict
#print HeunSpectralTrees.Planar.stretch_strict
#print axioms HeunSpectralTrees.Planar.stretch_strict

#check HeunSpectralTrees.Planar.stretch_maps
#print HeunSpectralTrees.Planar.stretch_maps
#print axioms HeunSpectralTrees.Planar.stretch_maps

#check HeunSpectralTrees.Planar.stretch_image
#print HeunSpectralTrees.Planar.stretch_image
#print axioms HeunSpectralTrees.Planar.stretch_image

#check HeunSpectralTrees.Planar.Piece.injective
#print HeunSpectralTrees.Planar.Piece.injective
#print axioms HeunSpectralTrees.Planar.Piece.injective

#check HeunSpectralTrees.Planar.Piece.path
#print HeunSpectralTrees.Planar.Piece.path
#print axioms HeunSpectralTrees.Planar.Piece.path

#check HeunSpectralTrees.exists_operator
#print HeunSpectralTrees.exists_operator
#print axioms HeunSpectralTrees.exists_operator

#check HeunSpectralTrees.auxiliary_criterion
#print HeunSpectralTrees.auxiliary_criterion
#print axioms HeunSpectralTrees.auxiliary_criterion

#check HeunSpectralTrees.levelPotential
#print HeunSpectralTrees.levelPotential
#print axioms HeunSpectralTrees.levelPotential

#check HeunSpectralTrees.auxiliary_witness
#print HeunSpectralTrees.auxiliary_witness
#print axioms HeunSpectralTrees.auxiliary_witness

#check HeunSpectralTrees.Selection.turn_compare
#print HeunSpectralTrees.Selection.turn_compare
#print axioms HeunSpectralTrees.Selection.turn_compare

#check HeunSpectralTrees.Selection.RayMotion.turn
#print HeunSpectralTrees.Selection.RayMotion.turn
#print axioms HeunSpectralTrees.Selection.RayMotion.turn

#check HeunSpectralTrees.Selection.regular_axes
#print HeunSpectralTrees.Selection.regular_axes
#print axioms HeunSpectralTrees.Selection.regular_axes

#check HeunSpectralTrees.LowRadial.end_ne
#print HeunSpectralTrees.LowRadial.end_ne
#print axioms HeunSpectralTrees.LowRadial.end_ne

#check HeunSpectralTrees.LowRadial.final_width
#print HeunSpectralTrees.LowRadial.final_width
#print axioms HeunSpectralTrees.LowRadial.final_width

#check HeunSpectralTrees.LowRadial.final_ends
#print HeunSpectralTrees.LowRadial.final_ends
#print axioms HeunSpectralTrees.LowRadial.final_ends

#check HeunSpectralTrees.LowRadial.realized_lengths
#print HeunSpectralTrees.LowRadial.realized_lengths
#print axioms HeunSpectralTrees.LowRadial.realized_lengths

#check HeunSpectralTrees.Geometry.RootInput.tied_pair
#print HeunSpectralTrees.Geometry.RootInput.tied_pair
#print axioms HeunSpectralTrees.Geometry.RootInput.tied_pair

#check HeunSpectralTrees.Geometry.RootInput.tied_equal
#print HeunSpectralTrees.Geometry.RootInput.tied_equal
#print axioms HeunSpectralTrees.Geometry.RootInput.tied_equal

#check HeunSpectralTrees.Geometry.RootInput.tied_oriented
#print HeunSpectralTrees.Geometry.RootInput.tied_oriented
#print axioms HeunSpectralTrees.Geometry.RootInput.tied_oriented

#check HeunSpectralTrees.Planar.Piece.left
#print HeunSpectralTrees.Planar.Piece.left
#print axioms HeunSpectralTrees.Planar.Piece.left

#check HeunSpectralTrees.Planar.Piece.right
#print HeunSpectralTrees.Planar.Piece.right
#print axioms HeunSpectralTrees.Planar.Piece.right

#check HeunSpectralTrees.Planar.Piece.inner
#print HeunSpectralTrees.Planar.Piece.inner
#print axioms HeunSpectralTrees.Planar.Piece.inner

#check HeunSpectralTrees.Planar.Piece.gap
#print HeunSpectralTrees.Planar.Piece.gap
#print axioms HeunSpectralTrees.Planar.Piece.gap

#check HeunSpectralTrees.Planar.Piece.left_law
#print HeunSpectralTrees.Planar.Piece.left_law
#print axioms HeunSpectralTrees.Planar.Piece.left_law

#check HeunSpectralTrees.Planar.Piece.right_law
#print HeunSpectralTrees.Planar.Piece.right_law
#print axioms HeunSpectralTrees.Planar.Piece.right_law

#check HeunSpectralTrees.Planar.Piece.mass_balance
#print HeunSpectralTrees.Planar.Piece.mass_balance
#print axioms HeunSpectralTrees.Planar.Piece.mass_balance

#check HeunSpectralTrees.Selection.different_turns
#print HeunSpectralTrees.Selection.different_turns
#print axioms HeunSpectralTrees.Selection.different_turns

#check HeunSpectralTrees.Selection.RayMotion.compact_inside
#print HeunSpectralTrees.Selection.RayMotion.compact_inside
#print axioms HeunSpectralTrees.Selection.RayMotion.compact_inside

#check HeunSpectralTrees.Selection.RayMotion.measure_limit
#print HeunSpectralTrees.Selection.RayMotion.measure_limit
#print axioms HeunSpectralTrees.Selection.RayMotion.measure_limit

#check HeunSpectralTrees.LowRadial.realizations_from_fan
#print HeunSpectralTrees.LowRadial.realizations_from_fan
#print axioms HeunSpectralTrees.LowRadial.realizations_from_fan

#check HeunSpectralTrees.LowRadial.choose_path
#print HeunSpectralTrees.LowRadial.choose_path
#print axioms HeunSpectralTrees.LowRadial.choose_path

#check HeunSpectralTrees.Geometry.inverse_radial_sign
#print HeunSpectralTrees.Geometry.inverse_radial_sign
#print axioms HeunSpectralTrees.Geometry.inverse_radial_sign

#check HeunSpectralTrees.Geometry.inverse_imaginary
#print HeunSpectralTrees.Geometry.inverse_imaginary
#print axioms HeunSpectralTrees.Geometry.inverse_imaginary

#check HeunSpectralTrees.Geometry.tipLevel
#print HeunSpectralTrees.Geometry.tipLevel
#print axioms HeunSpectralTrees.Geometry.tipLevel

#check HeunSpectralTrees.Geometry.TipPairAt.angular
#print HeunSpectralTrees.Geometry.TipPairAt.angular
#print axioms HeunSpectralTrees.Geometry.TipPairAt.angular

#check HeunSpectralTrees.Geometry.angular_mono
#print HeunSpectralTrees.Geometry.angular_mono
#print axioms HeunSpectralTrees.Geometry.angular_mono

#check HeunSpectralTrees.Planar.Flag
#print HeunSpectralTrees.Planar.Flag
#print axioms HeunSpectralTrees.Planar.Flag

#check HeunSpectralTrees.Planar.Flag.base
#print HeunSpectralTrees.Planar.Flag.base
#print axioms HeunSpectralTrees.Planar.Flag.base

#check HeunSpectralTrees.Planar.Flag.target
#print HeunSpectralTrees.Planar.Flag.target
#print axioms HeunSpectralTrees.Planar.Flag.target

#check HeunSpectralTrees.Planar.Flag.pathSet
#print HeunSpectralTrees.Planar.Flag.pathSet
#print axioms HeunSpectralTrees.Planar.Flag.pathSet

#check HeunSpectralTrees.Planar.Flag.path
#print HeunSpectralTrees.Planar.Flag.path
#print axioms HeunSpectralTrees.Planar.Flag.path

#check HeunSpectralTrees.Planar.Flag.weight
#print HeunSpectralTrees.Planar.Flag.weight
#print axioms HeunSpectralTrees.Planar.Flag.weight

#check HeunSpectralTrees.Planar.Flag.gap
#print HeunSpectralTrees.Planar.Flag.gap
#print axioms HeunSpectralTrees.Planar.Flag.gap

#check HeunSpectralTrees.Planar.Flag.ext
#print HeunSpectralTrees.Planar.Flag.ext
#print axioms HeunSpectralTrees.Planar.Flag.ext

#check HeunSpectralTrees.Planar.Arc.tends
#print HeunSpectralTrees.Planar.Arc.tends
#print axioms HeunSpectralTrees.Planar.Arc.tends

#check HeunSpectralTrees.Planar.Flag.subset
#print HeunSpectralTrees.Planar.Flag.subset
#print axioms HeunSpectralTrees.Planar.Flag.subset

#check HeunSpectralTrees.Selection.RayMotion.compact_agree
#print HeunSpectralTrees.Selection.RayMotion.compact_agree
#print axioms HeunSpectralTrees.Selection.RayMotion.compact_agree

#check HeunSpectralTrees.Selection.RayMotion.count_limit
#print HeunSpectralTrees.Selection.RayMotion.count_limit
#print axioms HeunSpectralTrees.Selection.RayMotion.count_limit

#check HeunSpectralTrees.Selection.MotionEnd
#print HeunSpectralTrees.Selection.MotionEnd
#print axioms HeunSpectralTrees.Selection.MotionEnd

#check HeunSpectralTrees.Selection.MotionEnd.of_patch
#print HeunSpectralTrees.Selection.MotionEnd.of_patch
#print axioms HeunSpectralTrees.Selection.MotionEnd.of_patch

#check HeunSpectralTrees.Selection.motion_end
#print HeunSpectralTrees.Selection.motion_end
#print axioms HeunSpectralTrees.Selection.motion_end

#check HeunSpectralTrees.Selection.outgoing
#print HeunSpectralTrees.Selection.outgoing
#print axioms HeunSpectralTrees.Selection.outgoing

#check HeunSpectralTrees.Selection.MotionEnd.outgoing_limit
#print HeunSpectralTrees.Selection.MotionEnd.outgoing_limit
#print axioms HeunSpectralTrees.Selection.MotionEnd.outgoing_limit

#check HeunSpectralTrees.LowRadial.symmetric_realization
#print HeunSpectralTrees.LowRadial.symmetric_realization
#print axioms HeunSpectralTrees.LowRadial.symmetric_realization

#check HeunSpectralTrees.LowRadial.motion_at_scale
#print HeunSpectralTrees.LowRadial.motion_at_scale
#print axioms HeunSpectralTrees.LowRadial.motion_at_scale

#check HeunSpectralTrees.Geometry.level_inverse
#print HeunSpectralTrees.Geometry.level_inverse
#print axioms HeunSpectralTrees.Geometry.level_inverse

#check HeunSpectralTrees.Geometry.tipSector
#print HeunSpectralTrees.Geometry.tipSector
#print axioms HeunSpectralTrees.Geometry.tipSector

#check HeunSpectralTrees.Geometry.polar_in_tipSector
#print HeunSpectralTrees.Geometry.polar_in_tipSector
#print axioms HeunSpectralTrees.Geometry.polar_in_tipSector

#check HeunSpectralTrees.Geometry.tipSector_open
#print HeunSpectralTrees.Geometry.tipSector_open
#print axioms HeunSpectralTrees.Geometry.tipSector_open

#check HeunSpectralTrees.Geometry.tipSector_mem
#print HeunSpectralTrees.Geometry.tipSector_mem
#print axioms HeunSpectralTrees.Geometry.tipSector_mem

#check HeunSpectralTrees.Planar.lift_near_start
#print HeunSpectralTrees.Planar.lift_near_start
#print axioms HeunSpectralTrees.Planar.lift_near_start

#check HeunSpectralTrees.Planar.limit_of_ordered_gaps
#print HeunSpectralTrees.Planar.limit_of_ordered_gaps
#print axioms HeunSpectralTrees.Planar.limit_of_ordered_gaps

#check HeunSpectralTrees.Selection.MotionEnd.near
#print HeunSpectralTrees.Selection.MotionEnd.near
#print axioms HeunSpectralTrees.Selection.MotionEnd.near

#check HeunSpectralTrees.Selection.MotionEnd.outgoing_fixed
#print HeunSpectralTrees.Selection.MotionEnd.outgoing_fixed
#print axioms HeunSpectralTrees.Selection.MotionEnd.outgoing_fixed

#check HeunSpectralTrees.Selection.MotionEnd.outgoing_control
#print HeunSpectralTrees.Selection.MotionEnd.outgoing_control
#print axioms HeunSpectralTrees.Selection.MotionEnd.outgoing_control

#check HeunSpectralTrees.Selection.motionConstant
#print HeunSpectralTrees.Selection.motionConstant
#print axioms HeunSpectralTrees.Selection.motionConstant

#check HeunSpectralTrees.Selection.MotionReady
#print HeunSpectralTrees.Selection.MotionReady
#print axioms HeunSpectralTrees.Selection.MotionReady

#check HeunSpectralTrees.Selection.motion_ready
#print HeunSpectralTrees.Selection.motion_ready
#print axioms HeunSpectralTrees.Selection.motion_ready

#check HeunSpectralTrees.Selection.motion_velocity
#print HeunSpectralTrees.Selection.motion_velocity
#print axioms HeunSpectralTrees.Selection.motion_velocity

#check HeunSpectralTrees.Selection.motion_constant
#print HeunSpectralTrees.Selection.motion_constant
#print axioms HeunSpectralTrees.Selection.motion_constant

#check HeunSpectralTrees.LowRadial.interpolate_fan
#print HeunSpectralTrees.LowRadial.interpolate_fan
#print axioms HeunSpectralTrees.LowRadial.interpolate_fan

#check HeunSpectralTrees.LowRadial.interpolate_axes
#print HeunSpectralTrees.LowRadial.interpolate_axes
#print axioms HeunSpectralTrees.LowRadial.interpolate_axes

#check HeunSpectralTrees.LowRadial.prescribed_ends
#print HeunSpectralTrees.LowRadial.prescribed_ends
#print axioms HeunSpectralTrees.LowRadial.prescribed_ends

#check HeunSpectralTrees.LowRadial.prescribed_lengths
#print HeunSpectralTrees.LowRadial.prescribed_lengths
#print axioms HeunSpectralTrees.LowRadial.prescribed_lengths

#check HeunSpectralTrees.Geometry.TipWindow
#print HeunSpectralTrees.Geometry.TipWindow
#print axioms HeunSpectralTrees.Geometry.TipWindow

#check HeunSpectralTrees.Geometry.RootInput.window
#print HeunSpectralTrees.Geometry.RootInput.window
#print axioms HeunSpectralTrees.Geometry.RootInput.window

#check HeunSpectralTrees.Geometry.TipWindow.near
#print HeunSpectralTrees.Geometry.TipWindow.near
#print axioms HeunSpectralTrees.Geometry.TipWindow.near

#check HeunSpectralTrees.Geometry.TipWindow.unique
#print HeunSpectralTrees.Geometry.TipWindow.unique
#print axioms HeunSpectralTrees.Geometry.TipWindow.unique

#check HeunSpectralTrees.Planar.single_window
#print HeunSpectralTrees.Planar.single_window
#print axioms HeunSpectralTrees.Planar.single_window

#check HeunSpectralTrees.Planar.Branches
#print HeunSpectralTrees.Planar.Branches
#print axioms HeunSpectralTrees.Planar.Branches

#check HeunSpectralTrees.Planar.strip
#print HeunSpectralTrees.Planar.strip
#print axioms HeunSpectralTrees.Planar.strip

#check HeunSpectralTrees.Planar.Tracks
#print HeunSpectralTrees.Planar.Tracks
#print axioms HeunSpectralTrees.Planar.Tracks

#check HeunSpectralTrees.Planar.exists_track
#print HeunSpectralTrees.Planar.exists_track
#print axioms HeunSpectralTrees.Planar.exists_track

#check HeunSpectralTrees.Planar.Tracks.unique
#print HeunSpectralTrees.Planar.Tracks.unique
#print axioms HeunSpectralTrees.Planar.Tracks.unique

#check HeunSpectralTrees.Selection.motion_join
#print HeunSpectralTrees.Selection.motion_join
#print axioms HeunSpectralTrees.Selection.motion_join

#check HeunSpectralTrees.Selection.continued
#print HeunSpectralTrees.Selection.continued
#print axioms HeunSpectralTrees.Selection.continued

#check HeunSpectralTrees.Selection.continued_early
#print HeunSpectralTrees.Selection.continued_early
#print axioms HeunSpectralTrees.Selection.continued_early

#check HeunSpectralTrees.Selection.continued_late
#print HeunSpectralTrees.Selection.continued_late
#print axioms HeunSpectralTrees.Selection.continued_late

#check HeunSpectralTrees.Selection.continued_continuous
#print HeunSpectralTrees.Selection.continued_continuous
#print axioms HeunSpectralTrees.Selection.continued_continuous

#check HeunSpectralTrees.Selection.continued_edge
#print HeunSpectralTrees.Selection.continued_edge
#print axioms HeunSpectralTrees.Selection.continued_edge

#check HeunSpectralTrees.Finite.Cycle.low_fan
#print HeunSpectralTrees.Finite.Cycle.low_fan
#print axioms HeunSpectralTrees.Finite.Cycle.low_fan

#check HeunSpectralTrees.Finite.low_orientation_of_interior
#print HeunSpectralTrees.Finite.low_orientation_of_interior
#print axioms HeunSpectralTrees.Finite.low_orientation_of_interior

#check HeunSpectralTrees.Finite.third_orientation
#print HeunSpectralTrees.Finite.third_orientation
#print axioms HeunSpectralTrees.Finite.third_orientation

#check HeunSpectralTrees.LowRadial.parametric_axes
#print HeunSpectralTrees.LowRadial.parametric_axes
#print axioms HeunSpectralTrees.LowRadial.parametric_axes

#check HeunSpectralTrees.LowRadial.widthSimplex
#print HeunSpectralTrees.LowRadial.widthSimplex
#print axioms HeunSpectralTrees.LowRadial.widthSimplex

#check HeunSpectralTrees.LowRadial.widthEnds
#print HeunSpectralTrees.LowRadial.widthEnds
#print axioms HeunSpectralTrees.LowRadial.widthEnds

#check HeunSpectralTrees.LowRadial.ends_continuous
#print HeunSpectralTrees.LowRadial.ends_continuous
#print axioms HeunSpectralTrees.LowRadial.ends_continuous

#check HeunSpectralTrees.LowRadial.ends_sorted
#print HeunSpectralTrees.LowRadial.ends_sorted
#print axioms HeunSpectralTrees.LowRadial.ends_sorted

#check HeunSpectralTrees.LowRadial.path_of_widths
#print HeunSpectralTrees.LowRadial.path_of_widths
#print axioms HeunSpectralTrees.LowRadial.path_of_widths

#check HeunSpectralTrees.LowRadial.simplex_realization
#print HeunSpectralTrees.LowRadial.simplex_realization
#print axioms HeunSpectralTrees.LowRadial.simplex_realization

#check HeunSpectralTrees.LowRadial.widths_match
#print HeunSpectralTrees.LowRadial.widths_match
#print axioms HeunSpectralTrees.LowRadial.widths_match

#check HeunSpectralTrees.Geometry.TipTrace
#print HeunSpectralTrees.Geometry.TipTrace
#print axioms HeunSpectralTrees.Geometry.TipTrace

#check HeunSpectralTrees.Geometry.TipWindow.trace
#print HeunSpectralTrees.Geometry.TipWindow.trace
#print axioms HeunSpectralTrees.Geometry.TipWindow.trace

#check HeunSpectralTrees.Geometry.TipTrace.identify
#print HeunSpectralTrees.Geometry.TipTrace.identify
#print axioms HeunSpectralTrees.Geometry.TipTrace.identify

#check HeunSpectralTrees.Geometry.TipTrace.analytic
#print HeunSpectralTrees.Geometry.TipTrace.analytic
#print axioms HeunSpectralTrees.Geometry.TipTrace.analytic

#check HeunSpectralTrees.Geometry.TipTrace.oriented
#print HeunSpectralTrees.Geometry.TipTrace.oriented
#print axioms HeunSpectralTrees.Geometry.TipTrace.oriented

#check HeunSpectralTrees.Planar.Tracks.parameter
#print HeunSpectralTrees.Planar.Tracks.parameter
#print axioms HeunSpectralTrees.Planar.Tracks.parameter

#check HeunSpectralTrees.Planar.Chart.short_segment
#print HeunSpectralTrees.Planar.Chart.short_segment
#print axioms HeunSpectralTrees.Planar.Chart.short_segment

#check HeunSpectralTrees.Planar.Tracks.contains
#print HeunSpectralTrees.Planar.Tracks.contains
#print axioms HeunSpectralTrees.Planar.Tracks.contains

#check HeunSpectralTrees.Planar.Tracks.injective
#print HeunSpectralTrees.Planar.Tracks.injective
#print axioms HeunSpectralTrees.Planar.Tracks.injective

#check HeunSpectralTrees.Selection.continued_injective
#print HeunSpectralTrees.Selection.continued_injective
#print axioms HeunSpectralTrees.Selection.continued_injective

#check HeunSpectralTrees.Selection.continued_embedded
#print HeunSpectralTrees.Selection.continued_embedded
#print axioms HeunSpectralTrees.Selection.continued_embedded

#check HeunSpectralTrees.Finite.Low.Five.interior
#print HeunSpectralTrees.Finite.Low.Five.interior
#print axioms HeunSpectralTrees.Finite.Low.Five.interior

#check HeunSpectralTrees.Finite.Cycle.low_physical
#print HeunSpectralTrees.Finite.Cycle.low_physical
#print axioms HeunSpectralTrees.Finite.Cycle.low_physical

#check HeunSpectralTrees.Finite.low_orientation
#print HeunSpectralTrees.Finite.low_orientation
#print axioms HeunSpectralTrees.Finite.low_orientation

#check HeunSpectralTrees.Finite.fourth_orientation
#print HeunSpectralTrees.Finite.fourth_orientation
#print axioms HeunSpectralTrees.Finite.fourth_orientation

#check HeunSpectralTrees.LowRadial.simplex_axes
#print HeunSpectralTrees.LowRadial.simplex_axes
#print axioms HeunSpectralTrees.LowRadial.simplex_axes

#check HeunSpectralTrees.Geometry.TipTrace.hit
#print HeunSpectralTrees.Geometry.TipTrace.hit
#print axioms HeunSpectralTrees.Geometry.TipTrace.hit

#check HeunSpectralTrees.Geometry.TipTrace.cover
#print HeunSpectralTrees.Geometry.TipTrace.cover
#print axioms HeunSpectralTrees.Geometry.TipTrace.cover

#check HeunSpectralTrees.Geometry.TipTrace.direction
#print HeunSpectralTrees.Geometry.TipTrace.direction
#print axioms HeunSpectralTrees.Geometry.TipTrace.direction

#check HeunSpectralTrees.Geometry.TipTrace.continuous
#print HeunSpectralTrees.Geometry.TipTrace.continuous
#print axioms HeunSpectralTrees.Geometry.TipTrace.continuous

#check HeunSpectralTrees.Geometry.TipTrace.injective
#print HeunSpectralTrees.Geometry.TipTrace.injective
#print axioms HeunSpectralTrees.Geometry.TipTrace.injective

#check HeunSpectralTrees.Planar.Chart.tends
#print HeunSpectralTrees.Planar.Chart.tends
#print axioms HeunSpectralTrees.Planar.Chart.tends

#check HeunSpectralTrees.Planar.Subdivision.meets
#print HeunSpectralTrees.Planar.Subdivision.meets
#print axioms HeunSpectralTrees.Planar.Subdivision.meets

#check HeunSpectralTrees.Planar.Subdivision.surjective
#print HeunSpectralTrees.Planar.Subdivision.surjective
#print axioms HeunSpectralTrees.Planar.Subdivision.surjective

#check HeunSpectralTrees.Planar.track
#print HeunSpectralTrees.Planar.track
#print axioms HeunSpectralTrees.Planar.track

#check HeunSpectralTrees.Planar.tracks
#print HeunSpectralTrees.Planar.tracks
#print axioms HeunSpectralTrees.Planar.tracks

#check HeunSpectralTrees.Planar.Subdivision.order
#print HeunSpectralTrees.Planar.Subdivision.order
#print axioms HeunSpectralTrees.Planar.Subdivision.order

#check HeunSpectralTrees.Planar.Subdivision.finite_edges
#print HeunSpectralTrees.Planar.Subdivision.finite_edges
#print axioms HeunSpectralTrees.Planar.Subdivision.finite_edges

#check HeunSpectralTrees.Selection.MotionEnd.base
#print HeunSpectralTrees.Selection.MotionEnd.base
#print axioms HeunSpectralTrees.Selection.MotionEnd.base

#check HeunSpectralTrees.Selection.motionConstant_cont
#print HeunSpectralTrees.Selection.motionConstant_cont
#print axioms HeunSpectralTrees.Selection.motionConstant_cont

#check HeunSpectralTrees.Selection.extendMotion
#print HeunSpectralTrees.Selection.extendMotion
#print axioms HeunSpectralTrees.Selection.extendMotion

#check HeunSpectralTrees.Selection.MotionEnd.complete
#print HeunSpectralTrees.Selection.MotionEnd.complete
#print axioms HeunSpectralTrees.Selection.MotionEnd.complete

#check HeunSpectralTrees.Finite.full_orientation
#print HeunSpectralTrees.Finite.full_orientation
#print axioms HeunSpectralTrees.Finite.full_orientation

#check HeunSpectralTrees.Geometry.lift_limit
#print HeunSpectralTrees.Geometry.lift_limit
#print axioms HeunSpectralTrees.Geometry.lift_limit

#check HeunSpectralTrees.Geometry.TipPair.phase_limit
#print HeunSpectralTrees.Geometry.TipPair.phase_limit
#print axioms HeunSpectralTrees.Geometry.TipPair.phase_limit

#check HeunSpectralTrees.Planar.Chart.cumulative_pos
#print HeunSpectralTrees.Planar.Chart.cumulative_pos
#print axioms HeunSpectralTrees.Planar.Chart.cumulative_pos

#check HeunSpectralTrees.Planar.Flag.weight_pos
#print HeunSpectralTrees.Planar.Flag.weight_pos
#print axioms HeunSpectralTrees.Planar.Flag.weight_pos

#check HeunSpectralTrees.Planar.Tracks.weight
#print HeunSpectralTrees.Planar.Tracks.weight
#print axioms HeunSpectralTrees.Planar.Tracks.weight

#check HeunSpectralTrees.Selection.ContinuedRay
#print HeunSpectralTrees.Selection.ContinuedRay
#print axioms HeunSpectralTrees.Selection.ContinuedRay

#check HeunSpectralTrees.Selection.MovingPair
#print HeunSpectralTrees.Selection.MovingPair
#print axioms HeunSpectralTrees.Selection.MovingPair

#check HeunSpectralTrees.Selection.continue_in_chart
#print HeunSpectralTrees.Selection.continue_in_chart
#print axioms HeunSpectralTrees.Selection.continue_in_chart

#check HeunSpectralTrees.Selection.moving_pair
#print HeunSpectralTrees.Selection.moving_pair
#print axioms HeunSpectralTrees.Selection.moving_pair

#check HeunSpectralTrees.Finite.Surface
#print HeunSpectralTrees.Finite.Surface
#print axioms HeunSpectralTrees.Finite.Surface

#check HeunSpectralTrees.Finite.surface_exists
#print HeunSpectralTrees.Finite.surface_exists
#print axioms HeunSpectralTrees.Finite.surface_exists

#check HeunSpectralTrees.Finite.Surface.axis
#print HeunSpectralTrees.Finite.Surface.axis
#print axioms HeunSpectralTrees.Finite.Surface.axis

#check HeunSpectralTrees.Finite.Surface.seam
#print HeunSpectralTrees.Finite.Surface.seam
#print axioms HeunSpectralTrees.Finite.Surface.seam

#check HeunSpectralTrees.Finite.Surface.axisValue
#print HeunSpectralTrees.Finite.Surface.axisValue
#print axioms HeunSpectralTrees.Finite.Surface.axisValue

#check HeunSpectralTrees.Finite.Surface.seamValue
#print HeunSpectralTrees.Finite.Surface.seamValue
#print axioms HeunSpectralTrees.Finite.Surface.seamValue

#check HeunSpectralTrees.Finite.Surface.common
#print HeunSpectralTrees.Finite.Surface.common
#print axioms HeunSpectralTrees.Finite.Surface.common

#check HeunSpectralTrees.Finite.Surface.common_ne
#print HeunSpectralTrees.Finite.Surface.common_ne
#print axioms HeunSpectralTrees.Finite.Surface.common_ne

#check HeunSpectralTrees.Finite.Surface.positive
#print HeunSpectralTrees.Finite.Surface.positive
#print axioms HeunSpectralTrees.Finite.Surface.positive

#check HeunSpectralTrees.Finite.Surface.axis_eq
#print HeunSpectralTrees.Finite.Surface.axis_eq
#print axioms HeunSpectralTrees.Finite.Surface.axis_eq

#check HeunSpectralTrees.Finite.Surface.seam_eq
#print HeunSpectralTrees.Finite.Surface.seam_eq
#print axioms HeunSpectralTrees.Finite.Surface.seam_eq

#check HeunSpectralTrees.Geometry.RootArm
#print HeunSpectralTrees.Geometry.RootArm
#print axioms HeunSpectralTrees.Geometry.RootArm

#check HeunSpectralTrees.Geometry.RootInput.arm
#print HeunSpectralTrees.Geometry.RootInput.arm
#print axioms HeunSpectralTrees.Geometry.RootInput.arm

#check HeunSpectralTrees.Planar.embeddedGraph
#print HeunSpectralTrees.Planar.embeddedGraph
#print axioms HeunSpectralTrees.Planar.embeddedGraph

#check HeunSpectralTrees.Planar.SimpleEdges
#print HeunSpectralTrees.Planar.SimpleEdges
#print axioms HeunSpectralTrees.Planar.SimpleEdges

#check HeunSpectralTrees.Planar.Subdivision.graph
#print HeunSpectralTrees.Planar.Subdivision.graph
#print axioms HeunSpectralTrees.Planar.Subdivision.graph

#check HeunSpectralTrees.Planar.Subdivision.complement
#print HeunSpectralTrees.Planar.Subdivision.complement
#print axioms HeunSpectralTrees.Planar.Subdivision.complement

#check HeunSpectralTrees.Selection.moving_stieltjes_counts
#print HeunSpectralTrees.Selection.moving_stieltjes_counts
#print axioms HeunSpectralTrees.Selection.moving_stieltjes_counts

#check HeunSpectralTrees.Finite.Surface.seams
#print HeunSpectralTrees.Finite.Surface.seams
#print axioms HeunSpectralTrees.Finite.Surface.seams

#check HeunSpectralTrees.Finite.Surface.clockwise
#print HeunSpectralTrees.Finite.Surface.clockwise
#print axioms HeunSpectralTrees.Finite.Surface.clockwise

#check HeunSpectralTrees.Finite.Surface.turn_eq
#print HeunSpectralTrees.Finite.Surface.turn_eq
#print axioms HeunSpectralTrees.Finite.Surface.turn_eq

#check HeunSpectralTrees.Finite.Surface.polygon
#print HeunSpectralTrees.Finite.Surface.polygon
#print axioms HeunSpectralTrees.Finite.Surface.polygon

#check HeunSpectralTrees.Finite.Surface.low
#print HeunSpectralTrees.Finite.Surface.low
#print axioms HeunSpectralTrees.Finite.Surface.low

#check HeunSpectralTrees.Finite.Surface.high
#print HeunSpectralTrees.Finite.Surface.high
#print axioms HeunSpectralTrees.Finite.Surface.high

#check HeunSpectralTrees.Geometry.root_radius
#print HeunSpectralTrees.Geometry.root_radius
#print axioms HeunSpectralTrees.Geometry.root_radius

#check HeunSpectralTrees.Geometry.RootInput.cover
#print HeunSpectralTrees.Geometry.RootInput.cover
#print axioms HeunSpectralTrees.Geometry.RootInput.cover

#check HeunSpectralTrees.Planar.Flag.endpoints
#print HeunSpectralTrees.Planar.Flag.endpoints
#print axioms HeunSpectralTrees.Planar.Flag.endpoints

#check HeunSpectralTrees.Planar.Flag.adj
#print HeunSpectralTrees.Planar.Flag.adj
#print axioms HeunSpectralTrees.Planar.Flag.adj

#check HeunSpectralTrees.Planar.Flag.eq_of_target
#print HeunSpectralTrees.Planar.Flag.eq_of_target
#print axioms HeunSpectralTrees.Planar.Flag.eq_of_target

#check HeunSpectralTrees.Planar.flag_of_adj
#print HeunSpectralTrees.Planar.flag_of_adj
#print axioms HeunSpectralTrees.Planar.flag_of_adj

#check HeunSpectralTrees.Planar.Subdivision.degree
#print HeunSpectralTrees.Planar.Subdivision.degree
#print axioms HeunSpectralTrees.Planar.Subdivision.degree

#check HeunSpectralTrees.Geometry.RootInput.chart
#print HeunSpectralTrees.Geometry.RootInput.chart
#print axioms HeunSpectralTrees.Geometry.RootInput.chart

#check HeunSpectralTrees.Geometry.root_chart
#print HeunSpectralTrees.Geometry.root_chart
#print axioms HeunSpectralTrees.Geometry.root_chart

#check HeunSpectralTrees.Planar.OrientedPair.card
#print HeunSpectralTrees.Planar.OrientedPair.card
#print axioms HeunSpectralTrees.Planar.OrientedPair.card

#check HeunSpectralTrees.Planar.Piece.ordinary
#print HeunSpectralTrees.Planar.Piece.ordinary
#print axioms HeunSpectralTrees.Planar.Piece.ordinary

#check HeunSpectralTrees.Planar.Piece.regular
#print HeunSpectralTrees.Planar.Piece.regular
#print axioms HeunSpectralTrees.Planar.Piece.regular

#check HeunSpectralTrees.Planar.Subdivision.roots
#print HeunSpectralTrees.Planar.Subdivision.roots
#print axioms HeunSpectralTrees.Planar.Subdivision.roots

#check HeunSpectralTrees.Planar.one_ray_root
#print HeunSpectralTrees.Planar.one_ray_root
#print axioms HeunSpectralTrees.Planar.one_ray_root

#check HeunSpectralTrees.Geometry.permittedLifts
#print HeunSpectralTrees.Geometry.permittedLifts
#print axioms HeunSpectralTrees.Geometry.permittedLifts

#check HeunSpectralTrees.Geometry.TipLabel
#print HeunSpectralTrees.Geometry.TipLabel
#print axioms HeunSpectralTrees.Geometry.TipLabel

#check HeunSpectralTrees.Geometry.RootInput.finite_lifts
#print HeunSpectralTrees.Geometry.RootInput.finite_lifts
#print axioms HeunSpectralTrees.Geometry.RootInput.finite_lifts

#check HeunSpectralTrees.Geometry.RootInput.toward_winner
#print HeunSpectralTrees.Geometry.RootInput.toward_winner
#print axioms HeunSpectralTrees.Geometry.RootInput.toward_winner

#check HeunSpectralTrees.Planar.EmbeddedTree
#print HeunSpectralTrees.Planar.EmbeddedTree
#print axioms HeunSpectralTrees.Planar.EmbeddedTree

#check HeunSpectralTrees.Planar.tree_of_charts
#print HeunSpectralTrees.Planar.tree_of_charts
#print axioms HeunSpectralTrees.Planar.tree_of_charts

#check HeunSpectralTrees.Geometry.LiftList
#print HeunSpectralTrees.Geometry.LiftList
#print axioms HeunSpectralTrees.Geometry.LiftList

#check HeunSpectralTrees.Geometry.label_argument
#print HeunSpectralTrees.Geometry.label_argument
#print axioms HeunSpectralTrees.Geometry.label_argument

#check HeunSpectralTrees.Geometry.RootInput.lift_list
#print HeunSpectralTrees.Geometry.RootInput.lift_list
#print axioms HeunSpectralTrees.Geometry.RootInput.lift_list

#check HeunSpectralTrees.Planar.cycleSpace
#print HeunSpectralTrees.Planar.cycleSpace
#print axioms HeunSpectralTrees.Planar.cycleSpace

#check HeunSpectralTrees.Planar.cycleSpace_zero
#print HeunSpectralTrees.Planar.cycleSpace_zero
#print axioms HeunSpectralTrees.Planar.cycleSpace_zero

#check HeunSpectralTrees.Planar.EmbeddedTree.count
#print HeunSpectralTrees.Planar.EmbeddedTree.count
#print axioms HeunSpectralTrees.Planar.EmbeddedTree.count

#check HeunSpectralTrees.Planar.Piece.ordinary_point
#print HeunSpectralTrees.Planar.Piece.ordinary_point
#print axioms HeunSpectralTrees.Planar.Piece.ordinary_point

#check HeunSpectralTrees.selection_with_tree
#print HeunSpectralTrees.selection_with_tree
#print axioms HeunSpectralTrees.selection_with_tree

#check HeunSpectralTrees.Planar.leaf_ray_count
#print HeunSpectralTrees.Planar.leaf_ray_count
#print axioms HeunSpectralTrees.Planar.leaf_ray_count

#check HeunSpectralTrees.Planar.EmbeddedTree.generic_degree
#print HeunSpectralTrees.Planar.EmbeddedTree.generic_degree
#print axioms HeunSpectralTrees.Planar.EmbeddedTree.generic_degree

#check HeunSpectralTrees.Geometry.towardAngle_eventually
#print HeunSpectralTrees.Geometry.towardAngle_eventually
#print axioms HeunSpectralTrees.Geometry.towardAngle_eventually

#check HeunSpectralTrees.Geometry.RootInput.actual_jump
#print HeunSpectralTrees.Geometry.RootInput.actual_jump
#print axioms HeunSpectralTrees.Geometry.RootInput.actual_jump

#check HeunSpectralTrees.Geometry.RootExpansion.antipodal_jump
#print HeunSpectralTrees.Geometry.RootExpansion.antipodal_jump
#print axioms HeunSpectralTrees.Geometry.RootExpansion.antipodal_jump

#check HeunSpectralTrees.tree_periods
#print HeunSpectralTrees.tree_periods
#print axioms HeunSpectralTrees.tree_periods

#check HeunSpectralTrees.Geometry.RootInput.simple_density
#print HeunSpectralTrees.Geometry.RootInput.simple_density
#print axioms HeunSpectralTrees.Geometry.RootInput.simple_density

#check HeunSpectralTrees.Geometry.tipRate
#print HeunSpectralTrees.Geometry.tipRate
#print axioms HeunSpectralTrees.Geometry.tipRate

#check HeunSpectralTrees.Geometry.tipRate_pos
#print HeunSpectralTrees.Geometry.tipRate_pos
#print axioms HeunSpectralTrees.Geometry.tipRate_pos

#check HeunSpectralTrees.Geometry.LiftList.all_rates
#print HeunSpectralTrees.Geometry.LiftList.all_rates
#print axioms HeunSpectralTrees.Geometry.LiftList.all_rates

#check HeunSpectralTrees.Geometry.RootInput.sole_germ
#print HeunSpectralTrees.Geometry.RootInput.sole_germ
#print axioms HeunSpectralTrees.Geometry.RootInput.sole_germ

#check HeunSpectralTrees.Geometry.RootInput.directional_rate
#print HeunSpectralTrees.Geometry.RootInput.directional_rate
#print axioms HeunSpectralTrees.Geometry.RootInput.directional_rate

#check HeunSpectralTrees.Geometry.RootInput.angular_rate
#print HeunSpectralTrees.Geometry.RootInput.angular_rate
#print axioms HeunSpectralTrees.Geometry.RootInput.angular_rate

#check HeunSpectralTrees.spectral_tree
#print HeunSpectralTrees.spectral_tree
#print axioms HeunSpectralTrees.spectral_tree

#check HeunSpectralTrees.connected_exterior
#print HeunSpectralTrees.connected_exterior
#print axioms HeunSpectralTrees.connected_exterior

#check HeunSpectralTrees.periods_on_tree
#print HeunSpectralTrees.periods_on_tree
#print axioms HeunSpectralTrees.periods_on_tree

#check HeunSpectralTrees.Geometry.TerminalLift
#print HeunSpectralTrees.Geometry.TerminalLift
#print axioms HeunSpectralTrees.Geometry.TerminalLift

#check HeunSpectralTrees.Geometry.CircleRate
#print HeunSpectralTrees.Geometry.CircleRate
#print axioms HeunSpectralTrees.Geometry.CircleRate

#check HeunSpectralTrees.Geometry.CircleRate.lift
#print HeunSpectralTrees.Geometry.CircleRate.lift
#print axioms HeunSpectralTrees.Geometry.CircleRate.lift

#check HeunSpectralTrees.Geometry.same_phase_derivative
#print HeunSpectralTrees.Geometry.same_phase_derivative
#print axioms HeunSpectralTrees.Geometry.same_phase_derivative

#check HeunSpectralTrees.Geometry.CircleRate.lift_derivative
#print HeunSpectralTrees.Geometry.CircleRate.lift_derivative
#print axioms HeunSpectralTrees.Geometry.CircleRate.lift_derivative

#check HeunSpectralTrees.Planar.EmbeddedTree.enclosed
#print HeunSpectralTrees.Planar.EmbeddedTree.enclosed
#print axioms HeunSpectralTrees.Planar.EmbeddedTree.enclosed

#check HeunSpectralTrees.quartic_characterization
#print HeunSpectralTrees.quartic_characterization
#print axioms HeunSpectralTrees.quartic_characterization

#check HeunSpectralTrees.star_selection
#print HeunSpectralTrees.star_selection
#print axioms HeunSpectralTrees.star_selection

#check HeunSpectralTrees.vertical_jump
#print HeunSpectralTrees.vertical_jump
#print axioms HeunSpectralTrees.vertical_jump

#check HeunSpectralTrees.Geometry.tipAngularBound
#print HeunSpectralTrees.Geometry.tipAngularBound
#print axioms HeunSpectralTrees.Geometry.tipAngularBound

#check HeunSpectralTrees.Geometry.tipVariationScale
#print HeunSpectralTrees.Geometry.tipVariationScale
#print axioms HeunSpectralTrees.Geometry.tipVariationScale

#check HeunSpectralTrees.Geometry.tipVariationScale_zero
#print HeunSpectralTrees.Geometry.tipVariationScale_zero
#print axioms HeunSpectralTrees.Geometry.tipVariationScale_zero

#check HeunSpectralTrees.Geometry.RootInput.circle_rate
#print HeunSpectralTrees.Geometry.RootInput.circle_rate
#print axioms HeunSpectralTrees.Geometry.RootInput.circle_rate

#check HeunSpectralTrees.central_degree
#print HeunSpectralTrees.central_degree
#print axioms HeunSpectralTrees.central_degree

#check HeunSpectralTrees.uniform_all_lower
#print HeunSpectralTrees.uniform_all_lower
#print axioms HeunSpectralTrees.uniform_all_lower

#check HeunSpectralTrees.Geometry.tipVariationSums
#print HeunSpectralTrees.Geometry.tipVariationSums
#print axioms HeunSpectralTrees.Geometry.tipVariationSums

#check HeunSpectralTrees.Geometry.tipVariationEnvelope
#print HeunSpectralTrees.Geometry.tipVariationEnvelope
#print axioms HeunSpectralTrees.Geometry.tipVariationEnvelope

#check HeunSpectralTrees.Geometry.tipVariationSums_zero
#print HeunSpectralTrees.Geometry.tipVariationSums_zero
#print axioms HeunSpectralTrees.Geometry.tipVariationSums_zero

#check HeunSpectralTrees.Geometry.CircleRate.sum_bound
#print HeunSpectralTrees.Geometry.CircleRate.sum_bound
#print axioms HeunSpectralTrees.Geometry.CircleRate.sum_bound

#check HeunSpectralTrees.Geometry.RootInput.total_variation
#print HeunSpectralTrees.Geometry.RootInput.total_variation
#print axioms HeunSpectralTrees.Geometry.RootInput.total_variation
