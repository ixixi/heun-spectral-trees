module

import HeunSpectralTrees
import all HeunSpectralTrees.Finite.Block14
import all HeunSpectralTrees.Finite.Block15
import all HeunSpectralTrees.Finite.Block16
import all HeunSpectralTrees.Finite.Block17
import all HeunSpectralTrees.Finite.HighArea
import all HeunSpectralTrees.Finite.HighBasic
import all HeunSpectralTrees.Finite.HighCoarse
import all HeunSpectralTrees.Finite.HighComparison
import all HeunSpectralTrees.Finite.HighConclusion
import all HeunSpectralTrees.Finite.HighConvolution
import all HeunSpectralTrees.Finite.HighEntropy
import all HeunSpectralTrees.Finite.HighFinal
import all HeunSpectralTrees.Finite.HighFlow
import all HeunSpectralTrees.Finite.HighFromLevels
import all HeunSpectralTrees.Finite.HighGap
import all HeunSpectralTrees.Finite.HighGapTail
import all HeunSpectralTrees.Finite.HighInverse
import all HeunSpectralTrees.Finite.HighLength
import all HeunSpectralTrees.Finite.HighLengths
import all HeunSpectralTrees.Finite.HighLevels
import all HeunSpectralTrees.Finite.HighMass
import all HeunSpectralTrees.Finite.HighMeasurable
import all HeunSpectralTrees.Finite.HighMixture
import all HeunSpectralTrees.Finite.HighModes
import all HeunSpectralTrees.Finite.HighOrigin
import all HeunSpectralTrees.Finite.HighPairing
import all HeunSpectralTrees.Finite.HighPhaseBounds
import all HeunSpectralTrees.Finite.HighScale
import all HeunSpectralTrees.Finite.HighSchwarz
import all HeunSpectralTrees.Finite.HighSchwarzAngle
import all HeunSpectralTrees.Finite.HighSchwarzBound
import all HeunSpectralTrees.Finite.HighSector
import all HeunSpectralTrees.Finite.HighSectorEnds
import all HeunSpectralTrees.Finite.HighSingleIntegrals
import all HeunSpectralTrees.Finite.HighSpeed
import all HeunSpectralTrees.Finite.HighTail
import all HeunSpectralTrees.Finite.HighVirial
import all HeunSpectralTrees.Finite.HighVirialBound
import all HeunSpectralTrees.Finite.HighWeights
import all HeunSpectralTrees.Finite.LowConclusion
import all HeunSpectralTrees.Finite.LowFinite
import all HeunSpectralTrees.Finite.LowFour
import all HeunSpectralTrees.Finite.Row0
import all HeunSpectralTrees.Finite.Row1
import all HeunSpectralTrees.Finite.Row3
import all HeunSpectralTrees.Finite.Row4
import all HeunSpectralTrees.Geometry.Anchor
import all HeunSpectralTrees.Geometry.Branch
import all HeunSpectralTrees.Geometry.Coarse
import all HeunSpectralTrees.Geometry.CollisionCollar
import all HeunSpectralTrees.Geometry.ConeChart
import all HeunSpectralTrees.Geometry.ConeModel
import all HeunSpectralTrees.Geometry.ConePath
import all HeunSpectralTrees.Geometry.ConePower
import all HeunSpectralTrees.Geometry.Contract
import all HeunSpectralTrees.Geometry.DepartureSlope
import all HeunSpectralTrees.Geometry.HeightContinuity
import all HeunSpectralTrees.Geometry.InitialScale
import all HeunSpectralTrees.Geometry.InnerChart
import all HeunSpectralTrees.Geometry.InnerCompare
import all HeunSpectralTrees.Geometry.InnerLimit
import all HeunSpectralTrees.Geometry.InnerReflection
import all HeunSpectralTrees.Geometry.Inverse
import all HeunSpectralTrees.Geometry.JointCone
import all HeunSpectralTrees.Geometry.JointSlope
import all HeunSpectralTrees.Geometry.Limit
import all HeunSpectralTrees.Geometry.MeanChart
import all HeunSpectralTrees.Geometry.Meeting
import all HeunSpectralTrees.Geometry.Moving
import all HeunSpectralTrees.Geometry.MovingCompact
import all HeunSpectralTrees.Geometry.MovingEval
import all HeunSpectralTrees.Geometry.MovingHeight
import all HeunSpectralTrees.Geometry.MovingLimit
import all HeunSpectralTrees.Geometry.PlaneMeeting
import all HeunSpectralTrees.Geometry.PlaneRatio
import all HeunSpectralTrees.Geometry.PlaneSegment
import all HeunSpectralTrees.Geometry.PlaneStraight
import all HeunSpectralTrees.Geometry.PlaneVelocity
import all HeunSpectralTrees.Geometry.Ratio
import all HeunSpectralTrees.Geometry.RayCompact
import all HeunSpectralTrees.Geometry.SampleHistory
import all HeunSpectralTrees.Geometry.Scaled
import all HeunSpectralTrees.Geometry.SegmentImage
import all HeunSpectralTrees.Geometry.SegmentLine
import all HeunSpectralTrees.Geometry.SegmentMeeting
import all HeunSpectralTrees.Geometry.SimpleDensity
import all HeunSpectralTrees.Geometry.SimpleIntegral
import all HeunSpectralTrees.Geometry.Straight
import all HeunSpectralTrees.Geometry.Transport
import all HeunSpectralTrees.Geometry.TrialDensity
import all HeunSpectralTrees.Geometry.TrialRay
import all HeunSpectralTrees.Geometry.TrialSegment
import all HeunSpectralTrees.Geometry.UniformPower
import all HeunSpectralTrees.LowContact.ArmLift
import all HeunSpectralTrees.LowContact.AtZero
import all HeunSpectralTrees.LowContact.AxisSubstitution
import all HeunSpectralTrees.LowContact.BendArc
import all HeunSpectralTrees.LowContact.BentFollows
import all HeunSpectralTrees.LowContact.BoundaryFlux
import all HeunSpectralTrees.LowContact.BranchLog
import all HeunSpectralTrees.LowContact.ChordPeriod
import all HeunSpectralTrees.LowContact.Collinear
import all HeunSpectralTrees.LowContact.Concurrence
import all HeunSpectralTrees.LowContact.Cone
import all HeunSpectralTrees.LowContact.Contact
import all HeunSpectralTrees.LowContact.ContourEnd
import all HeunSpectralTrees.LowContact.CutContour
import all HeunSpectralTrees.LowContact.Disks
import all HeunSpectralTrees.LowContact.Edge
import all HeunSpectralTrees.LowContact.EdgeBound
import all HeunSpectralTrees.LowContact.EndFrames
import all HeunSpectralTrees.LowContact.Entry
import all HeunSpectralTrees.LowContact.Flux
import all HeunSpectralTrees.LowContact.Forced
import all HeunSpectralTrees.LowContact.Frames
import all HeunSpectralTrees.LowContact.HalfResidue
import all HeunSpectralTrees.LowContact.Homotopy
import all HeunSpectralTrees.LowContact.LowerLip
import all HeunSpectralTrees.LowContact.MarkedArc
import all HeunSpectralTrees.LowContact.MarkedBend
import all HeunSpectralTrees.LowContact.MarkedJoin
import all HeunSpectralTrees.LowContact.NearbyArcs
import all HeunSpectralTrees.LowContact.OpenSides
import all HeunSpectralTrees.LowContact.PoleEdge
import all HeunSpectralTrees.LowContact.PoleRim
import all HeunSpectralTrees.LowContact.Ramify
import all HeunSpectralTrees.LowContact.Relations
import all HeunSpectralTrees.LowContact.Return
import all HeunSpectralTrees.LowContact.Rim
import all HeunSpectralTrees.LowContact.ScaleEdge
import all HeunSpectralTrees.LowContact.Second
import all HeunSpectralTrees.LowContact.SlitEdge
import all HeunSpectralTrees.LowContact.SmallEdge
import all HeunSpectralTrees.LowContact.Transport
import all HeunSpectralTrees.LowContact.Triangle
import all HeunSpectralTrees.LowContact.Unequal
import all HeunSpectralTrees.LowContact.VariableTips
import all HeunSpectralTrees.LowContact.WedgeRim
import all HeunSpectralTrees.LowRadial.LiftedContacts
import all HeunSpectralTrees.Main.BallPrimitive
import all HeunSpectralTrees.Main.Collinear
import all HeunSpectralTrees.Main.CornerGerm
import all HeunSpectralTrees.Main.CornerSide
import all HeunSpectralTrees.Main.CornerSign
import all HeunSpectralTrees.Main.Exclusion
import all HeunSpectralTrees.Main.FirstOrder
import all HeunSpectralTrees.Main.FluxPush
import all HeunSpectralTrees.Main.FrozenContinuity
import all HeunSpectralTrees.Main.FrozenKernel
import all HeunSpectralTrees.Main.Hull
import all HeunSpectralTrees.Main.Joint
import all HeunSpectralTrees.Main.NoTurn
import all HeunSpectralTrees.Main.Normalize
import all HeunSpectralTrees.Main.RadialHeight
import all HeunSpectralTrees.Main.RayBanks
import all HeunSpectralTrees.Main.RayDifferential
import all HeunSpectralTrees.Main.RayFrame
import all HeunSpectralTrees.Main.Shell
import all HeunSpectralTrees.Main.ShellCircle
import all HeunSpectralTrees.Main.Turning
import all HeunSpectralTrees.Main.UniformBranch
import all HeunSpectralTrees.Main.UniformRadius
import all HeunSpectralTrees.Main.UniformRatio
import all HeunSpectralTrees.Main.UniformSegment
import all HeunSpectralTrees.Periods.Action
import all HeunSpectralTrees.Periods.Arm
import all HeunSpectralTrees.Periods.CompactPF
import all HeunSpectralTrees.Periods.DetourIntegral
import all HeunSpectralTrees.Periods.Dirichlet
import all HeunSpectralTrees.Periods.EndArc
import all HeunSpectralTrees.Periods.EndIntegral
import all HeunSpectralTrees.Periods.EndLimit
import all HeunSpectralTrees.Periods.EndRegular
import all HeunSpectralTrees.Periods.ExteriorPF
import all HeunSpectralTrees.Periods.JumpMeasure
import all HeunSpectralTrees.Periods.LineBranches
import all HeunSpectralTrees.Periods.LineJump
import all HeunSpectralTrees.Periods.LineNull
import all HeunSpectralTrees.Periods.MoveIntegral
import all HeunSpectralTrees.Periods.MoveTip
import all HeunSpectralTrees.Periods.NormalCoordinate
import all HeunSpectralTrees.Periods.PFExtension
import all HeunSpectralTrees.Periods.PFOff
import all HeunSpectralTrees.Periods.PiecePF
import all HeunSpectralTrees.Periods.Plane
import all HeunSpectralTrees.Periods.Primitive
import all HeunSpectralTrees.Periods.ProblemThree
import all HeunSpectralTrees.Periods.RayDecay
import all HeunSpectralTrees.Periods.RotatePeriod
import all HeunSpectralTrees.Periods.RotateRay
import all HeunSpectralTrees.Periods.SlitBoundary
import all HeunSpectralTrees.Periods.SlitChart
import all HeunSpectralTrees.Periods.SlitGerm
import all HeunSpectralTrees.Periods.SlitLift
import all HeunSpectralTrees.Periods.SlitPeriod
import all HeunSpectralTrees.Periods.SlitRegular
import all HeunSpectralTrees.Periods.SlitSide
import all HeunSpectralTrees.Periods.StarLaw
import all HeunSpectralTrees.Periods.StarMoment
import all HeunSpectralTrees.Periods.Tip
import all HeunSpectralTrees.Periods.TipAction
import all HeunSpectralTrees.Periods.TipCharts
import all HeunSpectralTrees.Periods.Vertical
import all HeunSpectralTrees.Periods.WeightedJump
import all HeunSpectralTrees.Phase.ActualMass
import all HeunSpectralTrees.Phase.Cap
import all HeunSpectralTrees.Phase.Cap16
import all HeunSpectralTrees.Phase.Cap21
import all HeunSpectralTrees.Phase.Cap24
import all HeunSpectralTrees.Phase.Cap28
import all HeunSpectralTrees.Phase.Cap32
import all HeunSpectralTrees.Phase.Cap36
import all HeunSpectralTrees.Phase.Cap40
import all HeunSpectralTrees.Phase.Cap44
import all HeunSpectralTrees.Phase.Cap48
import all HeunSpectralTrees.Phase.CapLimit
import all HeunSpectralTrees.Phase.Cells
import all HeunSpectralTrees.Phase.Horizontal
import all HeunSpectralTrees.Phase.Lines
import all HeunSpectralTrees.Phase.LowChunk0
import all HeunSpectralTrees.Phase.LowChunk5
import all HeunSpectralTrees.Phase.MassCorner
import all HeunSpectralTrees.Phase.Panels
import all HeunSpectralTrees.Phase.Table
import all HeunSpectralTrees.Phase.UpperCap
import all HeunSpectralTrees.Phase.Vertical
import all HeunSpectralTrees.Selection.ChartAE
import all HeunSpectralTrees.Selection.ChartCover
import all HeunSpectralTrees.Selection.ChartDirections
import all HeunSpectralTrees.Selection.ChartEndHeight
import all HeunSpectralTrees.Selection.ChartEndPrimitive
import all HeunSpectralTrees.Selection.ChartExtension
import all HeunSpectralTrees.Selection.ChartGlobal
import all HeunSpectralTrees.Selection.ChartHigh
import all HeunSpectralTrees.Selection.ChartRay
import all HeunSpectralTrees.Selection.ChartRegular
import all HeunSpectralTrees.Selection.ChartRootFactor
import all HeunSpectralTrees.Selection.ChartSheet
import all HeunSpectralTrees.Selection.ChartSheetBound
import all HeunSpectralTrees.Selection.GlueEuler
import all HeunSpectralTrees.Selection.GlueRoot
import all HeunSpectralTrees.Selection.RankComponent
import all HeunSpectralTrees.Selection.RankDirection
import all HeunSpectralTrees.Selection.RankInvariant
import all HeunSpectralTrees.Selection.RankPartial
import all HeunSpectralTrees.Selection.RankPrimitive
import all HeunSpectralTrees.Selection.RankVariation
import all HeunSpectralTrees.Selection.SelectionLimit
import all HeunSpectralTrees.Spatial.AllFinite
import all HeunSpectralTrees.Spatial.AllRows
import all HeunSpectralTrees.Spatial.AngularDetails
import all HeunSpectralTrees.Spatial.Cells
import all HeunSpectralTrees.Spatial.ClosedNorm
import all HeunSpectralTrees.Spatial.CoreBound
import all HeunSpectralTrees.Spatial.Cover
import all HeunSpectralTrees.Spatial.Cross
import all HeunSpectralTrees.Spatial.Cutoffs
import all HeunSpectralTrees.Spatial.Double
import all HeunSpectralTrees.Spatial.Dual
import all HeunSpectralTrees.Spatial.Endpoints
import all HeunSpectralTrees.Spatial.FiniteRows
import all HeunSpectralTrees.Spatial.Initial
import all HeunSpectralTrees.Spatial.MeanBounds
import all HeunSpectralTrees.Spatial.Paired
import all HeunSpectralTrees.Spatial.Primitive
import all HeunSpectralTrees.Spatial.Printed
import all HeunSpectralTrees.Spatial.Probability
import all HeunSpectralTrees.Spatial.ProfileTail
import all HeunSpectralTrees.Spatial.RightTail
import all HeunSpectralTrees.Spatial.Schwarz
import all HeunSpectralTrees.Spatial.Sector
import all HeunSpectralTrees.Spatial.SectorMixture
import all HeunSpectralTrees.Spatial.Sharp
import all HeunSpectralTrees.Spatial.Uniform

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULULL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULULL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLUU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLUU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULLU
#print HeunSpectralTrees.Finite.High.Generated.row0_ULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULLU

#check HeunSpectralTrees.Finite.High.Generated.row0_ULL
#print HeunSpectralTrees.Finite.High.Generated.row0_ULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_ULL

#check HeunSpectralTrees.Finite.High.Generated.row0_UL
#print HeunSpectralTrees.Finite.High.Generated.row0_UL
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_UL

#check HeunSpectralTrees.Finite.High.Generated.row0_U
#print HeunSpectralTrees.Finite.High.Generated.row0_U
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_U

#check HeunSpectralTrees.Finite.High.Generated.row0_root
#print HeunSpectralTrees.Finite.High.Generated.row0_root
#print axioms HeunSpectralTrees.Finite.High.Generated.row0_root

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_UULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_UULL
#print HeunSpectralTrees.Finite.High.Generated.row1_UULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UUL
#print HeunSpectralTrees.Finite.High.Generated.row1_UUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UUL

#check HeunSpectralTrees.Finite.High.Generated.row1_UU
#print HeunSpectralTrees.Finite.High.Generated.row1_UU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLLLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLLLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUULL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row1_ULLUU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULLUU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULLU
#print HeunSpectralTrees.Finite.High.Generated.row1_ULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULLU

#check HeunSpectralTrees.Finite.High.Generated.row1_ULL
#print HeunSpectralTrees.Finite.High.Generated.row1_ULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_ULL

#check HeunSpectralTrees.Finite.High.Generated.row1_UL
#print HeunSpectralTrees.Finite.High.Generated.row1_UL
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_UL

#check HeunSpectralTrees.Finite.High.Generated.row1_U
#print HeunSpectralTrees.Finite.High.Generated.row1_U
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_U

#check HeunSpectralTrees.Finite.High.Generated.row1_root
#print HeunSpectralTrees.Finite.High.Generated.row1_root
#print axioms HeunSpectralTrees.Finite.High.Generated.row1_root

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULLL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULLL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULULLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULULLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLUU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLUU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULLU
#print HeunSpectralTrees.Finite.High.Generated.row3_UULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULLU

#check HeunSpectralTrees.Finite.High.Generated.row3_UULL
#print HeunSpectralTrees.Finite.High.Generated.row3_UULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UULL

#check HeunSpectralTrees.Finite.High.Generated.row3_UUL
#print HeunSpectralTrees.Finite.High.Generated.row3_UUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UUL

#check HeunSpectralTrees.Finite.High.Generated.row3_UU
#print HeunSpectralTrees.Finite.High.Generated.row3_UU
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_UU

#check HeunSpectralTrees.Finite.High.Generated.row3_U
#print HeunSpectralTrees.Finite.High.Generated.row3_U
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_U

#check HeunSpectralTrees.Finite.High.Generated.row3_root
#print HeunSpectralTrees.Finite.High.Generated.row3_root
#print axioms HeunSpectralTrees.Finite.High.Generated.row3_root

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLLULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLLULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLLULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLLULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLLUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLLUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULLL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULLL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULLL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLLL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULLL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULLL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULLL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULULLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULULLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUULUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUULU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUULU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUULU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLUU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLUU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLUU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULLU
#print HeunSpectralTrees.Finite.High.Generated.row4_UULLU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULLU

#check HeunSpectralTrees.Finite.High.Generated.row4_UULL
#print HeunSpectralTrees.Finite.High.Generated.row4_UULL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UULL

#check HeunSpectralTrees.Finite.High.Generated.row4_UUL
#print HeunSpectralTrees.Finite.High.Generated.row4_UUL
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UUL

#check HeunSpectralTrees.Finite.High.Generated.row4_UU
#print HeunSpectralTrees.Finite.High.Generated.row4_UU
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_UU

#check HeunSpectralTrees.Finite.High.Generated.row4_U
#print HeunSpectralTrees.Finite.High.Generated.row4_U
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_U

#check HeunSpectralTrees.Finite.High.Generated.row4_root
#print HeunSpectralTrees.Finite.High.Generated.row4_root
#print axioms HeunSpectralTrees.Finite.High.Generated.row4_root

#check HeunSpectralTrees.Phase.Grid.tail_tab
#print HeunSpectralTrees.Phase.Grid.tail_tab
#print axioms HeunSpectralTrees.Phase.Grid.tail_tab

#check HeunSpectralTrees.Phase.Grid.tab_lower
#print HeunSpectralTrees.Phase.Grid.tab_lower
#print axioms HeunSpectralTrees.Phase.Grid.tab_lower

#check HeunSpectralTrees.Phase.Grid.tab_anti
#print HeunSpectralTrees.Phase.Grid.tab_anti
#print axioms HeunSpectralTrees.Phase.Grid.tab_anti

#check HeunSpectralTrees.Phase.Grid.Panel.bounds
#print HeunSpectralTrees.Phase.Grid.Panel.bounds
#print axioms HeunSpectralTrees.Phase.Grid.Panel.bounds

#check HeunSpectralTrees.Phase.Grid.frac_gap
#print HeunSpectralTrees.Phase.Grid.frac_gap
#print axioms HeunSpectralTrees.Phase.Grid.frac_gap

#check HeunSpectralTrees.Phase.Grid.row_limit
#print HeunSpectralTrees.Phase.Grid.row_limit
#print axioms HeunSpectralTrees.Phase.Grid.row_limit

#check HeunSpectralTrees.Phase.Grid.horizontal_budget
#print HeunSpectralTrees.Phase.Grid.horizontal_budget
#print axioms HeunSpectralTrees.Phase.Grid.horizontal_budget

#check HeunSpectralTrees.Phase.Grid.horizontal
#print HeunSpectralTrees.Phase.Grid.horizontal
#print axioms HeunSpectralTrees.Phase.Grid.horizontal

#check HeunSpectralTrees.Phase.Grid.lowChunk0rest
#print HeunSpectralTrees.Phase.Grid.lowChunk0rest
#print axioms HeunSpectralTrees.Phase.Grid.lowChunk0rest

#check HeunSpectralTrees.Phase.Grid.lowChunk0
#print HeunSpectralTrees.Phase.Grid.lowChunk0
#print axioms HeunSpectralTrees.Phase.Grid.lowChunk0

#check HeunSpectralTrees.Phase.Grid.lowChunk5rest
#print HeunSpectralTrees.Phase.Grid.lowChunk5rest
#print axioms HeunSpectralTrees.Phase.Grid.lowChunk5rest

#check HeunSpectralTrees.Phase.Grid.lowChunk5
#print HeunSpectralTrees.Phase.Grid.lowChunk5
#print axioms HeunSpectralTrees.Phase.Grid.lowChunk5

#check HeunSpectralTrees.Spatial.Parameters.props
#print HeunSpectralTrees.Spatial.Parameters.props
#print axioms HeunSpectralTrees.Spatial.Parameters.props

#check HeunSpectralTrees.Spatial.Parameters.cap
#print HeunSpectralTrees.Spatial.Parameters.cap
#print axioms HeunSpectralTrees.Spatial.Parameters.cap

#check HeunSpectralTrees.Spatial.Parameters.height
#print HeunSpectralTrees.Spatial.Parameters.height
#print axioms HeunSpectralTrees.Spatial.Parameters.height

#check HeunSpectralTrees.Spatial.Piece.value
#print HeunSpectralTrees.Spatial.Piece.value
#print axioms HeunSpectralTrees.Spatial.Piece.value

#check HeunSpectralTrees.Spatial.Piece.slope
#print HeunSpectralTrees.Spatial.Piece.slope
#print axioms HeunSpectralTrees.Spatial.Piece.slope

#check HeunSpectralTrees.Spatial.scale_density
#print HeunSpectralTrees.Spatial.scale_density
#print axioms HeunSpectralTrees.Spatial.scale_density

#check HeunSpectralTrees.Spatial.qStar_scaled
#print HeunSpectralTrees.Spatial.qStar_scaled
#print axioms HeunSpectralTrees.Spatial.qStar_scaled

#check HeunSpectralTrees.Spatial.Piece.sound
#print HeunSpectralTrees.Spatial.Piece.sound
#print axioms HeunSpectralTrees.Spatial.Piece.sound

#check HeunSpectralTrees.Spatial.Piece.cell_bound
#print HeunSpectralTrees.Spatial.Piece.cell_bound
#print axioms HeunSpectralTrees.Spatial.Piece.cell_bound

#check HeunSpectralTrees.Spatial.normalized
#print HeunSpectralTrees.Spatial.normalized
#print axioms HeunSpectralTrees.Spatial.normalized

#check HeunSpectralTrees.Spatial.cutValue
#print HeunSpectralTrees.Spatial.cutValue
#print axioms HeunSpectralTrees.Spatial.cutValue

#check HeunSpectralTrees.Spatial.shift
#print HeunSpectralTrees.Spatial.shift
#print axioms HeunSpectralTrees.Spatial.shift

#check HeunSpectralTrees.Spatial.angularUpper
#print HeunSpectralTrees.Spatial.angularUpper
#print axioms HeunSpectralTrees.Spatial.angularUpper

#check HeunSpectralTrees.Spatial.CutBound
#print HeunSpectralTrees.Spatial.CutBound
#print axioms HeunSpectralTrees.Spatial.CutBound

#check HeunSpectralTrees.Spatial.normalized_nonneg
#print HeunSpectralTrees.Spatial.normalized_nonneg
#print axioms HeunSpectralTrees.Spatial.normalized_nonneg

#check HeunSpectralTrees.Spatial.cutValue_mono
#print HeunSpectralTrees.Spatial.cutValue_mono
#print axioms HeunSpectralTrees.Spatial.cutValue_mono

#check HeunSpectralTrees.Spatial.CutBound.mono
#print HeunSpectralTrees.Spatial.CutBound.mono
#print axioms HeunSpectralTrees.Spatial.CutBound.mono

#check HeunSpectralTrees.Spatial.of_envelope
#print HeunSpectralTrees.Spatial.of_envelope
#print axioms HeunSpectralTrees.Spatial.of_envelope

#check HeunSpectralTrees.Spatial.tent_unit
#print HeunSpectralTrees.Spatial.tent_unit
#print axioms HeunSpectralTrees.Spatial.tent_unit

#check HeunSpectralTrees.Spatial.innerMajor
#print HeunSpectralTrees.Spatial.innerMajor
#print axioms HeunSpectralTrees.Spatial.innerMajor

#check HeunSpectralTrees.Spatial.innerPrim
#print HeunSpectralTrees.Spatial.innerPrim
#print axioms HeunSpectralTrees.Spatial.innerPrim

#check HeunSpectralTrees.Spatial.outerMajor
#print HeunSpectralTrees.Spatial.outerMajor
#print axioms HeunSpectralTrees.Spatial.outerMajor

#check HeunSpectralTrees.Spatial.outerPrim
#print HeunSpectralTrees.Spatial.outerPrim
#print axioms HeunSpectralTrees.Spatial.outerPrim

#check HeunSpectralTrees.Spatial.innerMajor_bound
#print HeunSpectralTrees.Spatial.innerMajor_bound
#print axioms HeunSpectralTrees.Spatial.innerMajor_bound

#check HeunSpectralTrees.Spatial.outerMajor_bound
#print HeunSpectralTrees.Spatial.outerMajor_bound
#print axioms HeunSpectralTrees.Spatial.outerMajor_bound

#check HeunSpectralTrees.Spatial.inner_deriv
#print HeunSpectralTrees.Spatial.inner_deriv
#print axioms HeunSpectralTrees.Spatial.inner_deriv

#check HeunSpectralTrees.Spatial.outer_deriv
#print HeunSpectralTrees.Spatial.outer_deriv
#print axioms HeunSpectralTrees.Spatial.outer_deriv

#check HeunSpectralTrees.Spatial.outer_at_one
#print HeunSpectralTrees.Spatial.outer_at_one
#print axioms HeunSpectralTrees.Spatial.outer_at_one

#check HeunSpectralTrees.Spatial.total_tail
#print HeunSpectralTrees.Spatial.total_tail
#print axioms HeunSpectralTrees.Spatial.total_tail

#check HeunSpectralTrees.LowContact.Sector.periodD
#print HeunSpectralTrees.LowContact.Sector.periodD
#print axioms HeunSpectralTrees.LowContact.Sector.periodD

#check HeunSpectralTrees.LowContact.Sector.chord_integrable
#print HeunSpectralTrees.LowContact.Sector.chord_integrable
#print axioms HeunSpectralTrees.LowContact.Sector.chord_integrable

#check HeunSpectralTrees.LowContact.Sector.periodD_mean
#print HeunSpectralTrees.LowContact.Sector.periodD_mean
#print axioms HeunSpectralTrees.LowContact.Sector.periodD_mean

#check HeunSpectralTrees.LowContact.prescribed_ratio
#print HeunSpectralTrees.LowContact.prescribed_ratio
#print axioms HeunSpectralTrees.LowContact.prescribed_ratio

#check HeunSpectralTrees.LowContact.no_order_three_entry
#print HeunSpectralTrees.LowContact.no_order_three_entry
#print axioms HeunSpectralTrees.LowContact.no_order_three_entry

#check HeunSpectralTrees.LowContact.order_four_entry
#print HeunSpectralTrees.LowContact.order_four_entry
#print axioms HeunSpectralTrees.LowContact.order_four_entry

#check HeunSpectralTrees.LowContact.new_period
#print HeunSpectralTrees.LowContact.new_period
#print axioms HeunSpectralTrees.LowContact.new_period

#check HeunSpectralTrees.LowContact.ThreeArms
#print HeunSpectralTrees.LowContact.ThreeArms
#print axioms HeunSpectralTrees.LowContact.ThreeArms

#check HeunSpectralTrees.LowContact.arms_projection
#print HeunSpectralTrees.LowContact.arms_projection
#print axioms HeunSpectralTrees.LowContact.arms_projection

#check HeunSpectralTrees.LowContact.triple_before
#print HeunSpectralTrees.LowContact.triple_before
#print axioms HeunSpectralTrees.LowContact.triple_before

#check HeunSpectralTrees.LowContact.triple_after
#print HeunSpectralTrees.LowContact.triple_after
#print axioms HeunSpectralTrees.LowContact.triple_after

#check HeunSpectralTrees.LowContact.weight
#print HeunSpectralTrees.LowContact.weight
#print axioms HeunSpectralTrees.LowContact.weight

#check HeunSpectralTrees.LowContact.weight_integrable
#print HeunSpectralTrees.LowContact.weight_integrable
#print axioms HeunSpectralTrees.LowContact.weight_integrable

#check HeunSpectralTrees.LowContact.pos_fourth_power
#print HeunSpectralTrees.LowContact.pos_fourth_power
#print axioms HeunSpectralTrees.LowContact.pos_fourth_power

#check HeunSpectralTrees.LowContact.neg_fourth_power
#print HeunSpectralTrees.LowContact.neg_fourth_power
#print axioms HeunSpectralTrees.LowContact.neg_fourth_power

#check HeunSpectralTrees.LowContact.weight_eq
#print HeunSpectralTrees.LowContact.weight_eq
#print axioms HeunSpectralTrees.LowContact.weight_eq

#check HeunSpectralTrees.LowContact.norm_inside
#print HeunSpectralTrees.LowContact.norm_inside
#print axioms HeunSpectralTrees.LowContact.norm_inside

#check HeunSpectralTrees.LowContact.norm_velocity
#print HeunSpectralTrees.LowContact.norm_velocity
#print axioms HeunSpectralTrees.LowContact.norm_velocity

#check HeunSpectralTrees.LowContact.uniform_edge_bound
#print HeunSpectralTrees.LowContact.uniform_edge_bound
#print axioms HeunSpectralTrees.LowContact.uniform_edge_bound

#check HeunSpectralTrees.LowContact.Motion.LocalCharts
#print HeunSpectralTrees.LowContact.Motion.LocalCharts
#print axioms HeunSpectralTrees.LowContact.Motion.LocalCharts

#check HeunSpectralTrees.LowContact.Motion.RegularInterior
#print HeunSpectralTrees.LowContact.Motion.RegularInterior
#print axioms HeunSpectralTrees.LowContact.Motion.RegularInterior

#check HeunSpectralTrees.LowContact.Motion.matching_at
#print HeunSpectralTrees.LowContact.Motion.matching_at
#print axioms HeunSpectralTrees.LowContact.Motion.matching_at

#check HeunSpectralTrees.LowContact.Motion.nearby
#print HeunSpectralTrees.LowContact.Motion.nearby
#print axioms HeunSpectralTrees.LowContact.Motion.nearby

#check HeunSpectralTrees.Geometry.IsShortestRay.bound_of_compare
#print HeunSpectralTrees.Geometry.IsShortestRay.bound_of_compare
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.bound_of_compare

#check HeunSpectralTrees.Geometry.height_le_of_compare
#print HeunSpectralTrees.Geometry.height_le_of_compare
#print axioms HeunSpectralTrees.Geometry.height_le_of_compare

#check HeunSpectralTrees.Geometry.continuous_metricHeight
#print HeunSpectralTrees.Geometry.continuous_metricHeight
#print axioms HeunSpectralTrees.Geometry.continuous_metricHeight

#check HeunSpectralTrees.Geometry.innerDistance
#print HeunSpectralTrees.Geometry.innerDistance
#print axioms HeunSpectralTrees.Geometry.innerDistance

#check HeunSpectralTrees.Geometry.rescaledDistance
#print HeunSpectralTrees.Geometry.rescaledDistance
#print axioms HeunSpectralTrees.Geometry.rescaledDistance

#check HeunSpectralTrees.Geometry.inner_triangle
#print HeunSpectralTrees.Geometry.inner_triangle
#print axioms HeunSpectralTrees.Geometry.inner_triangle

#check HeunSpectralTrees.Geometry.inner_continuous
#print HeunSpectralTrees.Geometry.inner_continuous
#print axioms HeunSpectralTrees.Geometry.inner_continuous

#check HeunSpectralTrees.Geometry.inner_factor_bound
#print HeunSpectralTrees.Geometry.inner_factor_bound
#print axioms HeunSpectralTrees.Geometry.inner_factor_bound

#check HeunSpectralTrees.Geometry.inner_upper
#print HeunSpectralTrees.Geometry.inner_upper
#print axioms HeunSpectralTrees.Geometry.inner_upper

#check HeunSpectralTrees.Geometry.inverse_collision_density
#print HeunSpectralTrees.Geometry.inverse_collision_density
#print axioms HeunSpectralTrees.Geometry.inverse_collision_density

#check HeunSpectralTrees.Geometry.inner_lower
#print HeunSpectralTrees.Geometry.inner_lower
#print axioms HeunSpectralTrees.Geometry.inner_lower

#check HeunSpectralTrees.Geometry.regular_inverse
#print HeunSpectralTrees.Geometry.regular_inverse
#print axioms HeunSpectralTrees.Geometry.regular_inverse

#check HeunSpectralTrees.Geometry.analytic_root
#print HeunSpectralTrees.Geometry.analytic_root
#print axioms HeunSpectralTrees.Geometry.analytic_root

#check HeunSpectralTrees.Geometry.analytic_at_slice
#print HeunSpectralTrees.Geometry.analytic_at_slice
#print axioms HeunSpectralTrees.Geometry.analytic_at_slice

#check HeunSpectralTrees.Geometry.powerMean_chart
#print HeunSpectralTrees.Geometry.powerMean_chart
#print axioms HeunSpectralTrees.Geometry.powerMean_chart

#check HeunSpectralTrees.Geometry.regular_primitive
#print HeunSpectralTrees.Geometry.regular_primitive
#print axioms HeunSpectralTrees.Geometry.regular_primitive

#check HeunSpectralTrees.Geometry.real_of_two_distances
#print HeunSpectralTrees.Geometry.real_of_two_distances
#print axioms HeunSpectralTrees.Geometry.real_of_two_distances

#check HeunSpectralTrees.Geometry.line_of_local_isometry
#print HeunSpectralTrees.Geometry.line_of_local_isometry
#print axioms HeunSpectralTrees.Geometry.line_of_local_isometry

#check HeunSpectralTrees.Geometry.IsShortestRay.local_line
#print HeunSpectralTrees.Geometry.IsShortestRay.local_line
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.local_line

#check HeunSpectralTrees.Periods.radialStar
#print HeunSpectralTrees.Periods.radialStar
#print axioms HeunSpectralTrees.Periods.radialStar

#check HeunSpectralTrees.Periods.reflect_axis
#print HeunSpectralTrees.Periods.reflect_axis
#print axioms HeunSpectralTrees.Periods.reflect_axis

#check HeunSpectralTrees.Periods.no_fixed_ray
#print HeunSpectralTrees.Periods.no_fixed_ray
#print axioms HeunSpectralTrees.Periods.no_fixed_ray

#check HeunSpectralTrees.Periods.star_subset_tree
#print HeunSpectralTrees.Periods.star_subset_tree
#print axioms HeunSpectralTrees.Periods.star_subset_tree

#check HeunSpectralTrees.Periods.path_interval
#print HeunSpectralTrees.Periods.path_interval
#print axioms HeunSpectralTrees.Periods.path_interval

#check HeunSpectralTrees.Periods.detour_integrable
#print HeunSpectralTrees.Periods.detour_integrable
#print axioms HeunSpectralTrees.Periods.detour_integrable

#check HeunSpectralTrees.Periods.detour_end_primitive
#print HeunSpectralTrees.Periods.detour_end_primitive
#print axioms HeunSpectralTrees.Periods.detour_end_primitive

#check HeunSpectralTrees.Periods.detour_integral
#print HeunSpectralTrees.Periods.detour_integral
#print axioms HeunSpectralTrees.Periods.detour_integral

#check HeunSpectralTrees.Periods.rotation_cover
#print HeunSpectralTrees.Periods.rotation_cover
#print axioms HeunSpectralTrees.Periods.rotation_cover

#check HeunSpectralTrees.Periods.omegaDensity
#print HeunSpectralTrees.Periods.omegaDensity
#print axioms HeunSpectralTrees.Periods.omegaDensity

#check HeunSpectralTrees.Periods.rotation_omega
#print HeunSpectralTrees.Periods.rotation_omega
#print axioms HeunSpectralTrees.Periods.rotation_omega

#check HeunSpectralTrees.Periods.rotation_eta
#print HeunSpectralTrees.Periods.rotation_eta
#print axioms HeunSpectralTrees.Periods.rotation_eta

#check HeunSpectralTrees.Periods.rotation_transport_factor
#print HeunSpectralTrees.Periods.rotation_transport_factor
#print axioms HeunSpectralTrees.Periods.rotation_transport_factor

#check HeunSpectralTrees.Periods.rotation_period
#print HeunSpectralTrees.Periods.rotation_period
#print axioms HeunSpectralTrees.Periods.rotation_period

#check HeunSpectralTrees.Periods.rotation_ray
#print HeunSpectralTrees.Periods.rotation_ray
#print axioms HeunSpectralTrees.Periods.rotation_ray

#check HeunSpectralTrees.Periods.rotation_tree_subset
#print HeunSpectralTrees.Periods.rotation_tree_subset
#print axioms HeunSpectralTrees.Periods.rotation_tree_subset

#check HeunSpectralTrees.Periods.rotation_tree
#print HeunSpectralTrees.Periods.rotation_tree
#print axioms HeunSpectralTrees.Periods.rotation_tree

#check HeunSpectralTrees.Periods.mul_test
#print HeunSpectralTrees.Periods.mul_test
#print axioms HeunSpectralTrees.Periods.mul_test

#check HeunSpectralTrees.Periods.weighted_jump_test
#print HeunSpectralTrees.Periods.weighted_jump_test
#print axioms HeunSpectralTrees.Periods.weighted_jump_test

#check HeunSpectralTrees.Operator.rayIntegral
#print HeunSpectralTrees.Operator.rayIntegral
#print axioms HeunSpectralTrees.Operator.rayIntegral

#check HeunSpectralTrees.Operator.in_unit_segment
#print HeunSpectralTrees.Operator.in_unit_segment
#print axioms HeunSpectralTrees.Operator.in_unit_segment

#check HeunSpectralTrees.Operator.rayIntegral_continuous
#print HeunSpectralTrees.Operator.rayIntegral_continuous
#print axioms HeunSpectralTrees.Operator.rayIntegral_continuous

#check HeunSpectralTrees.Operator.rayIntegral_eq
#print HeunSpectralTrees.Operator.rayIntegral_eq
#print axioms HeunSpectralTrees.Operator.rayIntegral_eq

#check HeunSpectralTrees.Operator.outgoing_slope_continuous_at
#print HeunSpectralTrees.Operator.outgoing_slope_continuous_at
#print axioms HeunSpectralTrees.Operator.outgoing_slope_continuous_at

#check HeunSpectralTrees.Operator.outgoing_slope_continuous
#print HeunSpectralTrees.Operator.outgoing_slope_continuous
#print axioms HeunSpectralTrees.Operator.outgoing_slope_continuous

#check HeunSpectralTrees.finite_collinear_segment
#print HeunSpectralTrees.finite_collinear_segment
#print axioms HeunSpectralTrees.finite_collinear_segment

#check HeunSpectralTrees.Operator.leading_hull_segment
#print HeunSpectralTrees.Operator.leading_hull_segment
#print axioms HeunSpectralTrees.Operator.leading_hull_segment

#check HeunSpectralTrees.Operator.collinear_limit
#print HeunSpectralTrees.Operator.collinear_limit
#print axioms HeunSpectralTrees.Operator.collinear_limit

#check HeunSpectralTrees.Operator.collinear_identification
#print HeunSpectralTrees.Operator.collinear_identification
#print axioms HeunSpectralTrees.Operator.collinear_identification

#check HeunSpectralTrees.Operator.lambda_one
#print HeunSpectralTrees.Operator.lambda_one
#print axioms HeunSpectralTrees.Operator.lambda_one

#check HeunSpectralTrees.Operator.triangular_one
#print HeunSpectralTrees.Operator.triangular_one
#print axioms HeunSpectralTrees.Operator.triangular_one

#check HeunSpectralTrees.Operator.diagonal_one
#print HeunSpectralTrees.Operator.diagonal_one
#print axioms HeunSpectralTrees.Operator.diagonal_one

#check HeunSpectralTrees.Operator.spectralRoots_one_origin
#print HeunSpectralTrees.Operator.spectralRoots_one_origin
#print axioms HeunSpectralTrees.Operator.spectralRoots_one_origin

#check HeunSpectralTrees.Operator.segmentPoint
#print HeunSpectralTrees.Operator.segmentPoint
#print axioms HeunSpectralTrees.Operator.segmentPoint

#check HeunSpectralTrees.Operator.spectralRoots_one
#print HeunSpectralTrees.Operator.spectralRoots_one
#print axioms HeunSpectralTrees.Operator.spectralRoots_one

#check HeunSpectralTrees.Operator.integral_one
#print HeunSpectralTrees.Operator.integral_one
#print axioms HeunSpectralTrees.Operator.integral_one

#check HeunSpectralTrees.Operator.integral_limit_one
#print HeunSpectralTrees.Operator.integral_limit_one
#print axioms HeunSpectralTrees.Operator.integral_limit_one

#check HeunSpectralTrees.Operator.frozen_zeroMeasure
#print HeunSpectralTrees.Operator.frozen_zeroMeasure
#print axioms HeunSpectralTrees.Operator.frozen_zeroMeasure

#check HeunSpectralTrees.Operator.frozen_logKernel
#print HeunSpectralTrees.Operator.frozen_logKernel
#print axioms HeunSpectralTrees.Operator.frozen_logKernel

#check HeunSpectralTrees.Operator.continuous_frozen_charpoly
#print HeunSpectralTrees.Operator.continuous_frozen_charpoly
#print axioms HeunSpectralTrees.Operator.continuous_frozen_charpoly

#check HeunSpectralTrees.Operator.continuous_frozen_measure
#print HeunSpectralTrees.Operator.continuous_frozen_measure
#print axioms HeunSpectralTrees.Operator.continuous_frozen_measure

#check HeunSpectralTrees.Operator.outgoing_norm
#print HeunSpectralTrees.Operator.outgoing_norm
#print axioms HeunSpectralTrees.Operator.outgoing_norm

#check HeunSpectralTrees.Operator.shell_estimate_at
#print HeunSpectralTrees.Operator.shell_estimate_at
#print axioms HeunSpectralTrees.Operator.shell_estimate_at

#check HeunSpectralTrees.Operator.shell_estimate
#print HeunSpectralTrees.Operator.shell_estimate
#print axioms HeunSpectralTrees.Operator.shell_estimate

#check HeunSpectralTrees.Operator.shell_chord
#print HeunSpectralTrees.Operator.shell_chord
#print axioms HeunSpectralTrees.Operator.shell_chord

#check HeunSpectralTrees.Selection.integrable_cauchy_off_support
#print HeunSpectralTrees.Selection.integrable_cauchy_off_support
#print axioms HeunSpectralTrees.Selection.integrable_cauchy_off_support

#check HeunSpectralTrees.Selection.auxiliary_primitive_deriv
#print HeunSpectralTrees.Selection.auxiliary_primitive_deriv
#print axioms HeunSpectralTrees.Selection.auxiliary_primitive_deriv

#check HeunSpectralTrees.Selection.auxiliary_regular
#print HeunSpectralTrees.Selection.auxiliary_regular
#print axioms HeunSpectralTrees.Selection.auxiliary_regular

#check HeunSpectralTrees.Selection.coverOrder
#print HeunSpectralTrees.Selection.coverOrder
#print axioms HeunSpectralTrees.Selection.coverOrder

#check HeunSpectralTrees.Selection.coverOrder_pos
#print HeunSpectralTrees.Selection.coverOrder_pos
#print axioms HeunSpectralTrees.Selection.coverOrder_pos

#check HeunSpectralTrees.Selection.marked_factor
#print HeunSpectralTrees.Selection.marked_factor
#print axioms HeunSpectralTrees.Selection.marked_factor

#check HeunSpectralTrees.Selection.shifted_euler
#print HeunSpectralTrees.Selection.shifted_euler
#print axioms HeunSpectralTrees.Selection.shifted_euler

#check HeunSpectralTrees.Selection.tip_euler
#print HeunSpectralTrees.Selection.tip_euler
#print axioms HeunSpectralTrees.Selection.tip_euler

#check HeunSpectralTrees.Selection.NoHoles.exists_log
#print HeunSpectralTrees.Selection.NoHoles.exists_log
#print axioms HeunSpectralTrees.Selection.NoHoles.exists_log

#check HeunSpectralTrees.Selection.NoHoles.exists_root
#print HeunSpectralTrees.Selection.NoHoles.exists_root
#print axioms HeunSpectralTrees.Selection.NoHoles.exists_root

#check HeunSpectralTrees.Selection.selection_limit
#print HeunSpectralTrees.Selection.selection_limit
#print axioms HeunSpectralTrees.Selection.selection_limit

#check HeunSpectralTrees.Finite.Low.block_14
#print HeunSpectralTrees.Finite.Low.block_14
#print axioms HeunSpectralTrees.Finite.Low.block_14

#check HeunSpectralTrees.Finite.High.integral_compare
#print HeunSpectralTrees.Finite.High.integral_compare
#print axioms HeunSpectralTrees.Finite.High.integral_compare

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_p
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_p
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_p

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_H
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_H
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_H

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_R
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_R
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_R

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_G
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_G
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_G

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_F
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_F
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_F

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_u
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_u
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_u

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_cost
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_cost
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_cost

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_energyCost
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_energyCost
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_energyCost

#check HeunSpectralTrees.Finite.High.energyCost_integrable
#print HeunSpectralTrees.Finite.High.energyCost_integrable
#print axioms HeunSpectralTrees.Finite.High.energyCost_integrable

#check HeunSpectralTrees.Finite.High.Mass
#print HeunSpectralTrees.Finite.High.Mass
#print axioms HeunSpectralTrees.Finite.High.Mass

#check HeunSpectralTrees.Finite.High.Mass.h
#print HeunSpectralTrees.Finite.High.Mass.h
#print axioms HeunSpectralTrees.Finite.High.Mass.h

#check HeunSpectralTrees.Finite.High.Mass.R
#print HeunSpectralTrees.Finite.High.Mass.R
#print axioms HeunSpectralTrees.Finite.High.Mass.R

#check HeunSpectralTrees.Finite.High.Mass.hp
#print HeunSpectralTrees.Finite.High.Mass.hp
#print axioms HeunSpectralTrees.Finite.High.Mass.hp

#check HeunSpectralTrees.Finite.High.Mass.hh
#print HeunSpectralTrees.Finite.High.Mass.hh
#print axioms HeunSpectralTrees.Finite.High.Mass.hh

#check HeunSpectralTrees.Finite.High.Mass.dh
#print HeunSpectralTrees.Finite.High.Mass.dh
#print axioms HeunSpectralTrees.Finite.High.Mass.dh

#check HeunSpectralTrees.Finite.High.Mass.continuous_h
#print HeunSpectralTrees.Finite.High.Mass.continuous_h
#print axioms HeunSpectralTrees.Finite.High.Mass.continuous_h

#check HeunSpectralTrees.Finite.High.Mass.integrable_h
#print HeunSpectralTrees.Finite.High.Mass.integrable_h
#print axioms HeunSpectralTrees.Finite.High.Mass.integrable_h

#check HeunSpectralTrees.Finite.High.Mass.R_top
#print HeunSpectralTrees.Finite.High.Mass.R_top
#print axioms HeunSpectralTrees.Finite.High.Mass.R_top

#check HeunSpectralTrees.Finite.High.Mass.R_bot
#print HeunSpectralTrees.Finite.High.Mass.R_bot
#print axioms HeunSpectralTrees.Finite.High.Mass.R_bot

#check HeunSpectralTrees.Finite.High.Mass.dR
#print HeunSpectralTrees.Finite.High.Mass.dR
#print axioms HeunSpectralTrees.Finite.High.Mass.dR

#check HeunSpectralTrees.Finite.High.Mass.h_top
#print HeunSpectralTrees.Finite.High.Mass.h_top
#print axioms HeunSpectralTrees.Finite.High.Mass.h_top

#check HeunSpectralTrees.Finite.High.Mass.h_le_R
#print HeunSpectralTrees.Finite.High.Mass.h_le_R
#print axioms HeunSpectralTrees.Finite.High.Mass.h_le_R

#check HeunSpectralTrees.Finite.High.Mass.hR
#print HeunSpectralTrees.Finite.High.Mass.hR
#print axioms HeunSpectralTrees.Finite.High.Mass.hR

#check HeunSpectralTrees.Finite.High.Mass.R_compare
#print HeunSpectralTrees.Finite.High.Mass.R_compare
#print axioms HeunSpectralTrees.Finite.High.Mass.R_compare

#check HeunSpectralTrees.Finite.High.Mass.D_le
#print HeunSpectralTrees.Finite.High.Mass.D_le
#print axioms HeunSpectralTrees.Finite.High.Mass.D_le

#check HeunSpectralTrees.Finite.High.Mass.profile
#print HeunSpectralTrees.Finite.High.Mass.profile
#print axioms HeunSpectralTrees.Finite.High.Mass.profile

#check HeunSpectralTrees.Finite.High.Mass.dynamics
#print HeunSpectralTrees.Finite.High.Mass.dynamics
#print axioms HeunSpectralTrees.Finite.High.Mass.dynamics

#check HeunSpectralTrees.Finite.High.Mass.ends
#print HeunSpectralTrees.Finite.High.Mass.ends
#print axioms HeunSpectralTrees.Finite.High.Mass.ends

#check HeunSpectralTrees.Finite.High.Mass.integral_H
#print HeunSpectralTrees.Finite.High.Mass.integral_H
#print axioms HeunSpectralTrees.Finite.High.Mass.integral_H

#check HeunSpectralTrees.Finite.High.Mass.integral_F
#print HeunSpectralTrees.Finite.High.Mass.integral_F
#print axioms HeunSpectralTrees.Finite.High.Mass.integral_F

#check HeunSpectralTrees.Phase.Grid.Panel.L
#print HeunSpectralTrees.Phase.Grid.Panel.L
#print axioms HeunSpectralTrees.Phase.Grid.Panel.L

#check HeunSpectralTrees.Phase.Grid.Panel.U
#print HeunSpectralTrees.Phase.Grid.Panel.U
#print axioms HeunSpectralTrees.Phase.Grid.Panel.U

#check HeunSpectralTrees.Phase.Grid.Panel.atFrac
#print HeunSpectralTrees.Phase.Grid.Panel.atFrac
#print axioms HeunSpectralTrees.Phase.Grid.Panel.atFrac

#check HeunSpectralTrees.Phase.Grid.Panel.edges
#print HeunSpectralTrees.Phase.Grid.Panel.edges
#print axioms HeunSpectralTrees.Phase.Grid.Panel.edges

#check HeunSpectralTrees.Phase.Grid.Panel.linear
#print HeunSpectralTrees.Phase.Grid.Panel.linear
#print axioms HeunSpectralTrees.Phase.Grid.Panel.linear

#check HeunSpectralTrees.Phase.Grid.Panel.lipschitz
#print HeunSpectralTrees.Phase.Grid.Panel.lipschitz
#print axioms HeunSpectralTrees.Phase.Grid.Panel.lipschitz

#check HeunSpectralTrees.Phase.Grid.Panel.triangle
#print HeunSpectralTrees.Phase.Grid.Panel.triangle
#print axioms HeunSpectralTrees.Phase.Grid.Panel.triangle

#check HeunSpectralTrees.Phase.Grid.Panel.row_bound
#print HeunSpectralTrees.Phase.Grid.Panel.row_bound
#print axioms HeunSpectralTrees.Phase.Grid.Panel.row_bound

#check HeunSpectralTrees.Phase.Grid.lowPanel
#print HeunSpectralTrees.Phase.Grid.lowPanel
#print axioms HeunSpectralTrees.Phase.Grid.lowPanel

#check HeunSpectralTrees.Phase.Grid.halfPanel
#print HeunSpectralTrees.Phase.Grid.halfPanel
#print axioms HeunSpectralTrees.Phase.Grid.halfPanel

#check HeunSpectralTrees.Phase.Grid.highPanel
#print HeunSpectralTrees.Phase.Grid.highPanel
#print axioms HeunSpectralTrees.Phase.Grid.highPanel

#check HeunSpectralTrees.Phase.Grid.topPanel
#print HeunSpectralTrees.Phase.Grid.topPanel
#print axioms HeunSpectralTrees.Phase.Grid.topPanel

#check HeunSpectralTrees.Phase.Grid.all_panels
#print HeunSpectralTrees.Phase.Grid.all_panels
#print axioms HeunSpectralTrees.Phase.Grid.all_panels

#check HeunSpectralTrees.Spatial.checkFrom_first
#print HeunSpectralTrees.Spatial.checkFrom_first
#print axioms HeunSpectralTrees.Spatial.checkFrom_first

#check HeunSpectralTrees.Spatial.checkFrom_bound
#print HeunSpectralTrees.Spatial.checkFrom_bound
#print axioms HeunSpectralTrees.Spatial.checkFrom_bound

#check HeunSpectralTrees.Spatial.Certificate.bound
#print HeunSpectralTrees.Spatial.Certificate.bound
#print axioms HeunSpectralTrees.Spatial.Certificate.bound

#check HeunSpectralTrees.Spatial.smallK
#print HeunSpectralTrees.Spatial.smallK
#print axioms HeunSpectralTrees.Spatial.smallK

#check HeunSpectralTrees.Spatial.smallK_le
#print HeunSpectralTrees.Spatial.smallK_le
#print axioms HeunSpectralTrees.Spatial.smallK_le

#check HeunSpectralTrees.Spatial.weight_smallK
#print HeunSpectralTrees.Spatial.weight_smallK
#print axioms HeunSpectralTrees.Spatial.weight_smallK

#check HeunSpectralTrees.Spatial.arc_small
#print HeunSpectralTrees.Spatial.arc_small
#print axioms HeunSpectralTrees.Spatial.arc_small

#check HeunSpectralTrees.Spatial.initial_angular
#print HeunSpectralTrees.Spatial.initial_angular
#print axioms HeunSpectralTrees.Spatial.initial_angular

#check HeunSpectralTrees.Spatial.qStar_mono
#print HeunSpectralTrees.Spatial.qStar_mono
#print axioms HeunSpectralTrees.Spatial.qStar_mono

#check HeunSpectralTrees.Spatial.ray
#print HeunSpectralTrees.Spatial.ray
#print axioms HeunSpectralTrees.Spatial.ray

#check HeunSpectralTrees.Spatial.rayDensity
#print HeunSpectralTrees.Spatial.rayDensity
#print axioms HeunSpectralTrees.Spatial.rayDensity

#check HeunSpectralTrees.Spatial.ray_range
#print HeunSpectralTrees.Spatial.ray_range
#print axioms HeunSpectralTrees.Spatial.ray_range

#check HeunSpectralTrees.Spatial.ray_integrable
#print HeunSpectralTrees.Spatial.ray_integrable
#print axioms HeunSpectralTrees.Spatial.ray_integrable

#check HeunSpectralTrees.Spatial.ray_eq
#print HeunSpectralTrees.Spatial.ray_eq
#print axioms HeunSpectralTrees.Spatial.ray_eq

#check HeunSpectralTrees.Spatial.normalized_eq
#print HeunSpectralTrees.Spatial.normalized_eq
#print axioms HeunSpectralTrees.Spatial.normalized_eq

#check HeunSpectralTrees.Spatial.normalized_mono
#print HeunSpectralTrees.Spatial.normalized_mono
#print axioms HeunSpectralTrees.Spatial.normalized_mono

#check HeunSpectralTrees.Spatial.normalized_cap
#print HeunSpectralTrees.Spatial.normalized_cap
#print axioms HeunSpectralTrees.Spatial.normalized_cap

#check HeunSpectralTrees.LowContact.Motion.common_disk
#print HeunSpectralTrees.LowContact.Motion.common_disk
#print axioms HeunSpectralTrees.LowContact.Motion.common_disk

#check HeunSpectralTrees.LowContact.Motion.root_disk
#print HeunSpectralTrees.LowContact.Motion.root_disk
#print axioms HeunSpectralTrees.LowContact.Motion.root_disk

#check HeunSpectralTrees.LowContact.Motion.horizontal
#print HeunSpectralTrees.LowContact.Motion.horizontal
#print axioms HeunSpectralTrees.LowContact.Motion.horizontal

#check HeunSpectralTrees.LowContact.Motion.patches
#print HeunSpectralTrees.LowContact.Motion.patches
#print axioms HeunSpectralTrees.LowContact.Motion.patches

#check HeunSpectralTrees.LowContact.Motion.regular_charts
#print HeunSpectralTrees.LowContact.Motion.regular_charts
#print axioms HeunSpectralTrees.LowContact.Motion.regular_charts

#check HeunSpectralTrees.LowContact.Edge
#print HeunSpectralTrees.LowContact.Edge
#print axioms HeunSpectralTrees.LowContact.Edge

#check HeunSpectralTrees.LowContact.Edge.add
#print HeunSpectralTrees.LowContact.Edge.add
#print axioms HeunSpectralTrees.LowContact.Edge.add

#check HeunSpectralTrees.LowContact.Edge.eq
#print HeunSpectralTrees.LowContact.Edge.eq
#print axioms HeunSpectralTrees.LowContact.Edge.eq

#check HeunSpectralTrees.LowContact.Edge.triangle
#print HeunSpectralTrees.LowContact.Edge.triangle
#print axioms HeunSpectralTrees.LowContact.Edge.triangle

#check HeunSpectralTrees.LowContact.inside_limit
#print HeunSpectralTrees.LowContact.inside_limit
#print axioms HeunSpectralTrees.LowContact.inside_limit

#check HeunSpectralTrees.LowContact.edge_limit
#print HeunSpectralTrees.LowContact.edge_limit
#print axioms HeunSpectralTrees.LowContact.edge_limit

#check HeunSpectralTrees.LowContact.Phase.difference
#print HeunSpectralTrees.LowContact.Phase.difference
#print axioms HeunSpectralTrees.LowContact.Phase.difference

#check HeunSpectralTrees.LowContact.Sector.entrance
#print HeunSpectralTrees.LowContact.Sector.entrance
#print axioms HeunSpectralTrees.LowContact.Sector.entrance

#check HeunSpectralTrees.LowContact.Sector.past
#print HeunSpectralTrees.LowContact.Sector.past
#print axioms HeunSpectralTrees.LowContact.Sector.past

#check HeunSpectralTrees.LowContact.Sector.present
#print HeunSpectralTrees.LowContact.Sector.present
#print axioms HeunSpectralTrees.LowContact.Sector.present

#check HeunSpectralTrees.LowContact.Sector.entry_B
#print HeunSpectralTrees.LowContact.Sector.entry_B
#print axioms HeunSpectralTrees.LowContact.Sector.entry_B

#check HeunSpectralTrees.LowContact.Sector.entry_angle
#print HeunSpectralTrees.LowContact.Sector.entry_angle
#print axioms HeunSpectralTrees.LowContact.Sector.entry_angle

#check HeunSpectralTrees.LowContact.Sector.entry_chord
#print HeunSpectralTrees.LowContact.Sector.entry_chord
#print axioms HeunSpectralTrees.LowContact.Sector.entry_chord

#check HeunSpectralTrees.LowContact.Sector.entry_range
#print HeunSpectralTrees.LowContact.Sector.entry_range
#print axioms HeunSpectralTrees.LowContact.Sector.entry_range

#check HeunSpectralTrees.LowContact.Sector.at_entrance
#print HeunSpectralTrees.LowContact.Sector.at_entrance
#print axioms HeunSpectralTrees.LowContact.Sector.at_entrance

#check HeunSpectralTrees.LowContact.Sector.Y_relation
#print HeunSpectralTrees.LowContact.Sector.Y_relation
#print axioms HeunSpectralTrees.LowContact.Sector.Y_relation

#check HeunSpectralTrees.LowContact.Sector.D_relation
#print HeunSpectralTrees.LowContact.Sector.D_relation
#print axioms HeunSpectralTrees.LowContact.Sector.D_relation

#check HeunSpectralTrees.LowContact.Sector.strict_periods
#print HeunSpectralTrees.LowContact.Sector.strict_periods
#print axioms HeunSpectralTrees.LowContact.Sector.strict_periods

#check HeunSpectralTrees.LowContact.Motion.Covers
#print HeunSpectralTrees.LowContact.Motion.Covers
#print axioms HeunSpectralTrees.LowContact.Motion.Covers

#check HeunSpectralTrees.LowContact.Motion.Covers.diff
#print HeunSpectralTrees.LowContact.Motion.Covers.diff
#print axioms HeunSpectralTrees.LowContact.Motion.Covers.diff

#check HeunSpectralTrees.LowContact.Motion.zeroPatch
#print HeunSpectralTrees.LowContact.Motion.zeroPatch
#print axioms HeunSpectralTrees.LowContact.Motion.zeroPatch

#check HeunSpectralTrees.LowContact.Motion.pole_pull
#print HeunSpectralTrees.LowContact.Motion.pole_pull
#print axioms HeunSpectralTrees.LowContact.Motion.pole_pull

#check HeunSpectralTrees.LowContact.Motion.polePatch
#print HeunSpectralTrees.LowContact.Motion.polePatch
#print axioms HeunSpectralTrees.LowContact.Motion.polePatch

#check HeunSpectralTrees.LowContact.Motion.poly
#print HeunSpectralTrees.LowContact.Motion.poly
#print axioms HeunSpectralTrees.LowContact.Motion.poly

#check HeunSpectralTrees.LowContact.Motion.ratio
#print HeunSpectralTrees.LowContact.Motion.ratio
#print axioms HeunSpectralTrees.LowContact.Motion.ratio

#check HeunSpectralTrees.LowContact.Motion.tipCoefficient
#print HeunSpectralTrees.LowContact.Motion.tipCoefficient
#print axioms HeunSpectralTrees.LowContact.Motion.tipCoefficient

#check HeunSpectralTrees.LowContact.Motion.originCoefficient
#print HeunSpectralTrees.LowContact.Motion.originCoefficient
#print axioms HeunSpectralTrees.LowContact.Motion.originCoefficient

#check HeunSpectralTrees.LowContact.Motion.ratio_tip
#print HeunSpectralTrees.LowContact.Motion.ratio_tip
#print axioms HeunSpectralTrees.LowContact.Motion.ratio_tip

#check HeunSpectralTrees.LowContact.Motion.poly_limit
#print HeunSpectralTrees.LowContact.Motion.poly_limit
#print axioms HeunSpectralTrees.LowContact.Motion.poly_limit

#check HeunSpectralTrees.LowContact.Motion.coefficient_near
#print HeunSpectralTrees.LowContact.Motion.coefficient_near
#print axioms HeunSpectralTrees.LowContact.Motion.coefficient_near

#check HeunSpectralTrees.LowContact.Motion.ratio_nonzero
#print HeunSpectralTrees.LowContact.Motion.ratio_nonzero
#print axioms HeunSpectralTrees.LowContact.Motion.ratio_nonzero

#check HeunSpectralTrees.LowContact.Motion.regular_points
#print HeunSpectralTrees.LowContact.Motion.regular_points
#print axioms HeunSpectralTrees.LowContact.Motion.regular_points

#check HeunSpectralTrees.Geometry.anchor_growth
#print HeunSpectralTrees.Geometry.anchor_growth
#print axioms HeunSpectralTrees.Geometry.anchor_growth

#check HeunSpectralTrees.Geometry.compare_at_anchor
#print HeunSpectralTrees.Geometry.compare_at_anchor
#print axioms HeunSpectralTrees.Geometry.compare_at_anchor

#check HeunSpectralTrees.Geometry.inner_distance_error
#print HeunSpectralTrees.Geometry.inner_distance_error
#print axioms HeunSpectralTrees.Geometry.inner_distance_error

#check HeunSpectralTrees.Geometry.inner_distance_limit
#print HeunSpectralTrees.Geometry.inner_distance_limit
#print axioms HeunSpectralTrees.Geometry.inner_distance_limit

#check HeunSpectralTrees.Geometry.inner_close_limit
#print HeunSpectralTrees.Geometry.inner_close_limit
#print axioms HeunSpectralTrees.Geometry.inner_close_limit

#check HeunSpectralTrees.Geometry.IsShortestRay.time
#print HeunSpectralTrees.Geometry.IsShortestRay.time
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.time

#check HeunSpectralTrees.Geometry.IsShortestRay.same_time
#print HeunSpectralTrees.Geometry.IsShortestRay.same_time
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.same_time

#check HeunSpectralTrees.Geometry.unit_eq_of_long_sum
#print HeunSpectralTrees.Geometry.unit_eq_of_long_sum
#print axioms HeunSpectralTrees.Geometry.unit_eq_of_long_sum

#check HeunSpectralTrees.Geometry.IsShortestRay.agree_near
#print HeunSpectralTrees.Geometry.IsShortestRay.agree_near
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.agree_near

#check HeunSpectralTrees.Geometry.IsShortestRay.eq_of_meeting
#print HeunSpectralTrees.Geometry.IsShortestRay.eq_of_meeting
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.eq_of_meeting

#check HeunSpectralTrees.Geometry.plane_flat_chord_le_distance
#print HeunSpectralTrees.Geometry.plane_flat_chord_le_distance
#print axioms HeunSpectralTrees.Geometry.plane_flat_chord_le_distance

#check HeunSpectralTrees.Geometry.plane_flat_lower
#print HeunSpectralTrees.Geometry.plane_flat_lower
#print axioms HeunSpectralTrees.Geometry.plane_flat_lower

#check HeunSpectralTrees.Geometry.plane_flat_distance
#print HeunSpectralTrees.Geometry.plane_flat_distance
#print axioms HeunSpectralTrees.Geometry.plane_flat_distance

#check HeunSpectralTrees.Geometry.IsGeodesicRay.local_line
#print HeunSpectralTrees.Geometry.IsGeodesicRay.local_line
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.local_line

#check HeunSpectralTrees.Geometry.line_velocity
#print HeunSpectralTrees.Geometry.line_velocity
#print axioms HeunSpectralTrees.Geometry.line_velocity

#check HeunSpectralTrees.Geometry.rayPhase
#print HeunSpectralTrees.Geometry.rayPhase
#print axioms HeunSpectralTrees.Geometry.rayPhase

#check HeunSpectralTrees.Geometry.IsShortestRay.local_phase
#print HeunSpectralTrees.Geometry.IsShortestRay.local_phase
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.local_phase

#check HeunSpectralTrees.Geometry.IsShortestRay.differentiableAt
#print HeunSpectralTrees.Geometry.IsShortestRay.differentiableAt
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.differentiableAt

#check HeunSpectralTrees.Geometry.IsShortestRay.phase_eq_one
#print HeunSpectralTrees.Geometry.IsShortestRay.phase_eq_one
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.phase_eq_one

#check HeunSpectralTrees.Geometry.IsShortestRay.arclength
#print HeunSpectralTrees.Geometry.IsShortestRay.arclength
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.arclength

#check HeunSpectralTrees.Geometry.IsShortestRay.departure
#print HeunSpectralTrees.Geometry.IsShortestRay.departure
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.departure

#check HeunSpectralTrees.Periods.actionGerm
#print HeunSpectralTrees.Periods.actionGerm
#print axioms HeunSpectralTrees.Periods.actionGerm

#check HeunSpectralTrees.Periods.etaGerm
#print HeunSpectralTrees.Periods.etaGerm
#print axioms HeunSpectralTrees.Periods.etaGerm

#check HeunSpectralTrees.Periods.action_integral
#print HeunSpectralTrees.Periods.action_integral
#print axioms HeunSpectralTrees.Periods.action_integral

#check HeunSpectralTrees.Periods.action_derivative_term
#print HeunSpectralTrees.Periods.action_derivative_term
#print axioms HeunSpectralTrees.Periods.action_derivative_term

#check HeunSpectralTrees.Periods.action_derivative
#print HeunSpectralTrees.Periods.action_derivative
#print axioms HeunSpectralTrees.Periods.action_derivative

#check HeunSpectralTrees.Periods.eta_integral
#print HeunSpectralTrees.Periods.eta_integral
#print axioms HeunSpectralTrees.Periods.eta_integral

#check HeunSpectralTrees.Periods.compact_action
#print HeunSpectralTrees.Periods.compact_action
#print axioms HeunSpectralTrees.Periods.compact_action

#check HeunSpectralTrees.Periods.primitive_radius
#print HeunSpectralTrees.Periods.primitive_radius
#print axioms HeunSpectralTrees.Periods.primitive_radius

#check HeunSpectralTrees.Periods.primitive_difference
#print HeunSpectralTrees.Periods.primitive_difference
#print axioms HeunSpectralTrees.Periods.primitive_difference

#check HeunSpectralTrees.Periods.transported_value
#print HeunSpectralTrees.Periods.transported_value
#print axioms HeunSpectralTrees.Periods.transported_value

#check HeunSpectralTrees.Periods.product_support
#print HeunSpectralTrees.Periods.product_support
#print axioms HeunSpectralTrees.Periods.product_support

#check HeunSpectralTrees.Periods.radialSample
#print HeunSpectralTrees.Periods.radialSample
#print axioms HeunSpectralTrees.Periods.radialSample

#check HeunSpectralTrees.Periods.starSample
#print HeunSpectralTrees.Periods.starSample
#print axioms HeunSpectralTrees.Periods.starSample

#check HeunSpectralTrees.Periods.radialInput
#print HeunSpectralTrees.Periods.radialInput
#print axioms HeunSpectralTrees.Periods.radialInput

#check HeunSpectralTrees.Periods.starInput
#print HeunSpectralTrees.Periods.starInput
#print axioms HeunSpectralTrees.Periods.starInput

#check HeunSpectralTrees.Periods.starLaw
#print HeunSpectralTrees.Periods.starLaw
#print axioms HeunSpectralTrees.Periods.starLaw

#check HeunSpectralTrees.Periods.radialSample_continuous
#print HeunSpectralTrees.Periods.radialSample_continuous
#print axioms HeunSpectralTrees.Periods.radialSample_continuous

#check HeunSpectralTrees.Periods.starSample_continuous
#print HeunSpectralTrees.Periods.starSample_continuous
#print axioms HeunSpectralTrees.Periods.starSample_continuous

#check HeunSpectralTrees.Periods.star_parameters
#print HeunSpectralTrees.Periods.star_parameters
#print axioms HeunSpectralTrees.Periods.star_parameters

#check HeunSpectralTrees.Periods.radial_probability
#print HeunSpectralTrees.Periods.radial_probability
#print axioms HeunSpectralTrees.Periods.radial_probability

#check HeunSpectralTrees.Periods.star_input_probability
#print HeunSpectralTrees.Periods.star_input_probability
#print axioms HeunSpectralTrees.Periods.star_input_probability

#check HeunSpectralTrees.Periods.star_probability
#print HeunSpectralTrees.Periods.star_probability
#print axioms HeunSpectralTrees.Periods.star_probability

#check HeunSpectralTrees.Periods.star_input_support
#print HeunSpectralTrees.Periods.star_input_support
#print axioms HeunSpectralTrees.Periods.star_input_support

#check HeunSpectralTrees.Periods.star_image
#print HeunSpectralTrees.Periods.star_image
#print axioms HeunSpectralTrees.Periods.star_image

#check HeunSpectralTrees.Periods.star_compact
#print HeunSpectralTrees.Periods.star_compact
#print axioms HeunSpectralTrees.Periods.star_compact

#check HeunSpectralTrees.Periods.star_support
#print HeunSpectralTrees.Periods.star_support
#print axioms HeunSpectralTrees.Periods.star_support

#check HeunSpectralTrees.Periods.quartic_rotation
#print HeunSpectralTrees.Periods.quartic_rotation
#print axioms HeunSpectralTrees.Periods.quartic_rotation

#check HeunSpectralTrees.Periods.vertical_arm
#print HeunSpectralTrees.Periods.vertical_arm
#print axioms HeunSpectralTrees.Periods.vertical_arm

#check HeunSpectralTrees.Periods.vertical_jump
#print HeunSpectralTrees.Periods.vertical_jump
#print axioms HeunSpectralTrees.Periods.vertical_jump

#check HeunSpectralTrees.Operator.measurable_eval_open
#print HeunSpectralTrees.Operator.measurable_eval_open
#print axioms HeunSpectralTrees.Operator.measurable_eval_open

#check HeunSpectralTrees.Operator.measurable_probability_to_measure
#print HeunSpectralTrees.Operator.measurable_probability_to_measure
#print axioms HeunSpectralTrees.Operator.measurable_probability_to_measure

#check HeunSpectralTrees.Operator.frozen_selection
#print HeunSpectralTrees.Operator.frozen_selection
#print axioms HeunSpectralTrees.Operator.frozen_selection

#check HeunSpectralTrees.Operator.exists_frozen_kernel
#print HeunSpectralTrees.Operator.exists_frozen_kernel
#print axioms HeunSpectralTrees.Operator.exists_frozen_kernel

#check HeunSpectralTrees.Operator.exists_comparison_average
#print HeunSpectralTrees.Operator.exists_comparison_average
#print axioms HeunSpectralTrees.Operator.exists_comparison_average

#check HeunSpectralTrees.Operator.limit_cauchy
#print HeunSpectralTrees.Operator.limit_cauchy
#print axioms HeunSpectralTrees.Operator.limit_cauchy

#check HeunSpectralTrees.Operator.cluster_in_hull
#print HeunSpectralTrees.Operator.cluster_in_hull
#print axioms HeunSpectralTrees.Operator.cluster_in_hull

#check HeunSpectralTrees.Operator.hausdorff_of_full_hull
#print HeunSpectralTrees.Operator.hausdorff_of_full_hull
#print axioms HeunSpectralTrees.Operator.hausdorff_of_full_hull

#check HeunSpectralTrees.Operator.collinear_full_hull
#print HeunSpectralTrees.Operator.collinear_full_hull
#print axioms HeunSpectralTrees.Operator.collinear_full_hull

#check HeunSpectralTrees.oneRayDomain
#print HeunSpectralTrees.oneRayDomain
#print axioms HeunSpectralTrees.oneRayDomain

#check HeunSpectralTrees.heightConstant
#print HeunSpectralTrees.heightConstant
#print axioms HeunSpectralTrees.heightConstant

#check HeunSpectralTrees.centeredHeight
#print HeunSpectralTrees.centeredHeight
#print axioms HeunSpectralTrees.centeredHeight

#check HeunSpectralTrees.exteriorPotential
#print HeunSpectralTrees.exteriorPotential
#print axioms HeunSpectralTrees.exteriorPotential

#check HeunSpectralTrees.centeredHeight_at
#print HeunSpectralTrees.centeredHeight_at
#print axioms HeunSpectralTrees.centeredHeight_at

#check HeunSpectralTrees.exceptionalSlice_eq_tree
#print HeunSpectralTrees.exceptionalSlice_eq_tree
#print axioms HeunSpectralTrees.exceptionalSlice_eq_tree

#check HeunSpectralTrees.exterior_joint
#print HeunSpectralTrees.exterior_joint
#print axioms HeunSpectralTrees.exterior_joint

#check HeunSpectralTrees.exterior_patch
#print HeunSpectralTrees.exterior_patch
#print axioms HeunSpectralTrees.exterior_patch

#check HeunSpectralTrees.Operator.two_chords
#print HeunSpectralTrees.Operator.two_chords
#print axioms HeunSpectralTrees.Operator.two_chords

#check HeunSpectralTrees.Operator.circle_shortcut_at
#print HeunSpectralTrees.Operator.circle_shortcut_at
#print axioms HeunSpectralTrees.Operator.circle_shortcut_at

#check HeunSpectralTrees.Operator.circle_shortcut
#print HeunSpectralTrees.Operator.circle_shortcut
#print axioms HeunSpectralTrees.Operator.circle_shortcut

#check HeunSpectralTrees.Operator.segmentPoint_continuous
#print HeunSpectralTrees.Operator.segmentPoint_continuous
#print axioms HeunSpectralTrees.Operator.segmentPoint_continuous

#check HeunSpectralTrees.Operator.segmentPoint_image
#print HeunSpectralTrees.Operator.segmentPoint_image
#print axioms HeunSpectralTrees.Operator.segmentPoint_image

#check HeunSpectralTrees.Operator.uniformSegment
#print HeunSpectralTrees.Operator.uniformSegment
#print axioms HeunSpectralTrees.Operator.uniformSegment

#check HeunSpectralTrees.Operator.mixing_support
#print HeunSpectralTrees.Operator.mixing_support
#print axioms HeunSpectralTrees.Operator.mixing_support

#check HeunSpectralTrees.Operator.uniformSegment_support
#print HeunSpectralTrees.Operator.uniformSegment_support
#print axioms HeunSpectralTrees.Operator.uniformSegment_support

#check HeunSpectralTrees.Operator.first_order_weak
#print HeunSpectralTrees.Operator.first_order_weak
#print axioms HeunSpectralTrees.Operator.first_order_weak

#check HeunSpectralTrees.Operator.first_order_hausdorff
#print HeunSpectralTrees.Operator.first_order_hausdorff
#print axioms HeunSpectralTrees.Operator.first_order_hausdorff

#check HeunSpectralTrees.Operator.first_order
#print HeunSpectralTrees.Operator.first_order
#print axioms HeunSpectralTrees.Operator.first_order

#check HeunSpectralTrees.Selection.projection
#print HeunSpectralTrees.Selection.projection
#print axioms HeunSpectralTrees.Selection.projection

#check HeunSpectralTrees.Selection.marked_cover
#print HeunSpectralTrees.Selection.marked_cover
#print axioms HeunSpectralTrees.Selection.marked_cover

#check HeunSpectralTrees.Selection.projection_flat
#print HeunSpectralTrees.Selection.projection_flat
#print axioms HeunSpectralTrees.Selection.projection_flat

#check HeunSpectralTrees.Selection.auxiliaryPotential
#print HeunSpectralTrees.Selection.auxiliaryPotential
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential

#check HeunSpectralTrees.Selection.auxiliaryPotential_eq
#print HeunSpectralTrees.Selection.auxiliaryPotential_eq
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential_eq

#check HeunSpectralTrees.Selection.auxiliaryPotential_off_support
#print HeunSpectralTrees.Selection.auxiliaryPotential_off_support
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential_off_support

#check HeunSpectralTrees.Selection.continuous_auxiliaryPotential
#print HeunSpectralTrees.Selection.continuous_auxiliaryPotential
#print axioms HeunSpectralTrees.Selection.continuous_auxiliaryPotential

#check HeunSpectralTrees.Selection.auxiliaryPotential_dist
#print HeunSpectralTrees.Selection.auxiliaryPotential_dist
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential_dist

#check HeunSpectralTrees.Finite.Low.block_15
#print HeunSpectralTrees.Finite.Low.block_15
#print axioms HeunSpectralTrees.Finite.Low.block_15

#check HeunSpectralTrees.Finite.High.logDensity
#print HeunSpectralTrees.Finite.High.logDensity
#print axioms HeunSpectralTrees.Finite.High.logDensity

#check HeunSpectralTrees.Finite.High.costDensity
#print HeunSpectralTrees.Finite.High.costDensity
#print axioms HeunSpectralTrees.Finite.High.costDensity

#check HeunSpectralTrees.Finite.High.logDensity_nonneg
#print HeunSpectralTrees.Finite.High.logDensity_nonneg
#print axioms HeunSpectralTrees.Finite.High.logDensity_nonneg

#check HeunSpectralTrees.Finite.High.Dynamics.logDensity_measurable
#print HeunSpectralTrees.Finite.High.Dynamics.logDensity_measurable
#print axioms HeunSpectralTrees.Finite.High.Dynamics.logDensity_measurable

#check HeunSpectralTrees.Finite.High.logDensity_integral
#print HeunSpectralTrees.Finite.High.logDensity_integral
#print axioms HeunSpectralTrees.Finite.High.logDensity_integral

#check HeunSpectralTrees.Finite.High.cost_and_log
#print HeunSpectralTrees.Finite.High.cost_and_log
#print axioms HeunSpectralTrees.Finite.High.cost_and_log

#check HeunSpectralTrees.Finite.High.finalBound
#print HeunSpectralTrees.Finite.High.finalBound
#print axioms HeunSpectralTrees.Finite.High.finalBound

#check HeunSpectralTrees.Finite.High.final_of_reduction
#print HeunSpectralTrees.Finite.High.final_of_reduction
#print axioms HeunSpectralTrees.Finite.High.final_of_reduction

#check HeunSpectralTrees.Finite.High.meanSpeed
#print HeunSpectralTrees.Finite.High.meanSpeed
#print axioms HeunSpectralTrees.Finite.High.meanSpeed

#check HeunSpectralTrees.Finite.High.Sectors
#print HeunSpectralTrees.Finite.High.Sectors
#print axioms HeunSpectralTrees.Finite.High.Sectors

#check HeunSpectralTrees.Finite.High.Sectors.p
#print HeunSpectralTrees.Finite.High.Sectors.p
#print axioms HeunSpectralTrees.Finite.High.Sectors.p

#check HeunSpectralTrees.Finite.High.Sectors.A
#print HeunSpectralTrees.Finite.High.Sectors.A
#print axioms HeunSpectralTrees.Finite.High.Sectors.A

#check HeunSpectralTrees.Finite.High.Sectors.u
#print HeunSpectralTrees.Finite.High.Sectors.u
#print axioms HeunSpectralTrees.Finite.High.Sectors.u

#check HeunSpectralTrees.Finite.High.Sectors.b
#print HeunSpectralTrees.Finite.High.Sectors.b
#print axioms HeunSpectralTrees.Finite.High.Sectors.b

#check HeunSpectralTrees.Finite.High.Sectors.hk0
#print HeunSpectralTrees.Finite.High.Sectors.hk0
#print axioms HeunSpectralTrees.Finite.High.Sectors.hk0

#check HeunSpectralTrees.Finite.High.Sectors.hkR
#print HeunSpectralTrees.Finite.High.Sectors.hkR
#print axioms HeunSpectralTrees.Finite.High.Sectors.hkR

#check HeunSpectralTrees.Finite.High.Sectors.hr
#print HeunSpectralTrees.Finite.High.Sectors.hr
#print axioms HeunSpectralTrees.Finite.High.Sectors.hr

#check HeunSpectralTrees.Finite.High.Sectors.hp
#print HeunSpectralTrees.Finite.High.Sectors.hp
#print axioms HeunSpectralTrees.Finite.High.Sectors.hp

#check HeunSpectralTrees.Finite.High.Sectors.hA
#print HeunSpectralTrees.Finite.High.Sectors.hA
#print axioms HeunSpectralTrees.Finite.High.Sectors.hA

#check HeunSpectralTrees.Finite.High.Sectors.hA'
#print HeunSpectralTrees.Finite.High.Sectors.hA'
#print axioms HeunSpectralTrees.Finite.High.Sectors.hA'

#check HeunSpectralTrees.Finite.High.Sectors.increasing
#print HeunSpectralTrees.Finite.High.Sectors.increasing
#print axioms HeunSpectralTrees.Finite.High.Sectors.increasing

#check HeunSpectralTrees.Finite.High.Sectors.decreasing
#print HeunSpectralTrees.Finite.High.Sectors.decreasing
#print axioms HeunSpectralTrees.Finite.High.Sectors.decreasing

#check HeunSpectralTrees.Finite.High.Sectors.A_lt_u
#print HeunSpectralTrees.Finite.High.Sectors.A_lt_u
#print axioms HeunSpectralTrees.Finite.High.Sectors.A_lt_u

#check HeunSpectralTrees.Finite.High.Sectors.u_lt_one
#print HeunSpectralTrees.Finite.High.Sectors.u_lt_one
#print axioms HeunSpectralTrees.Finite.High.Sectors.u_lt_one

#check HeunSpectralTrees.Finite.High.Sectors.hb
#print HeunSpectralTrees.Finite.High.Sectors.hb
#print axioms HeunSpectralTrees.Finite.High.Sectors.hb

#check HeunSpectralTrees.Finite.High.Sectors.b_lt_p
#print HeunSpectralTrees.Finite.High.Sectors.b_lt_p
#print axioms HeunSpectralTrees.Finite.High.Sectors.b_lt_p

#check HeunSpectralTrees.Finite.High.Sectors.p_le
#print HeunSpectralTrees.Finite.High.Sectors.p_le
#print axioms HeunSpectralTrees.Finite.High.Sectors.p_le

#check HeunSpectralTrees.Finite.High.Sectors.antitone_b
#print HeunSpectralTrees.Finite.High.Sectors.antitone_b
#print axioms HeunSpectralTrees.Finite.High.Sectors.antitone_b

#check HeunSpectralTrees.Finite.High.Sectors.du
#print HeunSpectralTrees.Finite.High.Sectors.du
#print axioms HeunSpectralTrees.Finite.High.Sectors.du

#check HeunSpectralTrees.Finite.High.Sectors.dp
#print HeunSpectralTrees.Finite.High.Sectors.dp
#print axioms HeunSpectralTrees.Finite.High.Sectors.dp

#check HeunSpectralTrees.Finite.High.Sectors.A_bot
#print HeunSpectralTrees.Finite.High.Sectors.A_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.A_bot

#check HeunSpectralTrees.Finite.High.Sectors.u_bot
#print HeunSpectralTrees.Finite.High.Sectors.u_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.u_bot

#check HeunSpectralTrees.Finite.High.Sectors.u_top
#print HeunSpectralTrees.Finite.High.Sectors.u_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.u_top

#check HeunSpectralTrees.Finite.High.Sectors.p_bot
#print HeunSpectralTrees.Finite.High.Sectors.p_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.p_bot

#check HeunSpectralTrees.Finite.High.Sectors.p_top
#print HeunSpectralTrees.Finite.High.Sectors.p_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.p_top

#check HeunSpectralTrees.Phase.Grid.Panel.strip
#print HeunSpectralTrees.Phase.Grid.Panel.strip
#print axioms HeunSpectralTrees.Phase.Grid.Panel.strip

#check HeunSpectralTrees.Phase.Grid.Panel.estimate
#print HeunSpectralTrees.Phase.Grid.Panel.estimate
#print axioms HeunSpectralTrees.Phase.Grid.Panel.estimate

#check HeunSpectralTrees.Spatial.within_real
#print HeunSpectralTrees.Spatial.within_real
#print axioms HeunSpectralTrees.Spatial.within_real

#check HeunSpectralTrees.Spatial.Certificate.row_sound
#print HeunSpectralTrees.Spatial.Certificate.row_sound
#print axioms HeunSpectralTrees.Spatial.Certificate.row_sound

#check HeunSpectralTrees.Spatial.turn_range
#print HeunSpectralTrees.Spatial.turn_range
#print axioms HeunSpectralTrees.Spatial.turn_range

#check HeunSpectralTrees.Spatial.mean_range
#print HeunSpectralTrees.Spatial.mean_range
#print axioms HeunSpectralTrees.Spatial.mean_range

#check HeunSpectralTrees.Spatial.mean_continuous
#print HeunSpectralTrees.Spatial.mean_continuous
#print axioms HeunSpectralTrees.Spatial.mean_continuous

#check HeunSpectralTrees.Spatial.mean_full
#print HeunSpectralTrees.Spatial.mean_full
#print axioms HeunSpectralTrees.Spatial.mean_full

#check HeunSpectralTrees.Spatial.mean_convex
#print HeunSpectralTrees.Spatial.mean_convex
#print axioms HeunSpectralTrees.Spatial.mean_convex

#check HeunSpectralTrees.Spatial.mean_anti
#print HeunSpectralTrees.Spatial.mean_anti
#print axioms HeunSpectralTrees.Spatial.mean_anti

#check HeunSpectralTrees.Spatial.slope
#print HeunSpectralTrees.Spatial.slope
#print axioms HeunSpectralTrees.Spatial.slope

#check HeunSpectralTrees.Spatial.mean_shift
#print HeunSpectralTrees.Spatial.mean_shift
#print axioms HeunSpectralTrees.Spatial.mean_shift

#check HeunSpectralTrees.Spatial.baseMass
#print HeunSpectralTrees.Spatial.baseMass
#print axioms HeunSpectralTrees.Spatial.baseMass

#check HeunSpectralTrees.Spatial.quantile
#print HeunSpectralTrees.Spatial.quantile
#print axioms HeunSpectralTrees.Spatial.quantile

#check HeunSpectralTrees.Spatial.majorWeight
#print HeunSpectralTrees.Spatial.majorWeight
#print axioms HeunSpectralTrees.Spatial.majorWeight

#check HeunSpectralTrees.Spatial.quantile_pos
#print HeunSpectralTrees.Spatial.quantile_pos
#print axioms HeunSpectralTrees.Spatial.quantile_pos

#check HeunSpectralTrees.Spatial.baseMass_integral
#print HeunSpectralTrees.Spatial.baseMass_integral
#print axioms HeunSpectralTrees.Spatial.baseMass_integral

#check HeunSpectralTrees.Spatial.profile_range
#print HeunSpectralTrees.Spatial.profile_range
#print axioms HeunSpectralTrees.Spatial.profile_range

#check HeunSpectralTrees.Spatial.profile_antitone
#print HeunSpectralTrees.Spatial.profile_antitone
#print axioms HeunSpectralTrees.Spatial.profile_antitone

#check HeunSpectralTrees.Spatial.tail_deriv
#print HeunSpectralTrees.Spatial.tail_deriv
#print axioms HeunSpectralTrees.Spatial.tail_deriv

#check HeunSpectralTrees.Spatial.majorWeight_nonneg
#print HeunSpectralTrees.Spatial.majorWeight_nonneg
#print axioms HeunSpectralTrees.Spatial.majorWeight_nonneg

#check HeunSpectralTrees.Spatial.profile_tail_deriv
#print HeunSpectralTrees.Spatial.profile_tail_deriv
#print axioms HeunSpectralTrees.Spatial.profile_tail_deriv

#check HeunSpectralTrees.Spatial.profile_tail_bot
#print HeunSpectralTrees.Spatial.profile_tail_bot
#print axioms HeunSpectralTrees.Spatial.profile_tail_bot

#check HeunSpectralTrees.Spatial.majorWeight_integrable
#print HeunSpectralTrees.Spatial.majorWeight_integrable
#print axioms HeunSpectralTrees.Spatial.majorWeight_integrable

#check HeunSpectralTrees.Spatial.majorWeight_integral
#print HeunSpectralTrees.Spatial.majorWeight_integral
#print axioms HeunSpectralTrees.Spatial.majorWeight_integral

#check HeunSpectralTrees.Spatial.unit_normalized
#print HeunSpectralTrees.Spatial.unit_normalized
#print axioms HeunSpectralTrees.Spatial.unit_normalized

#check HeunSpectralTrees.Spatial.uniform_normalized
#print HeunSpectralTrees.Spatial.uniform_normalized
#print axioms HeunSpectralTrees.Spatial.uniform_normalized

#check HeunSpectralTrees.Spatial.uniform_far
#print HeunSpectralTrees.Spatial.uniform_far
#print axioms HeunSpectralTrees.Spatial.uniform_far

#check HeunSpectralTrees.Spatial.shift_uniform
#print HeunSpectralTrees.Spatial.shift_uniform
#print axioms HeunSpectralTrees.Spatial.shift_uniform

#check HeunSpectralTrees.Spatial.uniform_pair
#print HeunSpectralTrees.Spatial.uniform_pair
#print axioms HeunSpectralTrees.Spatial.uniform_pair

#check HeunSpectralTrees.Spatial.uniform_cutoffs
#print HeunSpectralTrees.Spatial.uniform_cutoffs
#print axioms HeunSpectralTrees.Spatial.uniform_cutoffs

#check HeunSpectralTrees.LowContact.Motion.LiftedStar
#print HeunSpectralTrees.LowContact.Motion.LiftedStar
#print axioms HeunSpectralTrees.LowContact.Motion.LiftedStar

#check HeunSpectralTrees.LowContact.Motion.lifted
#print HeunSpectralTrees.LowContact.Motion.lifted
#print axioms HeunSpectralTrees.LowContact.Motion.lifted

#check HeunSpectralTrees.LowContact.Motion.lifted_flow
#print HeunSpectralTrees.LowContact.Motion.lifted_flow
#print axioms HeunSpectralTrees.LowContact.Motion.lifted_flow

#check HeunSpectralTrees.LowContact.Motion.lifted_value
#print HeunSpectralTrees.LowContact.Motion.lifted_value
#print axioms HeunSpectralTrees.LowContact.Motion.lifted_value

#check HeunSpectralTrees.LowContact.Sector.cone
#print HeunSpectralTrees.LowContact.Sector.cone
#print axioms HeunSpectralTrees.LowContact.Sector.cone

#check HeunSpectralTrees.LowContact.Sector.middle
#print HeunSpectralTrees.LowContact.Sector.middle
#print axioms HeunSpectralTrees.LowContact.Sector.middle

#check HeunSpectralTrees.LowContact.Sector.tips
#print HeunSpectralTrees.LowContact.Sector.tips
#print axioms HeunSpectralTrees.LowContact.Sector.tips

#check HeunSpectralTrees.LowContact.Sector.convex_cone
#print HeunSpectralTrees.LowContact.Sector.convex_cone
#print axioms HeunSpectralTrees.LowContact.Sector.convex_cone

#check HeunSpectralTrees.LowContact.Sector.origin
#print HeunSpectralTrees.LowContact.Sector.origin
#print axioms HeunSpectralTrees.LowContact.Sector.origin

#check HeunSpectralTrees.LowContact.Sector.im_A
#print HeunSpectralTrees.LowContact.Sector.im_A
#print axioms HeunSpectralTrees.LowContact.Sector.im_A

#check HeunSpectralTrees.LowContact.Sector.im_B
#print HeunSpectralTrees.LowContact.Sector.im_B
#print axioms HeunSpectralTrees.LowContact.Sector.im_B

#check HeunSpectralTrees.LowContact.Sector.cone_A
#print HeunSpectralTrees.LowContact.Sector.cone_A
#print axioms HeunSpectralTrees.LowContact.Sector.cone_A

#check HeunSpectralTrees.LowContact.Sector.cone_B
#print HeunSpectralTrees.LowContact.Sector.cone_B
#print axioms HeunSpectralTrees.LowContact.Sector.cone_B

#check HeunSpectralTrees.LowContact.Sector.middle_left
#print HeunSpectralTrees.LowContact.Sector.middle_left
#print axioms HeunSpectralTrees.LowContact.Sector.middle_left

#check HeunSpectralTrees.LowContact.Sector.middle_right
#print HeunSpectralTrees.LowContact.Sector.middle_right
#print axioms HeunSpectralTrees.LowContact.Sector.middle_right

#check HeunSpectralTrees.LowContact.Sector.cone_iff
#print HeunSpectralTrees.LowContact.Sector.cone_iff
#print axioms HeunSpectralTrees.LowContact.Sector.cone_iff

#check HeunSpectralTrees.LowContact.Sector.middle_mem
#print HeunSpectralTrees.LowContact.Sector.middle_mem
#print axioms HeunSpectralTrees.LowContact.Sector.middle_mem

#check HeunSpectralTrees.LowContact.Sector.im_below
#print HeunSpectralTrees.LowContact.Sector.im_below
#print axioms HeunSpectralTrees.LowContact.Sector.im_below

#check HeunSpectralTrees.LowContact.Sector.tip_properties
#print HeunSpectralTrees.LowContact.Sector.tip_properties
#print axioms HeunSpectralTrees.LowContact.Sector.tip_properties

#check HeunSpectralTrees.LowContact.Sector.tip_slit
#print HeunSpectralTrees.LowContact.Sector.tip_slit
#print axioms HeunSpectralTrees.LowContact.Sector.tip_slit

#check HeunSpectralTrees.LowContact.Motion.Frame
#print HeunSpectralTrees.LowContact.Motion.Frame
#print axioms HeunSpectralTrees.LowContact.Motion.Frame

#check HeunSpectralTrees.LowContact.Motion.frames
#print HeunSpectralTrees.LowContact.Motion.frames
#print axioms HeunSpectralTrees.LowContact.Motion.frames

#check HeunSpectralTrees.LowContact.Hull.time
#print HeunSpectralTrees.LowContact.Hull.time
#print axioms HeunSpectralTrees.LowContact.Hull.time

#check HeunSpectralTrees.LowContact.Hull.edge
#print HeunSpectralTrees.LowContact.Hull.edge
#print axioms HeunSpectralTrees.LowContact.Hull.edge

#check HeunSpectralTrees.LowContact.Hull.rim
#print HeunSpectralTrees.LowContact.Hull.rim
#print axioms HeunSpectralTrees.LowContact.Hull.rim

#check HeunSpectralTrees.LowContact.Hull.edge_form_cont
#print HeunSpectralTrees.LowContact.Hull.edge_form_cont
#print axioms HeunSpectralTrees.LowContact.Hull.edge_form_cont

#check HeunSpectralTrees.LowContact.Hull.edge_regular
#print HeunSpectralTrees.LowContact.Hull.edge_regular
#print axioms HeunSpectralTrees.LowContact.Hull.edge_regular

#check HeunSpectralTrees.LowContact.prescribed_negative
#print HeunSpectralTrees.LowContact.prescribed_negative
#print axioms HeunSpectralTrees.LowContact.prescribed_negative

#check HeunSpectralTrees.LowContact.prescribed_h
#print HeunSpectralTrees.LowContact.prescribed_h
#print axioms HeunSpectralTrees.LowContact.prescribed_h

#check HeunSpectralTrees.LowContact.prescribed_YX
#print HeunSpectralTrees.LowContact.prescribed_YX
#print axioms HeunSpectralTrees.LowContact.prescribed_YX

#check HeunSpectralTrees.LowContact.prescribed_XB
#print HeunSpectralTrees.LowContact.prescribed_XB
#print axioms HeunSpectralTrees.LowContact.prescribed_XB

#check HeunSpectralTrees.LowContact.Sector.wx
#print HeunSpectralTrees.LowContact.Sector.wx
#print axioms HeunSpectralTrees.LowContact.Sector.wx

#check HeunSpectralTrees.LowContact.Sector.no_inward_YX
#print HeunSpectralTrees.LowContact.Sector.no_inward_YX
#print axioms HeunSpectralTrees.LowContact.Sector.no_inward_YX

#check HeunSpectralTrees.LowContact.Sector.no_outward_YX
#print HeunSpectralTrees.LowContact.Sector.no_outward_YX
#print axioms HeunSpectralTrees.LowContact.Sector.no_outward_YX

#check HeunSpectralTrees.Geometry.moving_coarse
#print HeunSpectralTrees.Geometry.moving_coarse
#print axioms HeunSpectralTrees.Geometry.moving_coarse

#check HeunSpectralTrees.Geometry.distanceAllowance_monotone
#print HeunSpectralTrees.Geometry.distanceAllowance_monotone
#print axioms HeunSpectralTrees.Geometry.distanceAllowance_monotone

#check HeunSpectralTrees.Geometry.disk_additive
#print HeunSpectralTrees.Geometry.disk_additive
#print axioms HeunSpectralTrees.Geometry.disk_additive

#check HeunSpectralTrees.Geometry.collision_collar
#print HeunSpectralTrees.Geometry.collision_collar
#print axioms HeunSpectralTrees.Geometry.collision_collar

#check HeunSpectralTrees.Geometry.limit_ray_height
#print HeunSpectralTrees.Geometry.limit_ray_height
#print axioms HeunSpectralTrees.Geometry.limit_ray_height

#check HeunSpectralTrees.Geometry.geodesic_escape
#print HeunSpectralTrees.Geometry.geodesic_escape
#print axioms HeunSpectralTrees.Geometry.geodesic_escape

#check HeunSpectralTrees.Geometry.regular_at_infinity
#print HeunSpectralTrees.Geometry.regular_at_infinity
#print axioms HeunSpectralTrees.Geometry.regular_at_infinity

#check HeunSpectralTrees.Geometry.isShortestRay_of_tendsto
#print HeunSpectralTrees.Geometry.isShortestRay_of_tendsto
#print axioms HeunSpectralTrees.Geometry.isShortestRay_of_tendsto

#check HeunSpectralTrees.Geometry.plane_distanceTo_pos
#print HeunSpectralTrees.Geometry.plane_distanceTo_pos
#print axioms HeunSpectralTrees.Geometry.plane_distanceTo_pos

#check HeunSpectralTrees.Geometry.IsGeodesicRay.time
#print HeunSpectralTrees.Geometry.IsGeodesicRay.time
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.time

#check HeunSpectralTrees.Geometry.IsGeodesicRay.same_time
#print HeunSpectralTrees.Geometry.IsGeodesicRay.same_time
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.same_time

#check HeunSpectralTrees.Geometry.IsGeodesicRay.agree_near
#print HeunSpectralTrees.Geometry.IsGeodesicRay.agree_near
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.agree_near

#check HeunSpectralTrees.Geometry.IsGeodesicRay.eq_of_meeting
#print HeunSpectralTrees.Geometry.IsGeodesicRay.eq_of_meeting
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.eq_of_meeting

#check HeunSpectralTrees.Geometry.IsShortestRay.acceleration
#print HeunSpectralTrees.Geometry.IsShortestRay.acceleration
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.acceleration

#check HeunSpectralTrees.Geometry.departureRatio
#print HeunSpectralTrees.Geometry.departureRatio
#print axioms HeunSpectralTrees.Geometry.departureRatio

#check HeunSpectralTrees.Geometry.IsShortestRay.velocity_ne_zero
#print HeunSpectralTrees.Geometry.IsShortestRay.velocity_ne_zero
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.velocity_ne_zero

#check HeunSpectralTrees.Geometry.IsShortestRay.ratio_pow
#print HeunSpectralTrees.Geometry.IsShortestRay.ratio_pow
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.ratio_pow

#check HeunSpectralTrees.Geometry.ratio_deriv_formula
#print HeunSpectralTrees.Geometry.ratio_deriv_formula
#print axioms HeunSpectralTrees.Geometry.ratio_deriv_formula

#check HeunSpectralTrees.Geometry.IsShortestRay.ratio_deriv
#print HeunSpectralTrees.Geometry.IsShortestRay.ratio_deriv
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.ratio_deriv

#check HeunSpectralTrees.Geometry.local_affine_derivative
#print HeunSpectralTrees.Geometry.local_affine_derivative
#print axioms HeunSpectralTrees.Geometry.local_affine_derivative

#check HeunSpectralTrees.Geometry.straight_image
#print HeunSpectralTrees.Geometry.straight_image
#print axioms HeunSpectralTrees.Geometry.straight_image

#check HeunSpectralTrees.Geometry.segment_image
#print HeunSpectralTrees.Geometry.segment_image
#print axioms HeunSpectralTrees.Geometry.segment_image

#check HeunSpectralTrees.Periods.eventually_cobounded_neighborhood
#print HeunSpectralTrees.Periods.eventually_cobounded_neighborhood
#print axioms HeunSpectralTrees.Periods.eventually_cobounded_neighborhood

#check HeunSpectralTrees.Periods.pf_congr
#print HeunSpectralTrees.Periods.pf_congr
#print axioms HeunSpectralTrees.Periods.pf_congr

#check HeunSpectralTrees.Periods.detour_normalization
#print HeunSpectralTrees.Periods.detour_normalization
#print axioms HeunSpectralTrees.Periods.detour_normalization

#check HeunSpectralTrees.Periods.pf_of_radial
#print HeunSpectralTrees.Periods.pf_of_radial
#print axioms HeunSpectralTrees.Periods.pf_of_radial

#check HeunSpectralTrees.Periods.action_diff_integral
#print HeunSpectralTrees.Periods.action_diff_integral
#print axioms HeunSpectralTrees.Periods.action_diff_integral

#check HeunSpectralTrees.Periods.action_boundary_zero
#print HeunSpectralTrees.Periods.action_boundary_zero
#print axioms HeunSpectralTrees.Periods.action_boundary_zero

#check HeunSpectralTrees.Periods.tipZ
#print HeunSpectralTrees.Periods.tipZ
#print axioms HeunSpectralTrees.Periods.tipZ

#check HeunSpectralTrees.Periods.tipY
#print HeunSpectralTrees.Periods.tipY
#print axioms HeunSpectralTrees.Periods.tipY

#check HeunSpectralTrees.Periods.tipOmega
#print HeunSpectralTrees.Periods.tipOmega
#print axioms HeunSpectralTrees.Periods.tipOmega

#check HeunSpectralTrees.Periods.tipEta
#print HeunSpectralTrees.Periods.tipEta
#print axioms HeunSpectralTrees.Periods.tipEta

#check HeunSpectralTrees.Periods.tipChange
#print HeunSpectralTrees.Periods.tipChange
#print axioms HeunSpectralTrees.Periods.tipChange

#check HeunSpectralTrees.Periods.tip_cover
#print HeunSpectralTrees.Periods.tip_cover
#print axioms HeunSpectralTrees.Periods.tip_cover

#check HeunSpectralTrees.Periods.tipZ_derivative
#print HeunSpectralTrees.Periods.tipZ_derivative
#print axioms HeunSpectralTrees.Periods.tipZ_derivative

#check HeunSpectralTrees.Periods.tip_omega
#print HeunSpectralTrees.Periods.tip_omega
#print axioms HeunSpectralTrees.Periods.tip_omega

#check HeunSpectralTrees.Periods.tip_eta
#print HeunSpectralTrees.Periods.tip_eta
#print axioms HeunSpectralTrees.Periods.tip_eta

#check HeunSpectralTrees.Periods.tip_change
#print HeunSpectralTrees.Periods.tip_change
#print axioms HeunSpectralTrees.Periods.tip_change

#check HeunSpectralTrees.Periods.tip_boundary
#print HeunSpectralTrees.Periods.tip_boundary
#print axioms HeunSpectralTrees.Periods.tip_boundary

#check HeunSpectralTrees.Periods.piece_pf_center
#print HeunSpectralTrees.Periods.piece_pf_center
#print axioms HeunSpectralTrees.Periods.piece_pf_center

#check HeunSpectralTrees.Periods.shift_bound
#print HeunSpectralTrees.Periods.shift_bound
#print axioms HeunSpectralTrees.Periods.shift_bound

#check HeunSpectralTrees.Periods.piece_pf
#print HeunSpectralTrees.Periods.piece_pf
#print axioms HeunSpectralTrees.Periods.piece_pf

#check HeunSpectralTrees.pointMasses_map
#print HeunSpectralTrees.pointMasses_map
#print axioms HeunSpectralTrees.pointMasses_map

#check HeunSpectralTrees.Operator.translate_spectralMeasure
#print HeunSpectralTrees.Operator.translate_spectralMeasure
#print axioms HeunSpectralTrees.Operator.translate_spectralMeasure

#check HeunSpectralTrees.Operator.translate_limit
#print HeunSpectralTrees.Operator.translate_limit
#print axioms HeunSpectralTrees.Operator.translate_limit

#check HeunSpectralTrees.Operator.normalized_frozen_comparison
#print HeunSpectralTrees.Operator.normalized_frozen_comparison
#print axioms HeunSpectralTrees.Operator.normalized_frozen_comparison

#check HeunSpectralTrees.Operator.selection_agrees
#print HeunSpectralTrees.Operator.selection_agrees
#print axioms HeunSpectralTrees.Operator.selection_agrees

#check HeunSpectralTrees.heightConstant_integrable
#print HeunSpectralTrees.heightConstant_integrable
#print axioms HeunSpectralTrees.heightConstant_integrable

#check HeunSpectralTrees.Operator.radialRemainder_integrable
#print HeunSpectralTrees.Operator.radialRemainder_integrable
#print axioms HeunSpectralTrees.Operator.radialRemainder_integrable

#check HeunSpectralTrees.Operator.radialHeight
#print HeunSpectralTrees.Operator.radialHeight
#print axioms HeunSpectralTrees.Operator.radialHeight

#check HeunSpectralTrees.Operator.radialHeight_exterior
#print HeunSpectralTrees.Operator.radialHeight_exterior
#print axioms HeunSpectralTrees.Operator.radialHeight_exterior

#check HeunSpectralTrees.Energy.connection
#print HeunSpectralTrees.Energy.connection
#print axioms HeunSpectralTrees.Energy.connection

#check HeunSpectralTrees.Energy.reciprocal_velocity
#print HeunSpectralTrees.Energy.reciprocal_velocity
#print axioms HeunSpectralTrees.Energy.reciprocal_velocity

#check HeunSpectralTrees.Energy.pole_transport
#print HeunSpectralTrees.Energy.pole_transport
#print axioms HeunSpectralTrees.Energy.pole_transport

#check HeunSpectralTrees.Energy.connection_labels
#print HeunSpectralTrees.Energy.connection_labels
#print axioms HeunSpectralTrees.Energy.connection_labels

#check HeunSpectralTrees.Operator.ratio_at_infinity
#print HeunSpectralTrees.Operator.ratio_at_infinity
#print axioms HeunSpectralTrees.Operator.ratio_at_infinity

#check HeunSpectralTrees.Operator.ratio_near_degree
#print HeunSpectralTrees.Operator.ratio_near_degree
#print axioms HeunSpectralTrees.Operator.ratio_near_degree

#check HeunSpectralTrees.Operator.inside_real_part
#print HeunSpectralTrees.Operator.inside_real_part
#print axioms HeunSpectralTrees.Operator.inside_real_part

#check HeunSpectralTrees.Operator.radialVelocity
#print HeunSpectralTrees.Operator.radialVelocity
#print axioms HeunSpectralTrees.Operator.radialVelocity

#check HeunSpectralTrees.Operator.radialVelocity_derivative
#print HeunSpectralTrees.Operator.radialVelocity_derivative
#print axioms HeunSpectralTrees.Operator.radialVelocity_derivative

#check HeunSpectralTrees.Operator.radialVelocity_negative
#print HeunSpectralTrees.Operator.radialVelocity_negative
#print axioms HeunSpectralTrees.Operator.radialVelocity_negative

#check HeunSpectralTrees.Operator.norm_derivative
#print HeunSpectralTrees.Operator.norm_derivative
#print axioms HeunSpectralTrees.Operator.norm_derivative

#check HeunSpectralTrees.Selection.auxiliaryPotential_ae_near
#print HeunSpectralTrees.Selection.auxiliaryPotential_ae_near
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential_ae_near

#check HeunSpectralTrees.Selection.auxiliaryPotential_ae
#print HeunSpectralTrees.Selection.auxiliaryPotential_ae
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential_ae

#check HeunSpectralTrees.Selection.auxiliary_end_height
#print HeunSpectralTrees.Selection.auxiliary_end_height
#print axioms HeunSpectralTrees.Selection.auxiliary_end_height

#check HeunSpectralTrees.Selection.auxiliary_sheet_support
#print HeunSpectralTrees.Selection.auxiliary_sheet_support
#print axioms HeunSpectralTrees.Selection.auxiliary_sheet_support

#check HeunSpectralTrees.Selection.MarkedDisk
#print HeunSpectralTrees.Selection.MarkedDisk
#print axioms HeunSpectralTrees.Selection.MarkedDisk

#check HeunSpectralTrees.Selection.exists_markedDisk
#print HeunSpectralTrees.Selection.exists_markedDisk
#print axioms HeunSpectralTrees.Selection.exists_markedDisk

#check HeunSpectralTrees.Selection.MarkedDisk.sheet
#print HeunSpectralTrees.Selection.MarkedDisk.sheet
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet

#check HeunSpectralTrees.Selection.MarkedDisk.sheet_regular
#print HeunSpectralTrees.Selection.MarkedDisk.sheet_regular
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet_regular

#check HeunSpectralTrees.Selection.MarkedDisk.sheet_equation
#print HeunSpectralTrees.Selection.MarkedDisk.sheet_equation
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet_equation

#check HeunSpectralTrees.Selection.MarkedDisk.sheet_zero
#print HeunSpectralTrees.Selection.MarkedDisk.sheet_zero
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet_zero

#check HeunSpectralTrees.Selection.MarkedDisk.sheet_calibration
#print HeunSpectralTrees.Selection.MarkedDisk.sheet_calibration
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet_calibration

#check HeunSpectralTrees.Finite.Low.block_16
#print HeunSpectralTrees.Finite.Low.block_16
#print axioms HeunSpectralTrees.Finite.Low.block_16

#check HeunSpectralTrees.Finite.High.entropy
#print HeunSpectralTrees.Finite.High.entropy
#print axioms HeunSpectralTrees.Finite.High.entropy

#check HeunSpectralTrees.Finite.High.total_energy
#print HeunSpectralTrees.Finite.High.total_energy
#print axioms HeunSpectralTrees.Finite.High.total_energy

#check HeunSpectralTrees.Finite.High.first_ge_five
#print HeunSpectralTrees.Finite.High.first_ge_five
#print axioms HeunSpectralTrees.Finite.High.first_ge_five

#check HeunSpectralTrees.Finite.High.P_first
#print HeunSpectralTrees.Finite.High.P_first
#print axioms HeunSpectralTrees.Finite.High.P_first

#check HeunSpectralTrees.Finite.High.increasing_poly
#print HeunSpectralTrees.Finite.High.increasing_poly
#print axioms HeunSpectralTrees.Finite.High.increasing_poly

#check HeunSpectralTrees.Finite.High.final_le_upper
#print HeunSpectralTrees.Finite.High.final_le_upper
#print axioms HeunSpectralTrees.Finite.High.final_le_upper

#check HeunSpectralTrees.Finite.High.scalar_gap
#print HeunSpectralTrees.Finite.High.scalar_gap
#print axioms HeunSpectralTrees.Finite.High.scalar_gap

#check HeunSpectralTrees.Finite.High.gap_of_reduction
#print HeunSpectralTrees.Finite.High.gap_of_reduction
#print axioms HeunSpectralTrees.Finite.High.gap_of_reduction

#check HeunSpectralTrees.Finite.High.Sectors.raw
#print HeunSpectralTrees.Finite.High.Sectors.raw
#print axioms HeunSpectralTrees.Finite.High.Sectors.raw

#check HeunSpectralTrees.Finite.High.Sectors.M₀
#print HeunSpectralTrees.Finite.High.Sectors.M₀
#print axioms HeunSpectralTrees.Finite.High.Sectors.M₀

#check HeunSpectralTrees.Finite.High.Sectors.factor
#print HeunSpectralTrees.Finite.High.Sectors.factor
#print axioms HeunSpectralTrees.Finite.High.Sectors.factor

#check HeunSpectralTrees.Finite.High.Sectors.H
#print HeunSpectralTrees.Finite.High.Sectors.H
#print axioms HeunSpectralTrees.Finite.High.Sectors.H

#check HeunSpectralTrees.Finite.High.Sectors.raw_pos
#print HeunSpectralTrees.Finite.High.Sectors.raw_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.raw_pos

#check HeunSpectralTrees.Finite.High.Sectors.draw
#print HeunSpectralTrees.Finite.High.Sectors.draw
#print axioms HeunSpectralTrees.Finite.High.Sectors.draw

#check HeunSpectralTrees.Finite.High.Sectors.decay
#print HeunSpectralTrees.Finite.High.Sectors.decay
#print axioms HeunSpectralTrees.Finite.High.Sectors.decay

#check HeunSpectralTrees.Finite.High.Sectors.raw_mass_cont
#print HeunSpectralTrees.Finite.High.Sectors.raw_mass_cont
#print axioms HeunSpectralTrees.Finite.High.Sectors.raw_mass_cont

#check HeunSpectralTrees.Finite.High.Sectors.raw_mass_int
#print HeunSpectralTrees.Finite.High.Sectors.raw_mass_int
#print axioms HeunSpectralTrees.Finite.High.Sectors.raw_mass_int

#check HeunSpectralTrees.Finite.High.Sectors.M₀_pos
#print HeunSpectralTrees.Finite.High.Sectors.M₀_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.M₀_pos

#check HeunSpectralTrees.Finite.High.Sectors.factor_pos
#print HeunSpectralTrees.Finite.High.Sectors.factor_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.factor_pos

#check HeunSpectralTrees.Finite.High.Sectors.H_pos
#print HeunSpectralTrees.Finite.High.Sectors.H_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.H_pos

#check HeunSpectralTrees.Finite.High.Sectors.dH
#print HeunSpectralTrees.Finite.High.Sectors.dH
#print axioms HeunSpectralTrees.Finite.High.Sectors.dH

#check HeunSpectralTrees.Finite.High.Sectors.total_mass
#print HeunSpectralTrees.Finite.High.Sectors.total_mass
#print axioms HeunSpectralTrees.Finite.High.Sectors.total_mass

#check HeunSpectralTrees.Finite.High.Sectors.H_bot
#print HeunSpectralTrees.Finite.High.Sectors.H_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.H_bot

#check HeunSpectralTrees.Finite.High.Sectors.H_top
#print HeunSpectralTrees.Finite.High.Sectors.H_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.H_top

#check HeunSpectralTrees.Finite.High.Sectors.mass
#print HeunSpectralTrees.Finite.High.Sectors.mass
#print axioms HeunSpectralTrees.Finite.High.Sectors.mass

#check HeunSpectralTrees.Finite.High.Sectors.normalized
#print HeunSpectralTrees.Finite.High.Sectors.normalized
#print axioms HeunSpectralTrees.Finite.High.Sectors.normalized

#check HeunSpectralTrees.Finite.High.mean_scale
#print HeunSpectralTrees.Finite.High.mean_scale
#print axioms HeunSpectralTrees.Finite.High.mean_scale

#check HeunSpectralTrees.Finite.High.mix_modes
#print HeunSpectralTrees.Finite.High.mix_modes
#print axioms HeunSpectralTrees.Finite.High.mix_modes

#check HeunSpectralTrees.Finite.High.Datum.L_nonneg
#print HeunSpectralTrees.Finite.High.Datum.L_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.L_nonneg

#check HeunSpectralTrees.Finite.High.Datum.M_nonneg
#print HeunSpectralTrees.Finite.High.Datum.M_nonneg
#print axioms HeunSpectralTrees.Finite.High.Datum.M_nonneg

#check HeunSpectralTrees.Finite.High.Datum.root_control
#print HeunSpectralTrees.Finite.High.Datum.root_control
#print axioms HeunSpectralTrees.Finite.High.Datum.root_control

#check HeunSpectralTrees.Finite.High.Sectors.A_top
#print HeunSpectralTrees.Finite.High.Sectors.A_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.A_top

#check HeunSpectralTrees.Finite.High.Sectors.speed_le
#print HeunSpectralTrees.Finite.High.Sectors.speed_le
#print axioms HeunSpectralTrees.Finite.High.Sectors.speed_le

#check HeunSpectralTrees.Finite.High.Sectors.speed_lower
#print HeunSpectralTrees.Finite.High.Sectors.speed_lower
#print axioms HeunSpectralTrees.Finite.High.Sectors.speed_lower

#check HeunSpectralTrees.Finite.High.Sectors.speed_top
#print HeunSpectralTrees.Finite.High.Sectors.speed_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.speed_top

#check HeunSpectralTrees.Finite.High.Sectors.ρ_top
#print HeunSpectralTrees.Finite.High.Sectors.ρ_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.ρ_top

#check HeunSpectralTrees.Finite.High.multiplier
#print HeunSpectralTrees.Finite.High.multiplier
#print axioms HeunSpectralTrees.Finite.High.multiplier

#check HeunSpectralTrees.Finite.High.virial
#print HeunSpectralTrees.Finite.High.virial
#print axioms HeunSpectralTrees.Finite.High.virial

#check HeunSpectralTrees.Finite.High.dVirial
#print HeunSpectralTrees.Finite.High.dVirial
#print axioms HeunSpectralTrees.Finite.High.dVirial

#check HeunSpectralTrees.Finite.High.virial_derivative
#print HeunSpectralTrees.Finite.High.virial_derivative
#print axioms HeunSpectralTrees.Finite.High.virial_derivative

#check HeunSpectralTrees.Finite.High.virial_bot
#print HeunSpectralTrees.Finite.High.virial_bot
#print axioms HeunSpectralTrees.Finite.High.virial_bot

#check HeunSpectralTrees.Finite.High.virial_top
#print HeunSpectralTrees.Finite.High.virial_top
#print axioms HeunSpectralTrees.Finite.High.virial_top

#check HeunSpectralTrees.Finite.High.spatialTerm
#print HeunSpectralTrees.Finite.High.spatialTerm
#print axioms HeunSpectralTrees.Finite.High.spatialTerm

#check HeunSpectralTrees.Finite.High.size
#print HeunSpectralTrees.Finite.High.size
#print axioms HeunSpectralTrees.Finite.High.size

#check HeunSpectralTrees.Finite.High.basic
#print HeunSpectralTrees.Finite.High.basic
#print axioms HeunSpectralTrees.Finite.High.basic

#check HeunSpectralTrees.Finite.High.square_profile
#print HeunSpectralTrees.Finite.High.square_profile
#print axioms HeunSpectralTrees.Finite.High.square_profile

#check HeunSpectralTrees.Phase.capV
#print HeunSpectralTrees.Phase.capV
#print axioms HeunSpectralTrees.Phase.capV

#check HeunSpectralTrees.Phase.capL
#print HeunSpectralTrees.Phase.capL
#print axioms HeunSpectralTrees.Phase.capL

#check HeunSpectralTrees.Phase.capT
#print HeunSpectralTrees.Phase.capT
#print axioms HeunSpectralTrees.Phase.capT

#check HeunSpectralTrees.Phase.dA
#print HeunSpectralTrees.Phase.dA
#print axioms HeunSpectralTrees.Phase.dA

#check HeunSpectralTrees.Phase.dlogZ
#print HeunSpectralTrees.Phase.dlogZ
#print axioms HeunSpectralTrees.Phase.dlogZ

#check HeunSpectralTrees.Phase.capGap
#print HeunSpectralTrees.Phase.capGap
#print axioms HeunSpectralTrees.Phase.capGap

#check HeunSpectralTrees.Phase.dcapGap
#print HeunSpectralTrees.Phase.dcapGap
#print axioms HeunSpectralTrees.Phase.dcapGap

#check HeunSpectralTrees.Phase.gap_nonpos
#print HeunSpectralTrees.Phase.gap_nonpos
#print axioms HeunSpectralTrees.Phase.gap_nonpos

#check HeunSpectralTrees.Phase.cap_inverse
#print HeunSpectralTrees.Phase.cap_inverse
#print axioms HeunSpectralTrees.Phase.cap_inverse

#check HeunSpectralTrees.Phase.cap_A
#print HeunSpectralTrees.Phase.cap_A
#print axioms HeunSpectralTrees.Phase.cap_A

#check HeunSpectralTrees.Phase.capV_lt
#print HeunSpectralTrees.Phase.capV_lt
#print axioms HeunSpectralTrees.Phase.capV_lt

#check HeunSpectralTrees.Phase.cap_log
#print HeunSpectralTrees.Phase.cap_log
#print axioms HeunSpectralTrees.Phase.cap_log

#check HeunSpectralTrees.Phase.capV_le
#print HeunSpectralTrees.Phase.capV_le
#print axioms HeunSpectralTrees.Phase.capV_le

#check HeunSpectralTrees.Phase.capL_le
#print HeunSpectralTrees.Phase.capL_le
#print axioms HeunSpectralTrees.Phase.capL_le

#check HeunSpectralTrees.Phase.capV_div_le
#print HeunSpectralTrees.Phase.capV_div_le
#print axioms HeunSpectralTrees.Phase.capV_div_le

#check HeunSpectralTrees.Phase.capT_le_one
#print HeunSpectralTrees.Phase.capT_le_one
#print axioms HeunSpectralTrees.Phase.capT_le_one

#check HeunSpectralTrees.Phase.capT_le
#print HeunSpectralTrees.Phase.capT_le
#print axioms HeunSpectralTrees.Phase.capT_le

#check HeunSpectralTrees.Phase.width
#print HeunSpectralTrees.Phase.width
#print axioms HeunSpectralTrees.Phase.width

#check HeunSpectralTrees.Phase.width_pos
#print HeunSpectralTrees.Phase.width_pos
#print axioms HeunSpectralTrees.Phase.width_pos

#check HeunSpectralTrees.Phase.width_pair
#print HeunSpectralTrees.Phase.width_pair
#print axioms HeunSpectralTrees.Phase.width_pair

#check HeunSpectralTrees.Phase.panel_bound
#print HeunSpectralTrees.Phase.panel_bound
#print axioms HeunSpectralTrees.Phase.panel_bound

#check HeunSpectralTrees.Phase.tested_full
#print HeunSpectralTrees.Phase.tested_full
#print axioms HeunSpectralTrees.Phase.tested_full

#check HeunSpectralTrees.Phase.tested_half
#print HeunSpectralTrees.Phase.tested_half
#print axioms HeunSpectralTrees.Phase.tested_half

#check HeunSpectralTrees.Phase.phase_table
#print HeunSpectralTrees.Phase.phase_table
#print axioms HeunSpectralTrees.Phase.phase_table

#check HeunSpectralTrees.Spatial.finite_row
#print HeunSpectralTrees.Spatial.finite_row
#print axioms HeunSpectralTrees.Spatial.finite_row

#check HeunSpectralTrees.Spatial.response
#print HeunSpectralTrees.Spatial.response
#print axioms HeunSpectralTrees.Spatial.response

#check HeunSpectralTrees.Spatial.magnitude
#print HeunSpectralTrees.Spatial.magnitude
#print axioms HeunSpectralTrees.Spatial.magnitude

#check HeunSpectralTrees.Spatial.mode
#print HeunSpectralTrees.Spatial.mode
#print axioms HeunSpectralTrees.Spatial.mode

#check HeunSpectralTrees.Spatial.arc_mode
#print HeunSpectralTrees.Spatial.arc_mode
#print axioms HeunSpectralTrees.Spatial.arc_mode

#check HeunSpectralTrees.Spatial.pair_norm
#print HeunSpectralTrees.Spatial.pair_norm
#print axioms HeunSpectralTrees.Spatial.pair_norm

#check HeunSpectralTrees.Spatial.affine
#print HeunSpectralTrees.Spatial.affine
#print axioms HeunSpectralTrees.Spatial.affine

#check HeunSpectralTrees.Spatial.response_sq
#print HeunSpectralTrees.Spatial.response_sq
#print axioms HeunSpectralTrees.Spatial.response_sq

#check HeunSpectralTrees.Spatial.mode_identity
#print HeunSpectralTrees.Spatial.mode_identity
#print axioms HeunSpectralTrees.Spatial.mode_identity

#check HeunSpectralTrees.Spatial.mode_sum
#print HeunSpectralTrees.Spatial.mode_sum
#print axioms HeunSpectralTrees.Spatial.mode_sum

#check HeunSpectralTrees.Spatial.magnitude_nonneg
#print HeunSpectralTrees.Spatial.magnitude_nonneg
#print axioms HeunSpectralTrees.Spatial.magnitude_nonneg

#check HeunSpectralTrees.LowContact.Motion.bend
#print HeunSpectralTrees.LowContact.Motion.bend
#print axioms HeunSpectralTrees.LowContact.Motion.bend

#check HeunSpectralTrees.LowContact.Motion.ratio_bend
#print HeunSpectralTrees.LowContact.Motion.ratio_bend
#print axioms HeunSpectralTrees.LowContact.Motion.ratio_bend

#check HeunSpectralTrees.LowContact.Motion.multiplier_ne
#print HeunSpectralTrees.LowContact.Motion.multiplier_ne
#print axioms HeunSpectralTrees.LowContact.Motion.multiplier_ne

#check HeunSpectralTrees.LowContact.Motion.bend_admissible
#print HeunSpectralTrees.LowContact.Motion.bend_admissible
#print axioms HeunSpectralTrees.LowContact.Motion.bend_admissible

#check HeunSpectralTrees.LowContact.Motion.bend_value
#print HeunSpectralTrees.LowContact.Motion.bend_value
#print axioms HeunSpectralTrees.LowContact.Motion.bend_value

#check HeunSpectralTrees.LowContact.Hull.kernel
#print HeunSpectralTrees.LowContact.Hull.kernel
#print axioms HeunSpectralTrees.LowContact.Hull.kernel

#check HeunSpectralTrees.LowContact.Hull.edge_log
#print HeunSpectralTrees.LowContact.Hull.edge_log
#print axioms HeunSpectralTrees.LowContact.Hull.edge_log

#check HeunSpectralTrees.LowContact.Motion.original_follows
#print HeunSpectralTrees.LowContact.Motion.original_follows
#print axioms HeunSpectralTrees.LowContact.Motion.original_follows

#check HeunSpectralTrees.LowContact.Motion.base_charts
#print HeunSpectralTrees.LowContact.Motion.base_charts
#print axioms HeunSpectralTrees.LowContact.Motion.base_charts

#check HeunSpectralTrees.LowContact.Motion.start_charts
#print HeunSpectralTrees.LowContact.Motion.start_charts
#print axioms HeunSpectralTrees.LowContact.Motion.start_charts

#check HeunSpectralTrees.LowContact.Motion.finish_charts
#print HeunSpectralTrees.LowContact.Motion.finish_charts
#print axioms HeunSpectralTrees.LowContact.Motion.finish_charts

#check HeunSpectralTrees.LowContact.pole
#print HeunSpectralTrees.LowContact.pole
#print axioms HeunSpectralTrees.LowContact.pole

#check HeunSpectralTrees.LowContact.fourth
#print HeunSpectralTrees.LowContact.fourth
#print axioms HeunSpectralTrees.LowContact.fourth

#check HeunSpectralTrees.LowContact.pole_differentiable
#print HeunSpectralTrees.LowContact.pole_differentiable
#print axioms HeunSpectralTrees.LowContact.pole_differentiable

#check HeunSpectralTrees.LowContact.fourth_differentiable
#print HeunSpectralTrees.LowContact.fourth_differentiable
#print axioms HeunSpectralTrees.LowContact.fourth_differentiable

#check HeunSpectralTrees.LowContact.pole_norm
#print HeunSpectralTrees.LowContact.pole_norm
#print axioms HeunSpectralTrees.LowContact.pole_norm

#check HeunSpectralTrees.LowContact.Sector.flux
#print HeunSpectralTrees.LowContact.Sector.flux
#print axioms HeunSpectralTrees.LowContact.Sector.flux

#check HeunSpectralTrees.LowContact.Sector.flux_diff
#print HeunSpectralTrees.LowContact.Sector.flux_diff
#print axioms HeunSpectralTrees.LowContact.Sector.flux_diff

#check HeunSpectralTrees.LowContact.Sector.flux_differentiable
#print HeunSpectralTrees.LowContact.Sector.flux_differentiable
#print axioms HeunSpectralTrees.LowContact.Sector.flux_differentiable

#check HeunSpectralTrees.LowContact.Sector.distinct
#print HeunSpectralTrees.LowContact.Sector.distinct
#print axioms HeunSpectralTrees.LowContact.Sector.distinct

#check HeunSpectralTrees.LowContact.Sector.tip_distances
#print HeunSpectralTrees.LowContact.Sector.tip_distances
#print axioms HeunSpectralTrees.LowContact.Sector.tip_distances

#check HeunSpectralTrees.LowContact.Sector.mass
#print HeunSpectralTrees.LowContact.Sector.mass
#print axioms HeunSpectralTrees.LowContact.Sector.mass

#check HeunSpectralTrees.LowContact.Sector.flux_bound
#print HeunSpectralTrees.LowContact.Sector.flux_bound
#print axioms HeunSpectralTrees.LowContact.Sector.flux_bound

#check HeunSpectralTrees.LowContact.Hull.scaled_edge
#print HeunSpectralTrees.LowContact.Hull.scaled_edge
#print axioms HeunSpectralTrees.LowContact.Hull.scaled_edge

#check HeunSpectralTrees.LowContact.Hull.edge_ground
#print HeunSpectralTrees.LowContact.Hull.edge_ground
#print axioms HeunSpectralTrees.LowContact.Hull.edge_ground

#check HeunSpectralTrees.LowContact.Hull.moving_start
#print HeunSpectralTrees.LowContact.Hull.moving_start
#print axioms HeunSpectralTrees.LowContact.Hull.moving_start

#check HeunSpectralTrees.LowContact.Phase.unequal
#print HeunSpectralTrees.LowContact.Phase.unequal
#print axioms HeunSpectralTrees.LowContact.Phase.unequal

#check HeunSpectralTrees.LowContact.Sector.alignmentYX
#print HeunSpectralTrees.LowContact.Sector.alignmentYX
#print axioms HeunSpectralTrees.LowContact.Sector.alignmentYX

#check HeunSpectralTrees.LowContact.Sector.alignmentXB
#print HeunSpectralTrees.LowContact.Sector.alignmentXB
#print axioms HeunSpectralTrees.LowContact.Sector.alignmentXB

#check HeunSpectralTrees.LowContact.Sector.second_YX
#print HeunSpectralTrees.LowContact.Sector.second_YX
#print axioms HeunSpectralTrees.LowContact.Sector.second_YX

#check HeunSpectralTrees.LowContact.Sector.second_XB
#print HeunSpectralTrees.LowContact.Sector.second_XB
#print axioms HeunSpectralTrees.LowContact.Sector.second_XB

#check HeunSpectralTrees.LowContact.Hull.rim_regular
#print HeunSpectralTrees.LowContact.Hull.rim_regular
#print axioms HeunSpectralTrees.LowContact.Hull.rim_regular

#check HeunSpectralTrees.LowContact.Hull.side_ground
#print HeunSpectralTrees.LowContact.Hull.side_ground
#print axioms HeunSpectralTrees.LowContact.Hull.side_ground

#check HeunSpectralTrees.LowContact.Hull.side_roof
#print HeunSpectralTrees.LowContact.Hull.side_roof
#print axioms HeunSpectralTrees.LowContact.Hull.side_roof

#check HeunSpectralTrees.LowContact.Hull.side_end
#print HeunSpectralTrees.LowContact.Hull.side_end
#print axioms HeunSpectralTrees.LowContact.Hull.side_end

#check HeunSpectralTrees.LowContact.Hull.side_axis
#print HeunSpectralTrees.LowContact.Hull.side_axis
#print axioms HeunSpectralTrees.LowContact.Hull.side_axis

#check HeunSpectralTrees.Geometry.coneExponent
#print HeunSpectralTrees.Geometry.coneExponent
#print axioms HeunSpectralTrees.Geometry.coneExponent

#check HeunSpectralTrees.Geometry.coneExponent_pos
#print HeunSpectralTrees.Geometry.coneExponent_pos
#print axioms HeunSpectralTrees.Geometry.coneExponent_pos

#check HeunSpectralTrees.Geometry.IsShortestRay.tendsto_start
#print HeunSpectralTrees.Geometry.IsShortestRay.tendsto_start
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.tendsto_start

#check HeunSpectralTrees.Geometry.IsShortestRay.ratio_continuous
#print HeunSpectralTrees.Geometry.IsShortestRay.ratio_continuous
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.ratio_continuous

#check HeunSpectralTrees.Geometry.IsShortestRay.ratio_limit
#print HeunSpectralTrees.Geometry.IsShortestRay.ratio_limit
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.ratio_limit

#check HeunSpectralTrees.Geometry.departureScale
#print HeunSpectralTrees.Geometry.departureScale
#print axioms HeunSpectralTrees.Geometry.departureScale

#check HeunSpectralTrees.Geometry.departureScale_pos
#print HeunSpectralTrees.Geometry.departureScale_pos
#print axioms HeunSpectralTrees.Geometry.departureScale_pos

#check HeunSpectralTrees.Geometry.departureScale_pow
#print HeunSpectralTrees.Geometry.departureScale_pow
#print axioms HeunSpectralTrees.Geometry.departureScale_pow

#check HeunSpectralTrees.Geometry.IsShortestRay.scaled_power_limit
#print HeunSpectralTrees.Geometry.IsShortestRay.scaled_power_limit
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.scaled_power_limit

#check HeunSpectralTrees.Geometry.inner_cost_reflection
#print HeunSpectralTrees.Geometry.inner_cost_reflection
#print axioms HeunSpectralTrees.Geometry.inner_cost_reflection

#check HeunSpectralTrees.Geometry.inner_reflection
#print HeunSpectralTrees.Geometry.inner_reflection
#print axioms HeunSpectralTrees.Geometry.inner_reflection

#check HeunSpectralTrees.Geometry.IsGeodesicRay.escape
#print HeunSpectralTrees.Geometry.IsGeodesicRay.escape
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.escape

#check HeunSpectralTrees.Geometry.inner_real
#print HeunSpectralTrees.Geometry.inner_real
#print axioms HeunSpectralTrees.Geometry.inner_real

#check HeunSpectralTrees.Geometry.inner_half_plane
#print HeunSpectralTrees.Geometry.inner_half_plane
#print axioms HeunSpectralTrees.Geometry.inner_half_plane

#check HeunSpectralTrees.Geometry.moving_additive
#print HeunSpectralTrees.Geometry.moving_additive
#print axioms HeunSpectralTrees.Geometry.moving_additive

#check HeunSpectralTrees.Geometry.moving_diagonal
#print HeunSpectralTrees.Geometry.moving_diagonal
#print axioms HeunSpectralTrees.Geometry.moving_diagonal

#check HeunSpectralTrees.Geometry.moving_distance_tendsto
#print HeunSpectralTrees.Geometry.moving_distance_tendsto
#print axioms HeunSpectralTrees.Geometry.moving_distance_tendsto

#check HeunSpectralTrees.Geometry.plane_sharp_samples
#print HeunSpectralTrees.Geometry.plane_sharp_samples
#print axioms HeunSpectralTrees.Geometry.plane_sharp_samples

#check HeunSpectralTrees.Geometry.plane_geodesic_between
#print HeunSpectralTrees.Geometry.plane_geodesic_between
#print axioms HeunSpectralTrees.Geometry.plane_geodesic_between

#check HeunSpectralTrees.Geometry.IsGeodesicSegment
#print HeunSpectralTrees.Geometry.IsGeodesicSegment
#print axioms HeunSpectralTrees.Geometry.IsGeodesicSegment

#check HeunSpectralTrees.Geometry.inner_geodesic_between
#print HeunSpectralTrees.Geometry.inner_geodesic_between
#print axioms HeunSpectralTrees.Geometry.inner_geodesic_between

#check HeunSpectralTrees.Geometry.IsGeodesicRay.local_phase
#print HeunSpectralTrees.Geometry.IsGeodesicRay.local_phase
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.local_phase

#check HeunSpectralTrees.Geometry.IsGeodesicRay.differentiableAt
#print HeunSpectralTrees.Geometry.IsGeodesicRay.differentiableAt
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.differentiableAt

#check HeunSpectralTrees.Geometry.IsGeodesicRay.acceleration
#print HeunSpectralTrees.Geometry.IsGeodesicRay.acceleration
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.acceleration

#check HeunSpectralTrees.Geometry.IsGeodesicRay.constant_phase
#print HeunSpectralTrees.Geometry.IsGeodesicRay.constant_phase
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.constant_phase

#check HeunSpectralTrees.Geometry.IsGeodesicRay.velocity_ne_zero
#print HeunSpectralTrees.Geometry.IsGeodesicRay.velocity_ne_zero
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.velocity_ne_zero

#check HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_deriv
#print HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_deriv
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_deriv

#check HeunSpectralTrees.Geometry.isClosed_shortestRay
#print HeunSpectralTrees.Geometry.isClosed_shortestRay
#print axioms HeunSpectralTrees.Geometry.isClosed_shortestRay

#check HeunSpectralTrees.Geometry.compact_ray_family
#print HeunSpectralTrees.Geometry.compact_ray_family
#print axioms HeunSpectralTrees.Geometry.compact_ray_family

#check HeunSpectralTrees.Geometry.eventually_shortestRay_mem
#print HeunSpectralTrees.Geometry.eventually_shortestRay_mem
#print axioms HeunSpectralTrees.Geometry.eventually_shortestRay_mem

#check HeunSpectralTrees.Geometry.IsShortestRay.height_trial
#print HeunSpectralTrees.Geometry.IsShortestRay.height_trial
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.height_trial

#check HeunSpectralTrees.Geometry.relativeDensity
#print HeunSpectralTrees.Geometry.relativeDensity
#print axioms HeunSpectralTrees.Geometry.relativeDensity

#check HeunSpectralTrees.Geometry.IsShortestRay.relative_speed
#print HeunSpectralTrees.Geometry.IsShortestRay.relative_speed
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.relative_speed

#check HeunSpectralTrees.Geometry.trial_path
#print HeunSpectralTrees.Geometry.trial_path
#print axioms HeunSpectralTrees.Geometry.trial_path

#check HeunSpectralTrees.Periods.compact_pf
#print HeunSpectralTrees.Periods.compact_pf
#print axioms HeunSpectralTrees.Periods.compact_pf

#check HeunSpectralTrees.Periods.endFactor
#print HeunSpectralTrees.Periods.endFactor
#print axioms HeunSpectralTrees.Periods.endFactor

#check HeunSpectralTrees.Periods.endZ
#print HeunSpectralTrees.Periods.endZ
#print axioms HeunSpectralTrees.Periods.endZ

#check HeunSpectralTrees.Periods.endY
#print HeunSpectralTrees.Periods.endY
#print axioms HeunSpectralTrees.Periods.endY

#check HeunSpectralTrees.Periods.endRegular
#print HeunSpectralTrees.Periods.endRegular
#print axioms HeunSpectralTrees.Periods.endRegular

#check HeunSpectralTrees.Periods.endChange
#print HeunSpectralTrees.Periods.endChange
#print axioms HeunSpectralTrees.Periods.endChange

#check HeunSpectralTrees.Periods.endRegion
#print HeunSpectralTrees.Periods.endRegion
#print axioms HeunSpectralTrees.Periods.endRegion

#check HeunSpectralTrees.Periods.eventually_endRegion
#print HeunSpectralTrees.Periods.eventually_endRegion
#print axioms HeunSpectralTrees.Periods.eventually_endRegion

#check HeunSpectralTrees.Periods.endFactor_zero
#print HeunSpectralTrees.Periods.endFactor_zero
#print axioms HeunSpectralTrees.Periods.endFactor_zero

#check HeunSpectralTrees.Periods.endFactor_analytic
#print HeunSpectralTrees.Periods.endFactor_analytic
#print axioms HeunSpectralTrees.Periods.endFactor_analytic

#check HeunSpectralTrees.Periods.end_cover
#print HeunSpectralTrees.Periods.end_cover
#print axioms HeunSpectralTrees.Periods.end_cover

#check HeunSpectralTrees.Periods.endZ_deriv
#print HeunSpectralTrees.Periods.endZ_deriv
#print axioms HeunSpectralTrees.Periods.endZ_deriv

#check HeunSpectralTrees.Periods.end_omega
#print HeunSpectralTrees.Periods.end_omega
#print axioms HeunSpectralTrees.Periods.end_omega

#check HeunSpectralTrees.Periods.end_eta
#print HeunSpectralTrees.Periods.end_eta
#print axioms HeunSpectralTrees.Periods.end_eta

#check HeunSpectralTrees.Periods.pf_analytic
#print HeunSpectralTrees.Periods.pf_analytic
#print axioms HeunSpectralTrees.Periods.pf_analytic

#check HeunSpectralTrees.Periods.pf_off
#print HeunSpectralTrees.Periods.pf_off
#print axioms HeunSpectralTrees.Periods.pf_off

#check HeunSpectralTrees.Periods.solves_of_moments
#print HeunSpectralTrees.Periods.solves_of_moments
#print axioms HeunSpectralTrees.Periods.solves_of_moments

#check HeunSpectralTrees.Periods.weak_limit_solves
#print HeunSpectralTrees.Periods.weak_limit_solves
#print axioms HeunSpectralTrees.Periods.weak_limit_solves

#check HeunSpectralTrees.Periods.weak_limit_quartic
#print HeunSpectralTrees.Periods.weak_limit_quartic
#print axioms HeunSpectralTrees.Periods.weak_limit_quartic

#check HeunSpectralTrees.Periods.varying_limit_solves
#print HeunSpectralTrees.Periods.varying_limit_solves
#print axioms HeunSpectralTrees.Periods.varying_limit_solves

#check HeunSpectralTrees.Periods.exists_admissible_solution
#print HeunSpectralTrees.Periods.exists_admissible_solution
#print axioms HeunSpectralTrees.Periods.exists_admissible_solution

#check HeunSpectralTrees.Periods.uniqueness_of_locus_geometry
#print HeunSpectralTrees.Periods.uniqueness_of_locus_geometry
#print axioms HeunSpectralTrees.Periods.uniqueness_of_locus_geometry

#check HeunSpectralTrees.Periods.collinear_exterior_characterization
#print HeunSpectralTrees.Periods.collinear_exterior_characterization
#print axioms HeunSpectralTrees.Periods.collinear_exterior_characterization

#check HeunSpectralTrees.Periods.slitChart
#print HeunSpectralTrees.Periods.slitChart
#print axioms HeunSpectralTrees.Periods.slitChart

#check HeunSpectralTrees.Periods.slitFactor
#print HeunSpectralTrees.Periods.slitFactor
#print axioms HeunSpectralTrees.Periods.slitFactor

#check HeunSpectralTrees.Periods.slitDensity
#print HeunSpectralTrees.Periods.slitDensity
#print axioms HeunSpectralTrees.Periods.slitDensity

#check HeunSpectralTrees.Periods.slitPeriod
#print HeunSpectralTrees.Periods.slitPeriod
#print axioms HeunSpectralTrees.Periods.slitPeriod

#check HeunSpectralTrees.Periods.slitChart_eventually
#print HeunSpectralTrees.Periods.slitChart_eventually
#print axioms HeunSpectralTrees.Periods.slitChart_eventually

#check HeunSpectralTrees.Periods.slit_step
#print HeunSpectralTrees.Periods.slit_step
#print axioms HeunSpectralTrees.Periods.slit_step

#check HeunSpectralTrees.Periods.slit_factor_regular
#print HeunSpectralTrees.Periods.slit_factor_regular
#print axioms HeunSpectralTrees.Periods.slit_factor_regular

#check HeunSpectralTrees.Periods.tipAction
#print HeunSpectralTrees.Periods.tipAction
#print axioms HeunSpectralTrees.Periods.tipAction

#check HeunSpectralTrees.Periods.tipC
#print HeunSpectralTrees.Periods.tipC
#print axioms HeunSpectralTrees.Periods.tipC

#check HeunSpectralTrees.Periods.tipC_eq
#print HeunSpectralTrees.Periods.tipC_eq
#print axioms HeunSpectralTrees.Periods.tipC_eq

#check HeunSpectralTrees.Periods.tip_change_continuous
#print HeunSpectralTrees.Periods.tip_change_continuous
#print axioms HeunSpectralTrees.Periods.tip_change_continuous

#check HeunSpectralTrees.Periods.tip_derivative
#print HeunSpectralTrees.Periods.tip_derivative
#print axioms HeunSpectralTrees.Periods.tip_derivative

#check HeunSpectralTrees.Periods.local_lift
#print HeunSpectralTrees.Periods.local_lift
#print axioms HeunSpectralTrees.Periods.local_lift

#check HeunSpectralTrees.Periods.spatial_factor
#print HeunSpectralTrees.Periods.spatial_factor
#print axioms HeunSpectralTrees.Periods.spatial_factor

#check HeunSpectralTrees.Periods.departure_factor
#print HeunSpectralTrees.Periods.departure_factor
#print axioms HeunSpectralTrees.Periods.departure_factor

#check HeunSpectralTrees.Periods.tip_segment
#print HeunSpectralTrees.Periods.tip_segment
#print axioms HeunSpectralTrees.Periods.tip_segment

#check HeunSpectralTrees.Operator.no_turn
#print HeunSpectralTrees.Operator.no_turn
#print axioms HeunSpectralTrees.Operator.no_turn

#check HeunSpectralTrees.Operator.turn_bound_of_ratio
#print HeunSpectralTrees.Operator.turn_bound_of_ratio
#print axioms HeunSpectralTrees.Operator.turn_bound_of_ratio

#check HeunSpectralTrees.Operator.turn_bound
#print HeunSpectralTrees.Operator.turn_bound
#print axioms HeunSpectralTrees.Operator.turn_bound

#check HeunSpectralTrees.Energy.metricWeight
#print HeunSpectralTrees.Energy.metricWeight
#print axioms HeunSpectralTrees.Energy.metricWeight

#check HeunSpectralTrees.Energy.metricWeight_of_frame
#print HeunSpectralTrees.Energy.metricWeight_of_frame
#print axioms HeunSpectralTrees.Energy.metricWeight_of_frame

#check HeunSpectralTrees.Energy.frame_gradient
#print HeunSpectralTrees.Energy.frame_gradient
#print axioms HeunSpectralTrees.Energy.frame_gradient

#check HeunSpectralTrees.Energy.local_frame
#print HeunSpectralTrees.Energy.local_frame
#print axioms HeunSpectralTrees.Energy.local_frame

#check HeunSpectralTrees.Selection.auxiliary_high_iff
#print HeunSpectralTrees.Selection.auxiliary_high_iff
#print axioms HeunSpectralTrees.Selection.auxiliary_high_iff

#check HeunSpectralTrees.Selection.inverse_density
#print HeunSpectralTrees.Selection.inverse_density
#print axioms HeunSpectralTrees.Selection.inverse_density

#check HeunSpectralTrees.Selection.MarkedDisk.sheet_bound
#print HeunSpectralTrees.Selection.MarkedDisk.sheet_bound
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet_bound

#check HeunSpectralTrees.Selection.MarkedDisk.sheet_ascent
#print HeunSpectralTrees.Selection.MarkedDisk.sheet_ascent
#print axioms HeunSpectralTrees.Selection.MarkedDisk.sheet_ascent

#check HeunSpectralTrees.Selection.rayPrimitive
#print HeunSpectralTrees.Selection.rayPrimitive
#print axioms HeunSpectralTrees.Selection.rayPrimitive

#check HeunSpectralTrees.Selection.rayPrimitive_start
#print HeunSpectralTrees.Selection.rayPrimitive_start
#print axioms HeunSpectralTrees.Selection.rayPrimitive_start

#check HeunSpectralTrees.Selection.rayPrimitive_end
#print HeunSpectralTrees.Selection.rayPrimitive_end
#print axioms HeunSpectralTrees.Selection.rayPrimitive_end

#check HeunSpectralTrees.Selection.root_log_deriv
#print HeunSpectralTrees.Selection.root_log_deriv
#print axioms HeunSpectralTrees.Selection.root_log_deriv

#check HeunSpectralTrees.Finite.Low.block_17
#print HeunSpectralTrees.Finite.Low.block_17
#print axioms HeunSpectralTrees.Finite.Low.block_17

#check HeunSpectralTrees.Finite.High.Datum.U_cap
#print HeunSpectralTrees.Finite.High.Datum.U_cap
#print axioms HeunSpectralTrees.Finite.High.Datum.U_cap

#check HeunSpectralTrees.Finite.High.Datum.W_cap
#print HeunSpectralTrees.Finite.High.Datum.W_cap
#print axioms HeunSpectralTrees.Finite.High.Datum.W_cap

#check HeunSpectralTrees.Finite.High.Datum.Lstar_cap
#print HeunSpectralTrees.Finite.High.Datum.Lstar_cap
#print axioms HeunSpectralTrees.Finite.High.Datum.Lstar_cap

#check HeunSpectralTrees.Finite.High.basic_nonneg
#print HeunSpectralTrees.Finite.High.basic_nonneg
#print axioms HeunSpectralTrees.Finite.High.basic_nonneg

#check HeunSpectralTrees.Finite.High.basic_cap
#print HeunSpectralTrees.Finite.High.basic_cap
#print axioms HeunSpectralTrees.Finite.High.basic_cap

#check HeunSpectralTrees.Finite.High.error
#print HeunSpectralTrees.Finite.High.error
#print axioms HeunSpectralTrees.Finite.High.error

#check HeunSpectralTrees.Finite.High.close_of_reduction
#print HeunSpectralTrees.Finite.High.close_of_reduction
#print axioms HeunSpectralTrees.Finite.High.close_of_reduction

#check HeunSpectralTrees.Finite.High.high_of_close
#print HeunSpectralTrees.Finite.High.high_of_close
#print axioms HeunSpectralTrees.Finite.High.high_of_close

#check HeunSpectralTrees.Finite.High.Profile.sigma
#print HeunSpectralTrees.Finite.High.Profile.sigma
#print axioms HeunSpectralTrees.Finite.High.Profile.sigma

#check HeunSpectralTrees.Finite.High.Profile.sigma_eq
#print HeunSpectralTrees.Finite.High.Profile.sigma_eq
#print axioms HeunSpectralTrees.Finite.High.Profile.sigma_eq

#check HeunSpectralTrees.Finite.High.Profile.sigma_nonneg
#print HeunSpectralTrees.Finite.High.Profile.sigma_nonneg
#print axioms HeunSpectralTrees.Finite.High.Profile.sigma_nonneg

#check HeunSpectralTrees.Finite.High.work
#print HeunSpectralTrees.Finite.High.work
#print axioms HeunSpectralTrees.Finite.High.work

#check HeunSpectralTrees.Finite.High.mode_deriv
#print HeunSpectralTrees.Finite.High.mode_deriv
#print axioms HeunSpectralTrees.Finite.High.mode_deriv

#check HeunSpectralTrees.Finite.High.mode_size
#print HeunSpectralTrees.Finite.High.mode_size
#print axioms HeunSpectralTrees.Finite.High.mode_size

#check HeunSpectralTrees.Finite.High.mode_work
#print HeunSpectralTrees.Finite.High.mode_work
#print axioms HeunSpectralTrees.Finite.High.mode_work

#check HeunSpectralTrees.Finite.High.gap_ge32
#print HeunSpectralTrees.Finite.High.gap_ge32
#print axioms HeunSpectralTrees.Finite.High.gap_ge32

#check HeunSpectralTrees.Finite.High.Strip.potential
#print HeunSpectralTrees.Finite.High.Strip.potential
#print axioms HeunSpectralTrees.Finite.High.Strip.potential

#check HeunSpectralTrees.Finite.High.Strip.speed
#print HeunSpectralTrees.Finite.High.Strip.speed
#print axioms HeunSpectralTrees.Finite.High.Strip.speed

#check HeunSpectralTrees.Finite.High.Strip.speed_pos
#print HeunSpectralTrees.Finite.High.Strip.speed_pos
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_pos

#check HeunSpectralTrees.Finite.High.Strip.potential_neg
#print HeunSpectralTrees.Finite.High.Strip.potential_neg
#print axioms HeunSpectralTrees.Finite.High.Strip.potential_neg

#check HeunSpectralTrees.Finite.High.Strip.speed_lt
#print HeunSpectralTrees.Finite.High.Strip.speed_lt
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_lt

#check HeunSpectralTrees.Finite.High.Strip.speed_le_exp
#print HeunSpectralTrees.Finite.High.Strip.speed_le_exp
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_le_exp

#check HeunSpectralTrees.Finite.High.Strip.speed_power
#print HeunSpectralTrees.Finite.High.Strip.speed_power
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_power

#check HeunSpectralTrees.Finite.High.Strip.potential_derivative
#print HeunSpectralTrees.Finite.High.Strip.potential_derivative
#print axioms HeunSpectralTrees.Finite.High.Strip.potential_derivative

#check HeunSpectralTrees.Finite.High.Strip.speed_derivative
#print HeunSpectralTrees.Finite.High.Strip.speed_derivative
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_derivative

#check HeunSpectralTrees.Finite.High.Strip.speed_cont
#print HeunSpectralTrees.Finite.High.Strip.speed_cont
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_cont

#check HeunSpectralTrees.Finite.High.Strip.speed_bot
#print HeunSpectralTrees.Finite.High.Strip.speed_bot
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_bot

#check HeunSpectralTrees.Finite.High.virial_bound
#print HeunSpectralTrees.Finite.High.virial_bound
#print axioms HeunSpectralTrees.Finite.High.virial_bound

#check HeunSpectralTrees.Finite.High.virial_integral
#print HeunSpectralTrees.Finite.High.virial_integral
#print axioms HeunSpectralTrees.Finite.High.virial_integral

#check HeunSpectralTrees.Finite.High.Sectors.density
#print HeunSpectralTrees.Finite.High.Sectors.density
#print axioms HeunSpectralTrees.Finite.High.Sectors.density

#check HeunSpectralTrees.Finite.High.Sectors.cumulative
#print HeunSpectralTrees.Finite.High.Sectors.cumulative
#print axioms HeunSpectralTrees.Finite.High.Sectors.cumulative

#check HeunSpectralTrees.Finite.High.Sectors.m
#print HeunSpectralTrees.Finite.High.Sectors.m
#print axioms HeunSpectralTrees.Finite.High.Sectors.m

#check HeunSpectralTrees.Finite.High.Sectors.weight
#print HeunSpectralTrees.Finite.High.Sectors.weight
#print axioms HeunSpectralTrees.Finite.High.Sectors.weight

#check HeunSpectralTrees.Finite.High.Sectors.tail
#print HeunSpectralTrees.Finite.High.Sectors.tail
#print axioms HeunSpectralTrees.Finite.High.Sectors.tail

#check HeunSpectralTrees.Finite.High.Sectors.weightedTail
#print HeunSpectralTrees.Finite.High.Sectors.weightedTail
#print axioms HeunSpectralTrees.Finite.High.Sectors.weightedTail

#check HeunSpectralTrees.Finite.High.Sectors.u_pos
#print HeunSpectralTrees.Finite.High.Sectors.u_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.u_pos

#check HeunSpectralTrees.Finite.High.Sectors.A_cont
#print HeunSpectralTrees.Finite.High.Sectors.A_cont
#print axioms HeunSpectralTrees.Finite.High.Sectors.A_cont

#check HeunSpectralTrees.Finite.High.Sectors.density_pos
#print HeunSpectralTrees.Finite.High.Sectors.density_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.density_pos

#check HeunSpectralTrees.Finite.High.Sectors.density_cont
#print HeunSpectralTrees.Finite.High.Sectors.density_cont
#print axioms HeunSpectralTrees.Finite.High.Sectors.density_cont

#check HeunSpectralTrees.Finite.High.Sectors.density_int
#print HeunSpectralTrees.Finite.High.Sectors.density_int
#print axioms HeunSpectralTrees.Finite.High.Sectors.density_int

#check HeunSpectralTrees.Finite.High.Sectors.m_pos
#print HeunSpectralTrees.Finite.High.Sectors.m_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.m_pos

#check HeunSpectralTrees.Finite.High.Sectors.weight_int
#print HeunSpectralTrees.Finite.High.Sectors.weight_int
#print axioms HeunSpectralTrees.Finite.High.Sectors.weight_int

#check HeunSpectralTrees.Finite.High.Sectors.weight_mass
#print HeunSpectralTrees.Finite.High.Sectors.weight_mass
#print axioms HeunSpectralTrees.Finite.High.Sectors.weight_mass

#check HeunSpectralTrees.Finite.High.Sectors.cumulative_bot
#print HeunSpectralTrees.Finite.High.Sectors.cumulative_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.cumulative_bot

#check HeunSpectralTrees.Finite.High.Sectors.dcumulative
#print HeunSpectralTrees.Finite.High.Sectors.dcumulative
#print axioms HeunSpectralTrees.Finite.High.Sectors.dcumulative

#check HeunSpectralTrees.Finite.High.Sectors.H_below
#print HeunSpectralTrees.Finite.High.Sectors.H_below
#print axioms HeunSpectralTrees.Finite.High.Sectors.H_below

#check HeunSpectralTrees.Finite.High.Sectors.H_below_mass
#print HeunSpectralTrees.Finite.High.Sectors.H_below_mass
#print axioms HeunSpectralTrees.Finite.High.Sectors.H_below_mass

#check HeunSpectralTrees.Finite.High.Sectors.cumulative_lower
#print HeunSpectralTrees.Finite.High.Sectors.cumulative_lower
#print axioms HeunSpectralTrees.Finite.High.Sectors.cumulative_lower

#check HeunSpectralTrees.Finite.High.Sectors.mass_lower
#print HeunSpectralTrees.Finite.High.Sectors.mass_lower
#print axioms HeunSpectralTrees.Finite.High.Sectors.mass_lower

#check HeunSpectralTrees.Finite.High.Sectors.mass_lower_H
#print HeunSpectralTrees.Finite.High.Sectors.mass_lower_H
#print axioms HeunSpectralTrees.Finite.High.Sectors.mass_lower_H

#check HeunSpectralTrees.Phase.major
#print HeunSpectralTrees.Phase.major
#print axioms HeunSpectralTrees.Phase.major

#check HeunSpectralTrees.Phase.major_log
#print HeunSpectralTrees.Phase.major_log
#print axioms HeunSpectralTrees.Phase.major_log

#check HeunSpectralTrees.Phase.exp6
#print HeunSpectralTrees.Phase.exp6
#print axioms HeunSpectralTrees.Phase.exp6

#check HeunSpectralTrees.Phase.exp6_le
#print HeunSpectralTrees.Phase.exp6_le
#print axioms HeunSpectralTrees.Phase.exp6_le

#check HeunSpectralTrees.Phase.capV_order
#print HeunSpectralTrees.Phase.capV_order
#print axioms HeunSpectralTrees.Phase.capV_order

#check HeunSpectralTrees.Phase.capT_major
#print HeunSpectralTrees.Phase.capT_major
#print axioms HeunSpectralTrees.Phase.capT_major

#check HeunSpectralTrees.Spatial.cutoff_table
#print HeunSpectralTrees.Spatial.cutoff_table
#print axioms HeunSpectralTrees.Spatial.cutoff_table

#check HeunSpectralTrees.Spatial.penalty
#print HeunSpectralTrees.Spatial.penalty
#print axioms HeunSpectralTrees.Spatial.penalty

#check HeunSpectralTrees.Spatial.penalty_nonneg
#print HeunSpectralTrees.Spatial.penalty_nonneg
#print axioms HeunSpectralTrees.Spatial.penalty_nonneg

#check HeunSpectralTrees.Spatial.penalty_ne
#print HeunSpectralTrees.Spatial.penalty_ne
#print axioms HeunSpectralTrees.Spatial.penalty_ne

#check HeunSpectralTrees.Spatial.two_tails
#print HeunSpectralTrees.Spatial.two_tails
#print axioms HeunSpectralTrees.Spatial.two_tails

#check HeunSpectralTrees.Spatial.dualTerm
#print HeunSpectralTrees.Spatial.dualTerm
#print axioms HeunSpectralTrees.Spatial.dualTerm

#check HeunSpectralTrees.Spatial.dual_nonneg
#print HeunSpectralTrees.Spatial.dual_nonneg
#print axioms HeunSpectralTrees.Spatial.dual_nonneg

#check HeunSpectralTrees.Spatial.magnitude_sum
#print HeunSpectralTrees.Spatial.magnitude_sum
#print axioms HeunSpectralTrees.Spatial.magnitude_sum

#check HeunSpectralTrees.Spatial.slope_nonpos
#print HeunSpectralTrees.Spatial.slope_nonpos
#print axioms HeunSpectralTrees.Spatial.slope_nonpos

#check HeunSpectralTrees.Spatial.mean_zero
#print HeunSpectralTrees.Spatial.mean_zero
#print axioms HeunSpectralTrees.Spatial.mean_zero

#check HeunSpectralTrees.Spatial.wave_cont
#print HeunSpectralTrees.Spatial.wave_cont
#print axioms HeunSpectralTrees.Spatial.wave_cont

#check HeunSpectralTrees.Spatial.unit_mode_le
#print HeunSpectralTrees.Spatial.unit_mode_le
#print axioms HeunSpectralTrees.Spatial.unit_mode_le

#check HeunSpectralTrees.Spatial.across
#print HeunSpectralTrees.Spatial.across
#print axioms HeunSpectralTrees.Spatial.across

#check HeunSpectralTrees.Spatial.across_cont
#print HeunSpectralTrees.Spatial.across_cont
#print axioms HeunSpectralTrees.Spatial.across_cont

#check HeunSpectralTrees.Spatial.across_eq
#print HeunSpectralTrees.Spatial.across_eq
#print axioms HeunSpectralTrees.Spatial.across_eq

#check HeunSpectralTrees.Spatial.zero_width
#print HeunSpectralTrees.Spatial.zero_width
#print axioms HeunSpectralTrees.Spatial.zero_width

#check HeunSpectralTrees.Spatial.zero_width_bound
#print HeunSpectralTrees.Spatial.zero_width_bound
#print axioms HeunSpectralTrees.Spatial.zero_width_bound

#check HeunSpectralTrees.Spatial.integral_at_one
#print HeunSpectralTrees.Spatial.integral_at_one
#print axioms HeunSpectralTrees.Spatial.integral_at_one

#check HeunSpectralTrees.Spatial.shift_arithmetic
#print HeunSpectralTrees.Spatial.shift_arithmetic
#print axioms HeunSpectralTrees.Spatial.shift_arithmetic

#check HeunSpectralTrees.Spatial.number_cells
#print HeunSpectralTrees.Spatial.number_cells
#print axioms HeunSpectralTrees.Spatial.number_cells

#check HeunSpectralTrees.LowContact.Motion.bend_follows
#print HeunSpectralTrees.LowContact.Motion.bend_follows
#print axioms HeunSpectralTrees.LowContact.Motion.bend_follows

#check HeunSpectralTrees.LowContact.Motion.nearby_arcs
#print HeunSpectralTrees.LowContact.Motion.nearby_arcs
#print axioms HeunSpectralTrees.LowContact.Motion.nearby_arcs

#check HeunSpectralTrees.LowContact.Hull.faces
#print HeunSpectralTrees.LowContact.Hull.faces
#print axioms HeunSpectralTrees.LowContact.Hull.faces

#check HeunSpectralTrees.LowContact.Hull.tilt
#print HeunSpectralTrees.LowContact.Hull.tilt
#print axioms HeunSpectralTrees.LowContact.Hull.tilt

#check HeunSpectralTrees.LowContact.Hull.faces_grid
#print HeunSpectralTrees.LowContact.Hull.faces_grid
#print axioms HeunSpectralTrees.LowContact.Hull.faces_grid

#check HeunSpectralTrees.LowContact.Hull.faces_eq
#print HeunSpectralTrees.LowContact.Hull.faces_eq
#print axioms HeunSpectralTrees.LowContact.Hull.faces_eq

#check HeunSpectralTrees.LowContact.Hull.convex_faces
#print HeunSpectralTrees.LowContact.Hull.convex_faces
#print axioms HeunSpectralTrees.LowContact.Hull.convex_faces

#check HeunSpectralTrees.LowContact.Hull.faces_interior
#print HeunSpectralTrees.LowContact.Hull.faces_interior
#print axioms HeunSpectralTrees.LowContact.Hull.faces_interior

#check HeunSpectralTrees.LowContact.Hull.pull
#print HeunSpectralTrees.LowContact.Hull.pull
#print axioms HeunSpectralTrees.LowContact.Hull.pull

#check HeunSpectralTrees.LowContact.Hull.pole_edge
#print HeunSpectralTrees.LowContact.Hull.pole_edge
#print axioms HeunSpectralTrees.LowContact.Hull.pole_edge

#check HeunSpectralTrees.LowContact.Hull.orientation
#print HeunSpectralTrees.LowContact.Hull.orientation
#print axioms HeunSpectralTrees.LowContact.Hull.orientation

#check HeunSpectralTrees.LowContact.Hull.switch_above
#print HeunSpectralTrees.LowContact.Hull.switch_above
#print axioms HeunSpectralTrees.LowContact.Hull.switch_above

#check HeunSpectralTrees.LowContact.Hull.switch_below
#print HeunSpectralTrees.LowContact.Hull.switch_below
#print axioms HeunSpectralTrees.LowContact.Hull.switch_below

#check HeunSpectralTrees.LowContact.Hull.pole_branch
#print HeunSpectralTrees.LowContact.Hull.pole_branch
#print axioms HeunSpectralTrees.LowContact.Hull.pole_branch

#check HeunSpectralTrees.LowContact.Hull.rim_kernel
#print HeunSpectralTrees.LowContact.Hull.rim_kernel
#print axioms HeunSpectralTrees.LowContact.Hull.rim_kernel

#check HeunSpectralTrees.LowContact.Sector.disjoint_pair
#print HeunSpectralTrees.LowContact.Sector.disjoint_pair
#print axioms HeunSpectralTrees.LowContact.Sector.disjoint_pair

#check HeunSpectralTrees.LowContact.Sector.entry_separate
#print HeunSpectralTrees.LowContact.Sector.entry_separate
#print axioms HeunSpectralTrees.LowContact.Sector.entry_separate

#check HeunSpectralTrees.LowContact.Phase.slit
#print HeunSpectralTrees.LowContact.Phase.slit
#print axioms HeunSpectralTrees.LowContact.Phase.slit

#check HeunSpectralTrees.LowContact.tip_self
#print HeunSpectralTrees.LowContact.tip_self
#print axioms HeunSpectralTrees.LowContact.tip_self

#check HeunSpectralTrees.LowContact.Sector.regular
#print HeunSpectralTrees.LowContact.Sector.regular
#print axioms HeunSpectralTrees.LowContact.Sector.regular

#check HeunSpectralTrees.LowContact.Sector.regular_avoids
#print HeunSpectralTrees.LowContact.Sector.regular_avoids
#print axioms HeunSpectralTrees.LowContact.Sector.regular_avoids

#check HeunSpectralTrees.LowContact.Sector.regular_edge
#print HeunSpectralTrees.LowContact.Sector.regular_edge
#print axioms HeunSpectralTrees.LowContact.Sector.regular_edge

#check HeunSpectralTrees.LowContact.Sector.A_regular
#print HeunSpectralTrees.LowContact.Sector.A_regular
#print axioms HeunSpectralTrees.LowContact.Sector.A_regular

#check HeunSpectralTrees.LowContact.Sector.edge_A
#print HeunSpectralTrees.LowContact.Sector.edge_A
#print axioms HeunSpectralTrees.LowContact.Sector.edge_A

#check HeunSpectralTrees.LowContact.Sector.edge_D
#print HeunSpectralTrees.LowContact.Sector.edge_D
#print axioms HeunSpectralTrees.LowContact.Sector.edge_D

#check HeunSpectralTrees.Geometry.branch_limit
#print HeunSpectralTrees.Geometry.branch_limit
#print axioms HeunSpectralTrees.Geometry.branch_limit

#check HeunSpectralTrees.Geometry.IsShortestRay.departure_coefficient
#print HeunSpectralTrees.Geometry.IsShortestRay.departure_coefficient
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.departure_coefficient

#check HeunSpectralTrees.Geometry.exponent_eq
#print HeunSpectralTrees.Geometry.exponent_eq
#print axioms HeunSpectralTrees.Geometry.exponent_eq

#check HeunSpectralTrees.Geometry.mean_log_derivative
#print HeunSpectralTrees.Geometry.mean_log_derivative
#print axioms HeunSpectralTrees.Geometry.mean_log_derivative

#check HeunSpectralTrees.Geometry.mean_cone_algebra
#print HeunSpectralTrees.Geometry.mean_cone_algebra
#print axioms HeunSpectralTrees.Geometry.mean_cone_algebra

#check HeunSpectralTrees.Geometry.cone_factor
#print HeunSpectralTrees.Geometry.cone_factor
#print axioms HeunSpectralTrees.Geometry.cone_factor

#check HeunSpectralTrees.Geometry.moving_tip_cost
#print HeunSpectralTrees.Geometry.moving_tip_cost
#print axioms HeunSpectralTrees.Geometry.moving_tip_cost

#check HeunSpectralTrees.Geometry.moving_height_tendsto
#print HeunSpectralTrees.Geometry.moving_height_tendsto
#print axioms HeunSpectralTrees.Geometry.moving_height_tendsto

#check HeunSpectralTrees.Geometry.continuousAt_labelled_height
#print HeunSpectralTrees.Geometry.continuousAt_labelled_height
#print axioms HeunSpectralTrees.Geometry.continuousAt_labelled_height

#check HeunSpectralTrees.Geometry.IsGeodesicRay.tendsto_start
#print HeunSpectralTrees.Geometry.IsGeodesicRay.tendsto_start
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.tendsto_start

#check HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_continuous
#print HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_continuous
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_continuous

#check HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_limit
#print HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_limit
#print axioms HeunSpectralTrees.Geometry.IsGeodesicRay.ratio_limit

#check HeunSpectralTrees.Geometry.IsGeodesicSegment.regular
#print HeunSpectralTrees.Geometry.IsGeodesicSegment.regular
#print axioms HeunSpectralTrees.Geometry.IsGeodesicSegment.regular

#check HeunSpectralTrees.Geometry.IsGeodesicSegment.time
#print HeunSpectralTrees.Geometry.IsGeodesicSegment.time
#print axioms HeunSpectralTrees.Geometry.IsGeodesicSegment.time

#check HeunSpectralTrees.Geometry.IsGeodesicSegment.local_line
#print HeunSpectralTrees.Geometry.IsGeodesicSegment.local_line
#print axioms HeunSpectralTrees.Geometry.IsGeodesicSegment.local_line

#check HeunSpectralTrees.Geometry.relative_density_eq
#print HeunSpectralTrees.Geometry.relative_density_eq
#print axioms HeunSpectralTrees.Geometry.relative_density_eq

#check HeunSpectralTrees.Geometry.relative_density_bound
#print HeunSpectralTrees.Geometry.relative_density_bound
#print axioms HeunSpectralTrees.Geometry.relative_density_bound

#check HeunSpectralTrees.Geometry.relative_density_linear
#print HeunSpectralTrees.Geometry.relative_density_linear
#print axioms HeunSpectralTrees.Geometry.relative_density_linear

#check HeunSpectralTrees.Geometry.IsShortestRay.continuous_relative
#print HeunSpectralTrees.Geometry.IsShortestRay.continuous_relative
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.continuous_relative

#check HeunSpectralTrees.Geometry.IsShortestRay.trial_tail
#print HeunSpectralTrees.Geometry.IsShortestRay.trial_tail
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.trial_tail

#check HeunSpectralTrees.Periods.dirichletAverage
#print HeunSpectralTrees.Periods.dirichletAverage
#print axioms HeunSpectralTrees.Periods.dirichletAverage

#check HeunSpectralTrees.Periods.singleton_support
#print HeunSpectralTrees.Periods.singleton_support
#print axioms HeunSpectralTrees.Periods.singleton_support

#check HeunSpectralTrees.Periods.dirichlet_data
#print HeunSpectralTrees.Periods.dirichlet_data
#print axioms HeunSpectralTrees.Periods.dirichlet_data

#check HeunSpectralTrees.Periods.dirichlet_root_data
#print HeunSpectralTrees.Periods.dirichlet_root_data
#print axioms HeunSpectralTrees.Periods.dirichlet_root_data

#check HeunSpectralTrees.Periods.dirichlet_exterior
#print HeunSpectralTrees.Periods.dirichlet_exterior
#print axioms HeunSpectralTrees.Periods.dirichlet_exterior

#check HeunSpectralTrees.Periods.dirichlet_segment
#print HeunSpectralTrees.Periods.dirichlet_segment
#print axioms HeunSpectralTrees.Periods.dirichlet_segment

#check HeunSpectralTrees.Periods.endRegular_continuous
#print HeunSpectralTrees.Periods.endRegular_continuous
#print axioms HeunSpectralTrees.Periods.endRegular_continuous

#check HeunSpectralTrees.Periods.endRegular_eq
#print HeunSpectralTrees.Periods.endRegular_eq
#print axioms HeunSpectralTrees.Periods.endRegular_eq

#check HeunSpectralTrees.Periods.endRegular_derivative
#print HeunSpectralTrees.Periods.endRegular_derivative
#print axioms HeunSpectralTrees.Periods.endRegular_derivative

#check HeunSpectralTrees.Periods.endChange_continuous
#print HeunSpectralTrees.Periods.endChange_continuous
#print axioms HeunSpectralTrees.Periods.endChange_continuous

#check HeunSpectralTrees.Periods.regular_action_chart
#print HeunSpectralTrees.Periods.regular_action_chart
#print axioms HeunSpectralTrees.Periods.regular_action_chart

#check HeunSpectralTrees.Periods.normal_coordinate
#print HeunSpectralTrees.Periods.normal_coordinate
#print axioms HeunSpectralTrees.Periods.normal_coordinate

#check HeunSpectralTrees.Periods.pf_continuation
#print HeunSpectralTrees.Periods.pf_continuation
#print axioms HeunSpectralTrees.Periods.pf_continuation

#check HeunSpectralTrees.Periods.slit_analytic
#print HeunSpectralTrees.Periods.slit_analytic
#print axioms HeunSpectralTrees.Periods.slit_analytic

#check HeunSpectralTrees.Periods.slit_limit
#print HeunSpectralTrees.Periods.slit_limit
#print axioms HeunSpectralTrees.Periods.slit_limit

#check HeunSpectralTrees.Periods.radial_moment
#print HeunSpectralTrees.Periods.radial_moment
#print axioms HeunSpectralTrees.Periods.radial_moment

#check HeunSpectralTrees.Periods.starLaw_moment
#print HeunSpectralTrees.Periods.starLaw_moment
#print axioms HeunSpectralTrees.Periods.starLaw_moment

#check HeunSpectralTrees.Periods.starLaw_solves
#print HeunSpectralTrees.Periods.starLaw_solves
#print axioms HeunSpectralTrees.Periods.starLaw_solves

#check HeunSpectralTrees.Periods.star_from_selection
#print HeunSpectralTrees.Periods.star_from_selection
#print axioms HeunSpectralTrees.Periods.star_from_selection

#check HeunSpectralTrees.Periods.tip_action_exists
#print HeunSpectralTrees.Periods.tip_action_exists
#print axioms HeunSpectralTrees.Periods.tip_action_exists

#check HeunSpectralTrees.Planar.transverse_ratio
#print HeunSpectralTrees.Planar.transverse_ratio
#print axioms HeunSpectralTrees.Planar.transverse_ratio

#check HeunSpectralTrees.Planar.compare_third
#print HeunSpectralTrees.Planar.compare_third
#print axioms HeunSpectralTrees.Planar.compare_third

#check HeunSpectralTrees.Operator.inner_penalty_at
#print HeunSpectralTrees.Operator.inner_penalty_at
#print axioms HeunSpectralTrees.Operator.inner_penalty_at

#check HeunSpectralTrees.Operator.inner_penalty
#print HeunSpectralTrees.Operator.inner_penalty
#print axioms HeunSpectralTrees.Operator.inner_penalty

#check HeunSpectralTrees.Operator.ray_avoids_bounded_at
#print HeunSpectralTrees.Operator.ray_avoids_bounded_at
#print axioms HeunSpectralTrees.Operator.ray_avoids_bounded_at

#check HeunSpectralTrees.Operator.ray_avoids_bounded
#print HeunSpectralTrees.Operator.ray_avoids_bounded
#print axioms HeunSpectralTrees.Operator.ray_avoids_bounded

#check HeunSpectralTrees.Operator.exterior_radius
#print HeunSpectralTrees.Operator.exterior_radius
#print axioms HeunSpectralTrees.Operator.exterior_radius

#check HeunSpectralTrees.Energy.local_banks
#print HeunSpectralTrees.Energy.local_banks
#print axioms HeunSpectralTrees.Energy.local_banks

#check HeunSpectralTrees.Energy.ray_coordinate
#print HeunSpectralTrees.Energy.ray_coordinate
#print axioms HeunSpectralTrees.Energy.ray_coordinate

#check HeunSpectralTrees.Operator.rootsBounded
#print HeunSpectralTrees.Operator.rootsBounded
#print axioms HeunSpectralTrees.Operator.rootsBounded

#check HeunSpectralTrees.Operator.rootsBounded.no_root
#print HeunSpectralTrees.Operator.rootsBounded.no_root
#print axioms HeunSpectralTrees.Operator.rootsBounded.no_root

#check HeunSpectralTrees.Operator.rootsBounded.eval_bound
#print HeunSpectralTrees.Operator.rootsBounded.eval_bound
#print axioms HeunSpectralTrees.Operator.rootsBounded.eval_bound

#check HeunSpectralTrees.Operator.rootsBounded.ratio_bound
#print HeunSpectralTrees.Operator.rootsBounded.ratio_bound
#print axioms HeunSpectralTrees.Operator.rootsBounded.ratio_bound

#check HeunSpectralTrees.Operator.outerThreshold
#print HeunSpectralTrees.Operator.outerThreshold
#print axioms HeunSpectralTrees.Operator.outerThreshold

#check HeunSpectralTrees.Operator.rootsBounded.ratio
#print HeunSpectralTrees.Operator.rootsBounded.ratio
#print axioms HeunSpectralTrees.Operator.rootsBounded.ratio

#check HeunSpectralTrees.Selection.rootLift_separation
#print HeunSpectralTrees.Selection.rootLift_separation
#print axioms HeunSpectralTrees.Selection.rootLift_separation

#check HeunSpectralTrees.Selection.MarkedDisk.calibrated_lifts
#print HeunSpectralTrees.Selection.MarkedDisk.calibrated_lifts
#print axioms HeunSpectralTrees.Selection.MarkedDisk.calibrated_lifts

#check HeunSpectralTrees.Selection.local_auxiliary_ascent
#print HeunSpectralTrees.Selection.local_auxiliary_ascent
#print axioms HeunSpectralTrees.Selection.local_auxiliary_ascent

#check HeunSpectralTrees.Selection.moving_ascent_pair
#print HeunSpectralTrees.Selection.moving_ascent_pair
#print axioms HeunSpectralTrees.Selection.moving_ascent_pair

#check HeunSpectralTrees.Selection.rank_root_off_ray
#print HeunSpectralTrees.Selection.rank_root_off_ray
#print axioms HeunSpectralTrees.Selection.rank_root_off_ray

#check HeunSpectralTrees.Selection.rayPrimitive_deriv
#print HeunSpectralTrees.Selection.rayPrimitive_deriv
#print axioms HeunSpectralTrees.Selection.rayPrimitive_deriv

#check HeunSpectralTrees.Selection.rayMoment_variation
#print HeunSpectralTrees.Selection.rayMoment_variation
#print axioms HeunSpectralTrees.Selection.rayMoment_variation

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_b
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_b
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_b

#check HeunSpectralTrees.Finite.High.Dynamics.measurable_Lstar
#print HeunSpectralTrees.Finite.High.Dynamics.measurable_Lstar
#print axioms HeunSpectralTrees.Finite.High.Dynamics.measurable_Lstar

#check HeunSpectralTrees.Finite.High.basic_measurable
#print HeunSpectralTrees.Finite.High.basic_measurable
#print axioms HeunSpectralTrees.Finite.High.basic_measurable

#check HeunSpectralTrees.Finite.High.basic_local
#print HeunSpectralTrees.Finite.High.basic_local
#print axioms HeunSpectralTrees.Finite.High.basic_local

#check HeunSpectralTrees.Finite.High.Sectors.convolution
#print HeunSpectralTrees.Finite.High.Sectors.convolution
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution

#check HeunSpectralTrees.Finite.High.Sectors.weight_pos
#print HeunSpectralTrees.Finite.High.Sectors.weight_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.weight_pos

#check HeunSpectralTrees.Finite.High.Sectors.weight_cont
#print HeunSpectralTrees.Finite.High.Sectors.weight_cont
#print axioms HeunSpectralTrees.Finite.High.Sectors.weight_cont

#check HeunSpectralTrees.Finite.High.Sectors.tail_ge
#print HeunSpectralTrees.Finite.High.Sectors.tail_ge
#print axioms HeunSpectralTrees.Finite.High.Sectors.tail_ge

#check HeunSpectralTrees.Finite.High.Sectors.tail_le
#print HeunSpectralTrees.Finite.High.Sectors.tail_le
#print axioms HeunSpectralTrees.Finite.High.Sectors.tail_le

#check HeunSpectralTrees.Finite.High.Sectors.weighted_bounds
#print HeunSpectralTrees.Finite.High.Sectors.weighted_bounds
#print axioms HeunSpectralTrees.Finite.High.Sectors.weighted_bounds

#check HeunSpectralTrees.Finite.High.Sectors.conv_integrable
#print HeunSpectralTrees.Finite.High.Sectors.conv_integrable
#print axioms HeunSpectralTrees.Finite.High.Sectors.conv_integrable

#check HeunSpectralTrees.Finite.High.Sectors.convolution_eq
#print HeunSpectralTrees.Finite.High.Sectors.convolution_eq
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution_eq

#check HeunSpectralTrees.Finite.High.Sectors.convolution_bound
#print HeunSpectralTrees.Finite.High.Sectors.convolution_bound
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution_bound

#check HeunSpectralTrees.Finite.High.Strip.arclength
#print HeunSpectralTrees.Finite.High.Strip.arclength
#print axioms HeunSpectralTrees.Finite.High.Strip.arclength

#check HeunSpectralTrees.Finite.High.Strip.speed_integrable
#print HeunSpectralTrees.Finite.High.Strip.speed_integrable
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_integrable

#check HeunSpectralTrees.Finite.High.Strip.arclength_bot
#print HeunSpectralTrees.Finite.High.Strip.arclength_bot
#print axioms HeunSpectralTrees.Finite.High.Strip.arclength_bot

#check HeunSpectralTrees.Finite.High.Strip.darclength
#print HeunSpectralTrees.Finite.High.Strip.darclength
#print axioms HeunSpectralTrees.Finite.High.Strip.darclength

#check HeunSpectralTrees.Finite.High.Strip.speed_le_length
#print HeunSpectralTrees.Finite.High.Strip.speed_le_length
#print axioms HeunSpectralTrees.Finite.High.Strip.speed_le_length

#check HeunSpectralTrees.Finite.High.Strip.arclength_pos
#print HeunSpectralTrees.Finite.High.Strip.arclength_pos
#print axioms HeunSpectralTrees.Finite.High.Strip.arclength_pos

#check HeunSpectralTrees.Finite.High.Strip.arclength_top
#print HeunSpectralTrees.Finite.High.Strip.arclength_top
#print axioms HeunSpectralTrees.Finite.High.Strip.arclength_top

#check HeunSpectralTrees.Finite.High.Strip.logLength
#print HeunSpectralTrees.Finite.High.Strip.logLength
#print axioms HeunSpectralTrees.Finite.High.Strip.logLength

#check HeunSpectralTrees.Finite.High.Strip.dlogLength
#print HeunSpectralTrees.Finite.High.Strip.dlogLength
#print axioms HeunSpectralTrees.Finite.High.Strip.dlogLength

#check HeunSpectralTrees.Finite.High.Strip.stripMap
#print HeunSpectralTrees.Finite.High.Strip.stripMap
#print axioms HeunSpectralTrees.Finite.High.Strip.stripMap

#check HeunSpectralTrees.Finite.High.LogData
#print HeunSpectralTrees.Finite.High.LogData
#print axioms HeunSpectralTrees.Finite.High.LogData

#check HeunSpectralTrees.Finite.High.LogData.upper
#print HeunSpectralTrees.Finite.High.LogData.upper
#print axioms HeunSpectralTrees.Finite.High.LogData.upper

#check HeunSpectralTrees.Finite.High.Levels
#print HeunSpectralTrees.Finite.High.Levels
#print axioms HeunSpectralTrees.Finite.High.Levels

#check HeunSpectralTrees.Finite.High.Levels.anti
#print HeunSpectralTrees.Finite.High.Levels.anti
#print axioms HeunSpectralTrees.Finite.High.Levels.anti

#check HeunSpectralTrees.Finite.High.Levels.area_pos
#print HeunSpectralTrees.Finite.High.Levels.area_pos
#print axioms HeunSpectralTrees.Finite.High.Levels.area_pos

#check HeunSpectralTrees.Finite.High.Levels.area_le
#print HeunSpectralTrees.Finite.High.Levels.area_le
#print axioms HeunSpectralTrees.Finite.High.Levels.area_le

#check HeunSpectralTrees.Finite.High.Levels.measurable_A
#print HeunSpectralTrees.Finite.High.Levels.measurable_A
#print axioms HeunSpectralTrees.Finite.High.Levels.measurable_A

#check HeunSpectralTrees.Finite.High.Levels.measurable_E
#print HeunSpectralTrees.Finite.High.Levels.measurable_E
#print axioms HeunSpectralTrees.Finite.High.Levels.measurable_E

#check HeunSpectralTrees.Finite.High.Levels.total
#print HeunSpectralTrees.Finite.High.Levels.total
#print axioms HeunSpectralTrees.Finite.High.Levels.total

#check HeunSpectralTrees.Finite.Low.table_four
#print HeunSpectralTrees.Finite.Low.table_four
#print axioms HeunSpectralTrees.Finite.Low.table_four

#check HeunSpectralTrees.Phase.Cells.lo
#print HeunSpectralTrees.Phase.Cells.lo
#print axioms HeunSpectralTrees.Phase.Cells.lo

#check HeunSpectralTrees.Phase.Cells.hi
#print HeunSpectralTrees.Phase.Cells.hi
#print axioms HeunSpectralTrees.Phase.Cells.hi

#check HeunSpectralTrees.Phase.Cells.sing
#print HeunSpectralTrees.Phase.Cells.sing
#print axioms HeunSpectralTrees.Phase.Cells.sing

#check HeunSpectralTrees.Phase.Cells.left
#print HeunSpectralTrees.Phase.Cells.left
#print axioms HeunSpectralTrees.Phase.Cells.left

#check HeunSpectralTrees.Phase.Cells.right
#print HeunSpectralTrees.Phase.Cells.right
#print axioms HeunSpectralTrees.Phase.Cells.right

#check HeunSpectralTrees.Phase.Cells.S
#print HeunSpectralTrees.Phase.Cells.S
#print axioms HeunSpectralTrees.Phase.Cells.S

#check HeunSpectralTrees.Phase.Cells.InCell
#print HeunSpectralTrees.Phase.Cells.InCell
#print axioms HeunSpectralTrees.Phase.Cells.InCell

#check HeunSpectralTrees.Phase.Cells.covered
#print HeunSpectralTrees.Phase.Cells.covered
#print axioms HeunSpectralTrees.Phase.Cells.covered

#check HeunSpectralTrees.Phase.Cells.ordered
#print HeunSpectralTrees.Phase.Cells.ordered
#print axioms HeunSpectralTrees.Phase.Cells.ordered

#check HeunSpectralTrees.Phase.Cells.single
#print HeunSpectralTrees.Phase.Cells.single
#print axioms HeunSpectralTrees.Phase.Cells.single

#check HeunSpectralTrees.Phase.Cells.Cap
#print HeunSpectralTrees.Phase.Cells.Cap
#print axioms HeunSpectralTrees.Phase.Cells.Cap

#check HeunSpectralTrees.Phase.Cells.cap_one
#print HeunSpectralTrees.Phase.Cells.cap_one
#print axioms HeunSpectralTrees.Phase.Cells.cap_one

#check HeunSpectralTrees.Phase.Cells.cap_cell
#print HeunSpectralTrees.Phase.Cells.cap_cell
#print axioms HeunSpectralTrees.Phase.Cells.cap_cell

#check HeunSpectralTrees.Spatial.uniform_disk
#print HeunSpectralTrees.Spatial.uniform_disk
#print axioms HeunSpectralTrees.Spatial.uniform_disk

#check HeunSpectralTrees.Spatial.zero_width_closed
#print HeunSpectralTrees.Spatial.zero_width_closed
#print axioms HeunSpectralTrees.Spatial.zero_width_closed

#check HeunSpectralTrees.Spatial.symmetric_error
#print HeunSpectralTrees.Spatial.symmetric_error
#print axioms HeunSpectralTrees.Spatial.symmetric_error

#check HeunSpectralTrees.Spatial.splitValue
#print HeunSpectralTrees.Spatial.splitValue
#print axioms HeunSpectralTrees.Spatial.splitValue

#check HeunSpectralTrees.Spatial.split_error
#print HeunSpectralTrees.Spatial.split_error
#print axioms HeunSpectralTrees.Spatial.split_error

#check HeunSpectralTrees.Spatial.wave_phasor
#print HeunSpectralTrees.Spatial.wave_phasor
#print axioms HeunSpectralTrees.Spatial.wave_phasor

#check HeunSpectralTrees.Spatial.wave_re
#print HeunSpectralTrees.Spatial.wave_re
#print axioms HeunSpectralTrees.Spatial.wave_re

#check HeunSpectralTrees.Spatial.wave_im
#print HeunSpectralTrees.Spatial.wave_im
#print axioms HeunSpectralTrees.Spatial.wave_im

#check HeunSpectralTrees.Spatial.wave_re_neg
#print HeunSpectralTrees.Spatial.wave_re_neg
#print axioms HeunSpectralTrees.Spatial.wave_re_neg

#check HeunSpectralTrees.Spatial.wave_im_neg
#print HeunSpectralTrees.Spatial.wave_im_neg
#print axioms HeunSpectralTrees.Spatial.wave_im_neg

#check HeunSpectralTrees.Spatial.double_cos
#print HeunSpectralTrees.Spatial.double_cos
#print axioms HeunSpectralTrees.Spatial.double_cos

#check HeunSpectralTrees.Spatial.response_sq_unit
#print HeunSpectralTrees.Spatial.response_sq_unit
#print axioms HeunSpectralTrees.Spatial.response_sq_unit

#check HeunSpectralTrees.Spatial.cross
#print HeunSpectralTrees.Spatial.cross
#print axioms HeunSpectralTrees.Spatial.cross

#check HeunSpectralTrees.Spatial.cross_eq
#print HeunSpectralTrees.Spatial.cross_eq
#print axioms HeunSpectralTrees.Spatial.cross_eq

#check HeunSpectralTrees.Spatial.mode_cross
#print HeunSpectralTrees.Spatial.mode_cross
#print axioms HeunSpectralTrees.Spatial.mode_cross

#check HeunSpectralTrees.Spatial.action
#print HeunSpectralTrees.Spatial.action
#print axioms HeunSpectralTrees.Spatial.action

#check HeunSpectralTrees.Spatial.fourierEnergy
#print HeunSpectralTrees.Spatial.fourierEnergy
#print axioms HeunSpectralTrees.Spatial.fourierEnergy

#check HeunSpectralTrees.Spatial.energy_nonneg
#print HeunSpectralTrees.Spatial.energy_nonneg
#print axioms HeunSpectralTrees.Spatial.energy_nonneg

#check HeunSpectralTrees.Spatial.action_norm
#print HeunSpectralTrees.Spatial.action_norm
#print axioms HeunSpectralTrees.Spatial.action_norm

#check HeunSpectralTrees.Spatial.partial_bound
#print HeunSpectralTrees.Spatial.partial_bound
#print axioms HeunSpectralTrees.Spatial.partial_bound

#check HeunSpectralTrees.Spatial.action_summable
#print HeunSpectralTrees.Spatial.action_summable
#print axioms HeunSpectralTrees.Spatial.action_summable

#check HeunSpectralTrees.Spatial.action_bound
#print HeunSpectralTrees.Spatial.action_bound
#print axioms HeunSpectralTrees.Spatial.action_bound

#check HeunSpectralTrees.Spatial.Choice
#print HeunSpectralTrees.Spatial.Choice
#print axioms HeunSpectralTrees.Spatial.Choice

#check HeunSpectralTrees.Spatial.Choice.factor
#print HeunSpectralTrees.Spatial.Choice.factor
#print axioms HeunSpectralTrees.Spatial.Choice.factor

#check HeunSpectralTrees.Spatial.Choice.amount
#print HeunSpectralTrees.Spatial.Choice.amount
#print axioms HeunSpectralTrees.Spatial.Choice.amount

#check HeunSpectralTrees.Spatial.Choice.amount_eq
#print HeunSpectralTrees.Spatial.Choice.amount_eq
#print axioms HeunSpectralTrees.Spatial.Choice.amount_eq

#check HeunSpectralTrees.Spatial.Choice.amount_weight
#print HeunSpectralTrees.Spatial.Choice.amount_weight
#print axioms HeunSpectralTrees.Spatial.Choice.amount_weight

#check HeunSpectralTrees.Spatial.Choice.amount_nonneg
#print HeunSpectralTrees.Spatial.Choice.amount_nonneg
#print axioms HeunSpectralTrees.Spatial.Choice.amount_nonneg

#check HeunSpectralTrees.Spatial.Choice.amount_cap
#print HeunSpectralTrees.Spatial.Choice.amount_cap
#print axioms HeunSpectralTrees.Spatial.Choice.amount_cap

#check HeunSpectralTrees.Spatial.Choice.amount_small
#print HeunSpectralTrees.Spatial.Choice.amount_small
#print axioms HeunSpectralTrees.Spatial.Choice.amount_small

#check HeunSpectralTrees.Spatial.Choice.amount_cont
#print HeunSpectralTrees.Spatial.Choice.amount_cont
#print axioms HeunSpectralTrees.Spatial.Choice.amount_cont

#check HeunSpectralTrees.Spatial.Choice.loss
#print HeunSpectralTrees.Spatial.Choice.loss
#print axioms HeunSpectralTrees.Spatial.Choice.loss

#check HeunSpectralTrees.Spatial.Choice.loss_nonneg
#print HeunSpectralTrees.Spatial.Choice.loss_nonneg
#print axioms HeunSpectralTrees.Spatial.Choice.loss_nonneg

#check HeunSpectralTrees.Spatial.Choice.loss_bound
#print HeunSpectralTrees.Spatial.Choice.loss_bound
#print axioms HeunSpectralTrees.Spatial.Choice.loss_bound

#check HeunSpectralTrees.Spatial.lossCost
#print HeunSpectralTrees.Spatial.lossCost
#print axioms HeunSpectralTrees.Spatial.lossCost

#check HeunSpectralTrees.Spatial.lossCost_nonneg
#print HeunSpectralTrees.Spatial.lossCost_nonneg
#print axioms HeunSpectralTrees.Spatial.lossCost_nonneg

#check HeunSpectralTrees.Spatial.lossCost_shift
#print HeunSpectralTrees.Spatial.lossCost_shift
#print axioms HeunSpectralTrees.Spatial.lossCost_shift

#check HeunSpectralTrees.Spatial.shift_bound
#print HeunSpectralTrees.Spatial.shift_bound
#print axioms HeunSpectralTrees.Spatial.shift_bound

#check HeunSpectralTrees.LowContact.Hull.vanishing_edge
#print HeunSpectralTrees.LowContact.Hull.vanishing_edge
#print axioms HeunSpectralTrees.LowContact.Hull.vanishing_edge

#check HeunSpectralTrees.LowContact.Hull.distant
#print HeunSpectralTrees.LowContact.Hull.distant
#print axioms HeunSpectralTrees.LowContact.Hull.distant

#check HeunSpectralTrees.LowContact.Hull.end_zero
#print HeunSpectralTrees.LowContact.Hull.end_zero
#print axioms HeunSpectralTrees.LowContact.Hull.end_zero

#check HeunSpectralTrees.LowContact.Hull.ground_inside
#print HeunSpectralTrees.LowContact.Hull.ground_inside
#print axioms HeunSpectralTrees.LowContact.Hull.ground_inside

#check HeunSpectralTrees.LowContact.Hull.axis_inside
#print HeunSpectralTrees.LowContact.Hull.axis_inside
#print axioms HeunSpectralTrees.LowContact.Hull.axis_inside

#check HeunSpectralTrees.LowContact.Hull.cut_contour
#print HeunSpectralTrees.LowContact.Hull.cut_contour
#print axioms HeunSpectralTrees.LowContact.Hull.cut_contour

#check HeunSpectralTrees.LowContact.Hull.Chart
#print HeunSpectralTrees.LowContact.Hull.Chart
#print axioms HeunSpectralTrees.LowContact.Hull.Chart

#check HeunSpectralTrees.LowContact.Hull.chart_residue
#print HeunSpectralTrees.LowContact.Hull.chart_residue
#print axioms HeunSpectralTrees.LowContact.Hull.chart_residue

#check HeunSpectralTrees.LowContact.Hull.chart_away
#print HeunSpectralTrees.LowContact.Hull.chart_away
#print axioms HeunSpectralTrees.LowContact.Hull.chart_away

#check HeunSpectralTrees.LowContact.Hull.chart_end
#print HeunSpectralTrees.LowContact.Hull.chart_end
#print axioms HeunSpectralTrees.LowContact.Hull.chart_end

#check HeunSpectralTrees.LowContact.lower_log
#print HeunSpectralTrees.LowContact.lower_log
#print axioms HeunSpectralTrees.LowContact.lower_log

#check HeunSpectralTrees.LowContact.lower_pole
#print HeunSpectralTrees.LowContact.lower_pole
#print axioms HeunSpectralTrees.LowContact.lower_pole

#check HeunSpectralTrees.LowContact.Motion.Broken.Track
#print HeunSpectralTrees.LowContact.Motion.Broken.Track
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Track

#check HeunSpectralTrees.LowContact.Motion.Broken.Follows
#print HeunSpectralTrees.LowContact.Motion.Broken.Follows
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Follows

#check HeunSpectralTrees.LowContact.Motion.Broken.Track.enlarge
#print HeunSpectralTrees.LowContact.Motion.Broken.Track.enlarge
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Track.enlarge

#check HeunSpectralTrees.LowContact.Motion.Broken.Track.integrable
#print HeunSpectralTrees.LowContact.Motion.Broken.Track.integrable
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Track.integrable

#check HeunSpectralTrees.LowContact.Motion.Broken.Track.increment
#print HeunSpectralTrees.LowContact.Motion.Broken.Track.increment
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Track.increment

#check HeunSpectralTrees.LowContact.clockwise_quarter
#print HeunSpectralTrees.LowContact.clockwise_quarter
#print axioms HeunSpectralTrees.LowContact.clockwise_quarter

#check HeunSpectralTrees.LowContact.counterclockwise_half
#print HeunSpectralTrees.LowContact.counterclockwise_half
#print axioms HeunSpectralTrees.LowContact.counterclockwise_half

#check HeunSpectralTrees.LowContact.acute_turn
#print HeunSpectralTrees.LowContact.acute_turn
#print axioms HeunSpectralTrees.LowContact.acute_turn

#check HeunSpectralTrees.LowContact.Sector.relations
#print HeunSpectralTrees.LowContact.Sector.relations
#print axioms HeunSpectralTrees.LowContact.Sector.relations

#check HeunSpectralTrees.LowContact.Sector.exchange_relations
#print HeunSpectralTrees.LowContact.Sector.exchange_relations
#print axioms HeunSpectralTrees.LowContact.Sector.exchange_relations

#check HeunSpectralTrees.LowContact.Motion.star_transport
#print HeunSpectralTrees.LowContact.Motion.star_transport
#print axioms HeunSpectralTrees.LowContact.Motion.star_transport

#check HeunSpectralTrees.LowContact.Motion.fixed_homotopy
#print HeunSpectralTrees.LowContact.Motion.fixed_homotopy
#print axioms HeunSpectralTrees.LowContact.Motion.fixed_homotopy

#check HeunSpectralTrees.LowContact.Phase.smooth_ratio
#print HeunSpectralTrees.LowContact.Phase.smooth_ratio
#print axioms HeunSpectralTrees.LowContact.Phase.smooth_ratio

#check HeunSpectralTrees.LowContact.Sector.periodB
#print HeunSpectralTrees.LowContact.Sector.periodB
#print axioms HeunSpectralTrees.LowContact.Sector.periodB

#check HeunSpectralTrees.LowContact.Sector.regular_B
#print HeunSpectralTrees.LowContact.Sector.regular_B
#print axioms HeunSpectralTrees.LowContact.Sector.regular_B

#check HeunSpectralTrees.LowContact.Sector.edge_B
#print HeunSpectralTrees.LowContact.Sector.edge_B
#print axioms HeunSpectralTrees.LowContact.Sector.edge_B

#check HeunSpectralTrees.LowContact.Sector.radial_difference
#print HeunSpectralTrees.LowContact.Sector.radial_difference
#print axioms HeunSpectralTrees.LowContact.Sector.radial_difference

#check HeunSpectralTrees.LowContact.Sector.strict_radial
#print HeunSpectralTrees.LowContact.Sector.strict_radial
#print axioms HeunSpectralTrees.LowContact.Sector.strict_radial

#check HeunSpectralTrees.Geometry.model_ratio_pow
#print HeunSpectralTrees.Geometry.model_ratio_pow
#print axioms HeunSpectralTrees.Geometry.model_ratio_pow

#check HeunSpectralTrees.Geometry.model_deriv_algebra
#print HeunSpectralTrees.Geometry.model_deriv_algebra
#print axioms HeunSpectralTrees.Geometry.model_deriv_algebra

#check HeunSpectralTrees.Geometry.model_power
#print HeunSpectralTrees.Geometry.model_power
#print axioms HeunSpectralTrees.Geometry.model_power

#check HeunSpectralTrees.Geometry.continuous_eval_labels
#print HeunSpectralTrees.Geometry.continuous_eval_labels
#print axioms HeunSpectralTrees.Geometry.continuous_eval_labels

#check HeunSpectralTrees.Geometry.deriv_eval_labels
#print HeunSpectralTrees.Geometry.deriv_eval_labels
#print axioms HeunSpectralTrees.Geometry.deriv_eval_labels

#check HeunSpectralTrees.Geometry.continuous_deriv_labels
#print HeunSpectralTrees.Geometry.continuous_deriv_labels
#print axioms HeunSpectralTrees.Geometry.continuous_deriv_labels

#check HeunSpectralTrees.Geometry.departureSlope
#print HeunSpectralTrees.Geometry.departureSlope
#print axioms HeunSpectralTrees.Geometry.departureSlope

#check HeunSpectralTrees.Geometry.departureSlope_self
#print HeunSpectralTrees.Geometry.departureSlope_self
#print axioms HeunSpectralTrees.Geometry.departureSlope_self

#check HeunSpectralTrees.Geometry.departureSlope_continuousAt
#print HeunSpectralTrees.Geometry.departureSlope_continuousAt
#print axioms HeunSpectralTrees.Geometry.departureSlope_continuousAt

#check HeunSpectralTrees.Geometry.IsShortestRay.ratio_deriv_closed
#print HeunSpectralTrees.Geometry.IsShortestRay.ratio_deriv_closed
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.ratio_deriv_closed

#check HeunSpectralTrees.Geometry.IsShortestRay.ratio_bound
#print HeunSpectralTrees.Geometry.IsShortestRay.ratio_bound
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.ratio_bound

#check HeunSpectralTrees.Geometry.Marked
#print HeunSpectralTrees.Geometry.Marked
#print axioms HeunSpectralTrees.Geometry.Marked

#check HeunSpectralTrees.Geometry.analytic_eval_marked
#print HeunSpectralTrees.Geometry.analytic_eval_marked
#print axioms HeunSpectralTrees.Geometry.analytic_eval_marked

#check HeunSpectralTrees.Geometry.analytic_tip_shift
#print HeunSpectralTrees.Geometry.analytic_tip_shift
#print axioms HeunSpectralTrees.Geometry.analytic_tip_shift

#check HeunSpectralTrees.Geometry.tipCoordinate
#print HeunSpectralTrees.Geometry.tipCoordinate
#print axioms HeunSpectralTrees.Geometry.tipCoordinate

#check HeunSpectralTrees.Geometry.analytic_tipCoordinate
#print HeunSpectralTrees.Geometry.analytic_tipCoordinate
#print axioms HeunSpectralTrees.Geometry.analytic_tipCoordinate

#check HeunSpectralTrees.Geometry.joint_tip_coordinate
#print HeunSpectralTrees.Geometry.joint_tip_coordinate
#print axioms HeunSpectralTrees.Geometry.joint_tip_coordinate

#check HeunSpectralTrees.Geometry.moving_ray_height
#print HeunSpectralTrees.Geometry.moving_ray_height
#print axioms HeunSpectralTrees.Geometry.moving_ray_height

#check HeunSpectralTrees.Geometry.isShortestRay_of_moving
#print HeunSpectralTrees.Geometry.isShortestRay_of_moving
#print axioms HeunSpectralTrees.Geometry.isShortestRay_of_moving

#check HeunSpectralTrees.Geometry.scaledPosition
#print HeunSpectralTrees.Geometry.scaledPosition
#print axioms HeunSpectralTrees.Geometry.scaledPosition

#check HeunSpectralTrees.Geometry.scaledVelocity
#print HeunSpectralTrees.Geometry.scaledVelocity
#print axioms HeunSpectralTrees.Geometry.scaledVelocity

#check HeunSpectralTrees.Geometry.IsShortestRay.scaled_equation
#print HeunSpectralTrees.Geometry.IsShortestRay.scaled_equation
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.scaled_equation

#check HeunSpectralTrees.Geometry.IsShortestRay.scaled_velocity_limit
#print HeunSpectralTrees.Geometry.IsShortestRay.scaled_velocity_limit
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.scaled_velocity_limit

#check HeunSpectralTrees.Geometry.departureScale_zero
#print HeunSpectralTrees.Geometry.departureScale_zero
#print axioms HeunSpectralTrees.Geometry.departureScale_zero

#check HeunSpectralTrees.Geometry.continuous_polynomial_slope
#print HeunSpectralTrees.Geometry.continuous_polynomial_slope
#print axioms HeunSpectralTrees.Geometry.continuous_polynomial_slope

#check HeunSpectralTrees.Geometry.velocitySlope
#print HeunSpectralTrees.Geometry.velocitySlope
#print axioms HeunSpectralTrees.Geometry.velocitySlope

#check HeunSpectralTrees.Geometry.velocitySlope_self
#print HeunSpectralTrees.Geometry.velocitySlope_self
#print axioms HeunSpectralTrees.Geometry.velocitySlope_self

#check HeunSpectralTrees.Geometry.IsGeodesicSegment.agree_near
#print HeunSpectralTrees.Geometry.IsGeodesicSegment.agree_near
#print axioms HeunSpectralTrees.Geometry.IsGeodesicSegment.agree_near

#check HeunSpectralTrees.Geometry.IsGeodesicSegment.eq_end_of_meeting
#print HeunSpectralTrees.Geometry.IsGeodesicSegment.eq_end_of_meeting
#print axioms HeunSpectralTrees.Geometry.IsGeodesicSegment.eq_end_of_meeting

#check HeunSpectralTrees.Geometry.inner_segment_nonreal
#print HeunSpectralTrees.Geometry.inner_segment_nonreal
#print axioms HeunSpectralTrees.Geometry.inner_segment_nonreal

#check HeunSpectralTrees.Geometry.simple_density_bound
#print HeunSpectralTrees.Geometry.simple_density_bound
#print axioms HeunSpectralTrees.Geometry.simple_density_bound

#check HeunSpectralTrees.Geometry.integral_power_tail
#print HeunSpectralTrees.Geometry.integral_power_tail
#print axioms HeunSpectralTrees.Geometry.integral_power_tail

#check HeunSpectralTrees.Geometry.IsShortestRay.trial_segment
#print HeunSpectralTrees.Geometry.IsShortestRay.trial_segment
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.trial_segment

#check HeunSpectralTrees.Periods.endAction
#print HeunSpectralTrees.Periods.endAction
#print axioms HeunSpectralTrees.Periods.endAction

#check HeunSpectralTrees.Periods.endC
#print HeunSpectralTrees.Periods.endC
#print axioms HeunSpectralTrees.Periods.endC

#check HeunSpectralTrees.Periods.end_derivative
#print HeunSpectralTrees.Periods.end_derivative
#print axioms HeunSpectralTrees.Periods.end_derivative

#check HeunSpectralTrees.Periods.end_analytic
#print HeunSpectralTrees.Periods.end_analytic
#print axioms HeunSpectralTrees.Periods.end_analytic

#check HeunSpectralTrees.Periods.edgeCurve
#print HeunSpectralTrees.Periods.edgeCurve
#print axioms HeunSpectralTrees.Periods.edgeCurve

#check HeunSpectralTrees.Periods.imaginary_mem_ball
#print HeunSpectralTrees.Periods.imaginary_mem_ball
#print axioms HeunSpectralTrees.Periods.imaginary_mem_ball

#check HeunSpectralTrees.Periods.jump_measure
#print HeunSpectralTrees.Periods.jump_measure
#print axioms HeunSpectralTrees.Periods.jump_measure

#check HeunSpectralTrees.Periods.line_branches
#print HeunSpectralTrees.Periods.line_branches
#print axioms HeunSpectralTrees.Periods.line_branches

#check HeunSpectralTrees.Periods.average_level_null
#print HeunSpectralTrees.Periods.average_level_null
#print axioms HeunSpectralTrees.Periods.average_level_null

#check HeunSpectralTrees.Periods.average_projection_absolute
#print HeunSpectralTrees.Periods.average_projection_absolute
#print axioms HeunSpectralTrees.Periods.average_projection_absolute

#check HeunSpectralTrees.Periods.transverse
#print HeunSpectralTrees.Periods.transverse
#print axioms HeunSpectralTrees.Periods.transverse

#check HeunSpectralTrees.Periods.transverse_zero
#print HeunSpectralTrees.Periods.transverse_zero
#print axioms HeunSpectralTrees.Periods.transverse_zero

#check HeunSpectralTrees.Periods.transverse_parallel
#print HeunSpectralTrees.Periods.transverse_parallel
#print axioms HeunSpectralTrees.Periods.transverse_parallel

#check HeunSpectralTrees.Periods.affine_marks
#print HeunSpectralTrees.Periods.affine_marks
#print axioms HeunSpectralTrees.Periods.affine_marks

#check HeunSpectralTrees.Periods.start_decay
#print HeunSpectralTrees.Periods.start_decay
#print axioms HeunSpectralTrees.Periods.start_decay

#check HeunSpectralTrees.Periods.ray_moment_at_tip_integrable
#print HeunSpectralTrees.Periods.ray_moment_at_tip_integrable
#print axioms HeunSpectralTrees.Periods.ray_moment_at_tip_integrable

#check HeunSpectralTrees.Periods.slitZ
#print HeunSpectralTrees.Periods.slitZ
#print axioms HeunSpectralTrees.Periods.slitZ

#check HeunSpectralTrees.Periods.slitY
#print HeunSpectralTrees.Periods.slitY
#print axioms HeunSpectralTrees.Periods.slitY

#check HeunSpectralTrees.Periods.slit_inv_ne
#print HeunSpectralTrees.Periods.slit_inv_ne
#print axioms HeunSpectralTrees.Periods.slit_inv_ne

#check HeunSpectralTrees.Periods.slit_cover
#print HeunSpectralTrees.Periods.slit_cover
#print axioms HeunSpectralTrees.Periods.slit_cover

#check HeunSpectralTrees.Periods.slit_path_derivative
#print HeunSpectralTrees.Periods.slit_path_derivative
#print axioms HeunSpectralTrees.Periods.slit_path_derivative

#check HeunSpectralTrees.Periods.slit_pullback
#print HeunSpectralTrees.Periods.slit_pullback
#print axioms HeunSpectralTrees.Periods.slit_pullback

#check HeunSpectralTrees.Periods.slitBranch
#print HeunSpectralTrees.Periods.slitBranch
#print axioms HeunSpectralTrees.Periods.slitBranch

#check HeunSpectralTrees.Periods.slitRegular
#print HeunSpectralTrees.Periods.slitRegular
#print axioms HeunSpectralTrees.Periods.slitRegular

#check HeunSpectralTrees.Periods.slitChange
#print HeunSpectralTrees.Periods.slitChange
#print axioms HeunSpectralTrees.Periods.slitChange

#check HeunSpectralTrees.Periods.slitBranch_zero
#print HeunSpectralTrees.Periods.slitBranch_zero
#print axioms HeunSpectralTrees.Periods.slitBranch_zero

#check HeunSpectralTrees.Periods.slitBranch_analytic
#print HeunSpectralTrees.Periods.slitBranch_analytic
#print axioms HeunSpectralTrees.Periods.slitBranch_analytic

#check HeunSpectralTrees.Periods.slitRegular_eq
#print HeunSpectralTrees.Periods.slitRegular_eq
#print axioms HeunSpectralTrees.Periods.slitRegular_eq

#check HeunSpectralTrees.Periods.slitRegular_derivative
#print HeunSpectralTrees.Periods.slitRegular_derivative
#print axioms HeunSpectralTrees.Periods.slitRegular_derivative

#check HeunSpectralTrees.Periods.slit_half_plane
#print HeunSpectralTrees.Periods.slit_half_plane
#print axioms HeunSpectralTrees.Periods.slit_half_plane

#check HeunSpectralTrees.Periods.slit_side
#print HeunSpectralTrees.Periods.slit_side
#print axioms HeunSpectralTrees.Periods.slit_side

#check HeunSpectralTrees.Periods.slit_half_convex
#print HeunSpectralTrees.Periods.slit_half_convex
#print axioms HeunSpectralTrees.Periods.slit_half_convex

#check HeunSpectralTrees.Planar.IsSide
#print HeunSpectralTrees.Planar.IsSide
#print axioms HeunSpectralTrees.Planar.IsSide

#check HeunSpectralTrees.Planar.OnHalf
#print HeunSpectralTrees.Planar.OnHalf
#print axioms HeunSpectralTrees.Planar.OnHalf

#check HeunSpectralTrees.Planar.RegularCorner
#print HeunSpectralTrees.Planar.RegularCorner
#print axioms HeunSpectralTrees.Planar.RegularCorner

#check HeunSpectralTrees.Planar.OnHalf.equal
#print HeunSpectralTrees.Planar.OnHalf.equal
#print axioms HeunSpectralTrees.Planar.OnHalf.equal

#check HeunSpectralTrees.Planar.RegularCorner.outgoing
#print HeunSpectralTrees.Planar.RegularCorner.outgoing
#print axioms HeunSpectralTrees.Planar.RegularCorner.outgoing

#check HeunSpectralTrees.Planar.RegularCorner.side_test
#print HeunSpectralTrees.Planar.RegularCorner.side_test
#print axioms HeunSpectralTrees.Planar.RegularCorner.side_test

#check HeunSpectralTrees.Planar.restricted_push_mass
#print HeunSpectralTrees.Planar.restricted_push_mass
#print axioms HeunSpectralTrees.Planar.restricted_push_mass

#check HeunSpectralTrees.Operator.uniform_branch
#print HeunSpectralTrees.Operator.uniform_branch
#print axioms HeunSpectralTrees.Operator.uniform_branch

#check HeunSpectralTrees.Selection.auxiliaryPotential_diff
#print HeunSpectralTrees.Selection.auxiliaryPotential_diff
#print axioms HeunSpectralTrees.Selection.auxiliaryPotential_diff

#check HeunSpectralTrees.Selection.auxiliary_ascent
#print HeunSpectralTrees.Selection.auxiliary_ascent
#print axioms HeunSpectralTrees.Selection.auxiliary_ascent

#check HeunSpectralTrees.Selection.rayCombination
#print HeunSpectralTrees.Selection.rayCombination
#print axioms HeunSpectralTrees.Selection.rayCombination

#check HeunSpectralTrees.Selection.rayCombination_deriv
#print HeunSpectralTrees.Selection.rayCombination_deriv
#print axioms HeunSpectralTrees.Selection.rayCombination_deriv

#check HeunSpectralTrees.Selection.rayCombination_variation
#print HeunSpectralTrees.Selection.rayCombination_variation
#print axioms HeunSpectralTrees.Selection.rayCombination_variation

#check HeunSpectralTrees.Selection.variation_zero_deriv
#print HeunSpectralTrees.Selection.variation_zero_deriv
#print axioms HeunSpectralTrees.Selection.variation_zero_deriv

#check HeunSpectralTrees.Selection.parameterPartial
#print HeunSpectralTrees.Selection.parameterPartial
#print axioms HeunSpectralTrees.Selection.parameterPartial

#check HeunSpectralTrees.Selection.verticalPartial
#print HeunSpectralTrees.Selection.verticalPartial
#print axioms HeunSpectralTrees.Selection.verticalPartial

#check HeunSpectralTrees.Selection.marked_line
#print HeunSpectralTrees.Selection.marked_line
#print axioms HeunSpectralTrees.Selection.marked_line

#check HeunSpectralTrees.Selection.parameter_partial
#print HeunSpectralTrees.Selection.parameter_partial
#print axioms HeunSpectralTrees.Selection.parameter_partial

#check HeunSpectralTrees.Selection.vertical_partial
#print HeunSpectralTrees.Selection.vertical_partial
#print axioms HeunSpectralTrees.Selection.vertical_partial

#check HeunSpectralTrees.Selection.mixed_partial
#print HeunSpectralTrees.Selection.mixed_partial
#print axioms HeunSpectralTrees.Selection.mixed_partial

#check HeunSpectralTrees.Finite.High.Levels.reduce
#print HeunSpectralTrees.Finite.High.Levels.reduce
#print axioms HeunSpectralTrees.Finite.High.Levels.reduce

#check HeunSpectralTrees.Finite.High.Levels.gap
#print HeunSpectralTrees.Finite.High.Levels.gap
#print axioms HeunSpectralTrees.Finite.High.Levels.gap

#check HeunSpectralTrees.Finite.High.close_of_levels
#print HeunSpectralTrees.Finite.High.close_of_levels
#print axioms HeunSpectralTrees.Finite.High.close_of_levels

#check HeunSpectralTrees.Finite.High.Strip.chi
#print HeunSpectralTrees.Finite.High.Strip.chi
#print axioms HeunSpectralTrees.Finite.High.Strip.chi

#check HeunSpectralTrees.Finite.High.Strip.radial
#print HeunSpectralTrees.Finite.High.Strip.radial
#print axioms HeunSpectralTrees.Finite.High.Strip.radial

#check HeunSpectralTrees.Finite.High.Strip.radial_pos
#print HeunSpectralTrees.Finite.High.Strip.radial_pos
#print axioms HeunSpectralTrees.Finite.High.Strip.radial_pos

#check HeunSpectralTrees.Finite.High.Strip.radial_lt
#print HeunSpectralTrees.Finite.High.Strip.radial_lt
#print axioms HeunSpectralTrees.Finite.High.Strip.radial_lt

#check HeunSpectralTrees.Finite.High.Strip.length_chi
#print HeunSpectralTrees.Finite.High.Strip.length_chi
#print axioms HeunSpectralTrees.Finite.High.Strip.length_chi

#check HeunSpectralTrees.Finite.High.Strip.radial_le
#print HeunSpectralTrees.Finite.High.Strip.radial_le
#print axioms HeunSpectralTrees.Finite.High.Strip.radial_le

#check HeunSpectralTrees.Finite.High.Strip.radial_bot
#print HeunSpectralTrees.Finite.High.Strip.radial_bot
#print axioms HeunSpectralTrees.Finite.High.Strip.radial_bot

#check HeunSpectralTrees.Finite.High.Strip.dchi
#print HeunSpectralTrees.Finite.High.Strip.dchi
#print axioms HeunSpectralTrees.Finite.High.Strip.dchi

#check HeunSpectralTrees.Finite.High.Strip.dradial
#print HeunSpectralTrees.Finite.High.Strip.dradial
#print axioms HeunSpectralTrees.Finite.High.Strip.dradial

#check HeunSpectralTrees.Finite.High.Modes.area
#print HeunSpectralTrees.Finite.High.Modes.area
#print axioms HeunSpectralTrees.Finite.High.Modes.area

#check HeunSpectralTrees.Finite.High.Modes.variation
#print HeunSpectralTrees.Finite.High.Modes.variation
#print axioms HeunSpectralTrees.Finite.High.Modes.variation

#check HeunSpectralTrees.Finite.High.Modes.variation_nonneg
#print HeunSpectralTrees.Finite.High.Modes.variation_nonneg
#print axioms HeunSpectralTrees.Finite.High.Modes.variation_nonneg

#check HeunSpectralTrees.Finite.High.Modes.area_cost
#print HeunSpectralTrees.Finite.High.Modes.area_cost
#print axioms HeunSpectralTrees.Finite.High.Modes.area_cost

#check HeunSpectralTrees.Finite.High.Modes.mode_sq
#print HeunSpectralTrees.Finite.High.Modes.mode_sq
#print axioms HeunSpectralTrees.Finite.High.Modes.mode_sq

#check HeunSpectralTrees.Finite.High.Modes.weight
#print HeunSpectralTrees.Finite.High.Modes.weight
#print axioms HeunSpectralTrees.Finite.High.Modes.weight

#check HeunSpectralTrees.Finite.High.Modes.dual
#print HeunSpectralTrees.Finite.High.Modes.dual
#print axioms HeunSpectralTrees.Finite.High.Modes.dual

#check HeunSpectralTrees.Finite.High.Modes.weight_nonneg
#print HeunSpectralTrees.Finite.High.Modes.weight_nonneg
#print axioms HeunSpectralTrees.Finite.High.Modes.weight_nonneg

#check HeunSpectralTrees.Finite.High.Modes.dual_nonneg
#print HeunSpectralTrees.Finite.High.Modes.dual_nonneg
#print axioms HeunSpectralTrees.Finite.High.Modes.dual_nonneg

#check HeunSpectralTrees.Finite.High.Modes.reflection
#print HeunSpectralTrees.Finite.High.Modes.reflection
#print axioms HeunSpectralTrees.Finite.High.Modes.reflection

#check HeunSpectralTrees.Finite.High.Modes.first_pair
#print HeunSpectralTrees.Finite.High.Modes.first_pair
#print axioms HeunSpectralTrees.Finite.High.Modes.first_pair

#check HeunSpectralTrees.Finite.High.Strip.Scale
#print HeunSpectralTrees.Finite.High.Strip.Scale
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale

#check HeunSpectralTrees.Finite.High.Strip.Scale.coordinate
#print HeunSpectralTrees.Finite.High.Strip.Scale.coordinate
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.coordinate

#check HeunSpectralTrees.Finite.High.Strip.Scale.derivative
#print HeunSpectralTrees.Finite.High.Strip.Scale.derivative
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.derivative

#check HeunSpectralTrees.Finite.High.Strip.Scale.increasing
#print HeunSpectralTrees.Finite.High.Strip.Scale.increasing
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.increasing

#check HeunSpectralTrees.Finite.High.Strip.Scale.excess
#print HeunSpectralTrees.Finite.High.Strip.Scale.excess
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.excess

#check HeunSpectralTrees.Finite.High.Strip.Scale.cap_pos
#print HeunSpectralTrees.Finite.High.Strip.Scale.cap_pos
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.cap_pos

#check HeunSpectralTrees.Finite.High.Strip.Scale.top
#print HeunSpectralTrees.Finite.High.Strip.Scale.top
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.top

#check HeunSpectralTrees.Finite.High.Strip.Scale.bot
#print HeunSpectralTrees.Finite.High.Strip.Scale.bot
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.bot

#check HeunSpectralTrees.Finite.High.Strip.Scale.iso
#print HeunSpectralTrees.Finite.High.Strip.Scale.iso
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.iso

#check HeunSpectralTrees.Finite.High.Strip.Scale.inverse
#print HeunSpectralTrees.Finite.High.Strip.Scale.inverse
#print axioms HeunSpectralTrees.Finite.High.Strip.Scale.inverse

#check HeunSpectralTrees.Finite.High.Strip.core
#print HeunSpectralTrees.Finite.High.Strip.core
#print axioms HeunSpectralTrees.Finite.High.Strip.core

#check HeunSpectralTrees.Finite.High.Strip.D
#print HeunSpectralTrees.Finite.High.Strip.D
#print axioms HeunSpectralTrees.Finite.High.Strip.D

#check HeunSpectralTrees.Finite.High.Strip.U
#print HeunSpectralTrees.Finite.High.Strip.U
#print axioms HeunSpectralTrees.Finite.High.Strip.U

#check HeunSpectralTrees.Finite.High.Strip.D_real
#print HeunSpectralTrees.Finite.High.Strip.D_real
#print axioms HeunSpectralTrees.Finite.High.Strip.D_real

#check HeunSpectralTrees.Finite.High.Strip.U_real
#print HeunSpectralTrees.Finite.High.Strip.U_real
#print axioms HeunSpectralTrees.Finite.High.Strip.U_real

#check HeunSpectralTrees.Finite.High.Strip.D_ne
#print HeunSpectralTrees.Finite.High.Strip.D_ne
#print axioms HeunSpectralTrees.Finite.High.Strip.D_ne

#check HeunSpectralTrees.Finite.High.Strip.core_im
#print HeunSpectralTrees.Finite.High.Strip.core_im
#print axioms HeunSpectralTrees.Finite.High.Strip.core_im

#check HeunSpectralTrees.Finite.High.Strip.core_nonnegative
#print HeunSpectralTrees.Finite.High.Strip.core_nonnegative
#print axioms HeunSpectralTrees.Finite.High.Strip.core_nonnegative

#check HeunSpectralTrees.Finite.High.Strip.core_interior
#print HeunSpectralTrees.Finite.High.Strip.core_interior
#print axioms HeunSpectralTrees.Finite.High.Strip.core_interior

#check HeunSpectralTrees.Finite.High.Strip.D_regular
#print HeunSpectralTrees.Finite.High.Strip.D_regular
#print axioms HeunSpectralTrees.Finite.High.Strip.D_regular

#check HeunSpectralTrees.Finite.High.Strip.core_left
#print HeunSpectralTrees.Finite.High.Strip.core_left
#print axioms HeunSpectralTrees.Finite.High.Strip.core_left

#check HeunSpectralTrees.Finite.High.Strip.log_right
#print HeunSpectralTrees.Finite.High.Strip.log_right
#print axioms HeunSpectralTrees.Finite.High.Strip.log_right

#check HeunSpectralTrees.Finite.High.Strip.D_right
#print HeunSpectralTrees.Finite.High.Strip.D_right
#print axioms HeunSpectralTrees.Finite.High.Strip.D_right

#check HeunSpectralTrees.Finite.High.Levels.area_identity
#print HeunSpectralTrees.Finite.High.Levels.area_identity
#print axioms HeunSpectralTrees.Finite.High.Levels.area_identity

#check HeunSpectralTrees.Finite.High.Levels.loss_integral
#print HeunSpectralTrees.Finite.High.Levels.loss_integral
#print axioms HeunSpectralTrees.Finite.High.Levels.loss_integral

#check HeunSpectralTrees.Finite.High.Levels.loss_bound
#print HeunSpectralTrees.Finite.High.Levels.loss_bound
#print axioms HeunSpectralTrees.Finite.High.Levels.loss_bound

#check HeunSpectralTrees.Finite.Low.audit_pass
#print HeunSpectralTrees.Finite.Low.audit_pass
#print axioms HeunSpectralTrees.Finite.Low.audit_pass

#check HeunSpectralTrees.Finite.Low.low_finite
#print HeunSpectralTrees.Finite.Low.low_finite
#print axioms HeunSpectralTrees.Finite.Low.low_finite

#check HeunSpectralTrees.Phase.dtail
#print HeunSpectralTrees.Phase.dtail
#print axioms HeunSpectralTrees.Phase.dtail

#check HeunSpectralTrees.Phase.tail_log
#print HeunSpectralTrees.Phase.tail_log
#print axioms HeunSpectralTrees.Phase.tail_log

#check HeunSpectralTrees.Phase.tail_A
#print HeunSpectralTrees.Phase.tail_A
#print axioms HeunSpectralTrees.Phase.tail_A

#check HeunSpectralTrees.Phase.tail_ratio
#print HeunSpectralTrees.Phase.tail_ratio
#print axioms HeunSpectralTrees.Phase.tail_ratio

#check HeunSpectralTrees.Phase.tail_cap
#print HeunSpectralTrees.Phase.tail_cap
#print axioms HeunSpectralTrees.Phase.tail_cap

#check HeunSpectralTrees.Phase.weighted_cap
#print HeunSpectralTrees.Phase.weighted_cap
#print axioms HeunSpectralTrees.Phase.weighted_cap

#check HeunSpectralTrees.Phase.Cells.Limit
#print HeunSpectralTrees.Phase.Cells.Limit
#print axioms HeunSpectralTrees.Phase.Cells.Limit

#check HeunSpectralTrees.Phase.Cells.Certified
#print HeunSpectralTrees.Phase.Cells.Certified
#print axioms HeunSpectralTrees.Phase.Cells.Certified

#check HeunSpectralTrees.Phase.Cells.mass
#print HeunSpectralTrees.Phase.Cells.mass
#print axioms HeunSpectralTrees.Phase.Cells.mass

#check HeunSpectralTrees.Phase.Cells.bound
#print HeunSpectralTrees.Phase.Cells.bound
#print axioms HeunSpectralTrees.Phase.Cells.bound

#check HeunSpectralTrees.Phase.Cells.limit_real
#print HeunSpectralTrees.Phase.Cells.limit_real
#print axioms HeunSpectralTrees.Phase.Cells.limit_real

#check HeunSpectralTrees.Phase.Cells.mass_cell
#print HeunSpectralTrees.Phase.Cells.mass_cell
#print axioms HeunSpectralTrees.Phase.Cells.mass_cell

#check HeunSpectralTrees.Phase.Cells.dual_cell
#print HeunSpectralTrees.Phase.Cells.dual_cell
#print axioms HeunSpectralTrees.Phase.Cells.dual_cell

#check HeunSpectralTrees.LowRadial.Arm.constant_moment
#print HeunSpectralTrees.LowRadial.Arm.constant_moment
#print axioms HeunSpectralTrees.LowRadial.Arm.constant_moment

#check HeunSpectralTrees.LowRadial.lifted_contacts
#print HeunSpectralTrees.LowRadial.lifted_contacts
#print axioms HeunSpectralTrees.LowRadial.lifted_contacts

#check HeunSpectralTrees.Spatial.modePair_le
#print HeunSpectralTrees.Spatial.modePair_le
#print axioms HeunSpectralTrees.Spatial.modePair_le

#check HeunSpectralTrees.Spatial.cross_sum
#print HeunSpectralTrees.Spatial.cross_sum
#print axioms HeunSpectralTrees.Spatial.cross_sum

#check HeunSpectralTrees.Spatial.diffEnergy
#print HeunSpectralTrees.Spatial.diffEnergy
#print axioms HeunSpectralTrees.Spatial.diffEnergy

#check HeunSpectralTrees.Spatial.diff_symm
#print HeunSpectralTrees.Spatial.diff_symm
#print axioms HeunSpectralTrees.Spatial.diff_symm

#check HeunSpectralTrees.Spatial.diff_bound
#print HeunSpectralTrees.Spatial.diff_bound
#print axioms HeunSpectralTrees.Spatial.diff_bound

#check HeunSpectralTrees.Spatial.kernel_integral
#print HeunSpectralTrees.Spatial.kernel_integral
#print axioms HeunSpectralTrees.Spatial.kernel_integral

#check HeunSpectralTrees.Spatial.double_integral
#print HeunSpectralTrees.Spatial.double_integral
#print axioms HeunSpectralTrees.Spatial.double_integral

#check HeunSpectralTrees.Spatial.tail_of_deriv
#print HeunSpectralTrees.Spatial.tail_of_deriv
#print axioms HeunSpectralTrees.Spatial.tail_of_deriv

#check HeunSpectralTrees.Spatial.Choice.factor_bounded
#print HeunSpectralTrees.Spatial.Choice.factor_bounded
#print axioms HeunSpectralTrees.Spatial.Choice.factor_bounded

#check HeunSpectralTrees.Spatial.Choice.factor_tail
#print HeunSpectralTrees.Spatial.Choice.factor_tail
#print axioms HeunSpectralTrees.Spatial.Choice.factor_tail

#check HeunSpectralTrees.Spatial.Choice.factor_mixture
#print HeunSpectralTrees.Spatial.Choice.factor_mixture
#print axioms HeunSpectralTrees.Spatial.Choice.factor_mixture

#check HeunSpectralTrees.Spatial.representing
#print HeunSpectralTrees.Spatial.representing
#print axioms HeunSpectralTrees.Spatial.representing

#check HeunSpectralTrees.Spatial.representing_energy
#print HeunSpectralTrees.Spatial.representing_energy
#print axioms HeunSpectralTrees.Spatial.representing_energy

#check HeunSpectralTrees.Spatial.representing_action
#print HeunSpectralTrees.Spatial.representing_action
#print axioms HeunSpectralTrees.Spatial.representing_action

#check HeunSpectralTrees.Spatial.exact_norm
#print HeunSpectralTrees.Spatial.exact_norm
#print axioms HeunSpectralTrees.Spatial.exact_norm

#check HeunSpectralTrees.LowContact.Sector.entrance_lower
#print HeunSpectralTrees.LowContact.Sector.entrance_lower
#print axioms HeunSpectralTrees.LowContact.Sector.entrance_lower

#check HeunSpectralTrees.LowContact.Sector.entry_relations
#print HeunSpectralTrees.LowContact.Sector.entry_relations
#print axioms HeunSpectralTrees.LowContact.Sector.entry_relations

#check HeunSpectralTrees.LowContact.Motion.Broken.inside_unit
#print HeunSpectralTrees.LowContact.Motion.Broken.inside_unit
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.inside_unit

#check HeunSpectralTrees.LowContact.Motion.Broken.reparametrize
#print HeunSpectralTrees.LowContact.Motion.Broken.reparametrize
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.reparametrize

#check HeunSpectralTrees.LowContact.Hull.bottom
#print HeunSpectralTrees.LowContact.Hull.bottom
#print axioms HeunSpectralTrees.LowContact.Hull.bottom

#check HeunSpectralTrees.LowContact.Hull.roof
#print HeunSpectralTrees.LowContact.Hull.roof
#print axioms HeunSpectralTrees.LowContact.Hull.roof

#check HeunSpectralTrees.LowContact.Hull.flux
#print HeunSpectralTrees.LowContact.Hull.flux
#print axioms HeunSpectralTrees.LowContact.Hull.flux

#check HeunSpectralTrees.LowContact.Hull.flux_limit
#print HeunSpectralTrees.LowContact.Hull.flux_limit
#print axioms HeunSpectralTrees.LowContact.Hull.flux_limit

#check HeunSpectralTrees.LowContact.Hull.flux_pole
#print HeunSpectralTrees.LowContact.Hull.flux_pole
#print axioms HeunSpectralTrees.LowContact.Hull.flux_pole

#check HeunSpectralTrees.LowContact.Hull.flux_away
#print HeunSpectralTrees.LowContact.Hull.flux_away
#print axioms HeunSpectralTrees.LowContact.Hull.flux_away

#check HeunSpectralTrees.LowContact.Hull.bottom_eq
#print HeunSpectralTrees.LowContact.Hull.bottom_eq
#print axioms HeunSpectralTrees.LowContact.Hull.bottom_eq

#check HeunSpectralTrees.LowContact.Hull.roof_eq
#print HeunSpectralTrees.LowContact.Hull.roof_eq
#print axioms HeunSpectralTrees.LowContact.Hull.roof_eq

#check HeunSpectralTrees.LowContact.Hull.axis_eq
#print HeunSpectralTrees.LowContact.Hull.axis_eq
#print axioms HeunSpectralTrees.LowContact.Hull.axis_eq

#check HeunSpectralTrees.LowContact.ray_ratio
#print HeunSpectralTrees.LowContact.ray_ratio
#print axioms HeunSpectralTrees.LowContact.ray_ratio

#check HeunSpectralTrees.LowContact.ray_slit
#print HeunSpectralTrees.LowContact.ray_slit
#print axioms HeunSpectralTrees.LowContact.ray_slit

#check HeunSpectralTrees.LowContact.ray_pole
#print HeunSpectralTrees.LowContact.ray_pole
#print axioms HeunSpectralTrees.LowContact.ray_pole

#check HeunSpectralTrees.LowContact.ray_fourth
#print HeunSpectralTrees.LowContact.ray_fourth
#print axioms HeunSpectralTrees.LowContact.ray_fourth

#check HeunSpectralTrees.LowContact.ray_slanted
#print HeunSpectralTrees.LowContact.ray_slanted
#print axioms HeunSpectralTrees.LowContact.ray_slanted

#check HeunSpectralTrees.LowContact.Sector.ray_B
#print HeunSpectralTrees.LowContact.Sector.ray_B
#print axioms HeunSpectralTrees.LowContact.Sector.ray_B

#check HeunSpectralTrees.LowContact.Sector.X_in_cone
#print HeunSpectralTrees.LowContact.Sector.X_in_cone
#print axioms HeunSpectralTrees.LowContact.Sector.X_in_cone

#check HeunSpectralTrees.LowContact.Sector.open_X
#print HeunSpectralTrees.LowContact.Sector.open_X
#print axioms HeunSpectralTrees.LowContact.Sector.open_X

#check HeunSpectralTrees.LowContact.Sector.beyond_X
#print HeunSpectralTrees.LowContact.Sector.beyond_X
#print axioms HeunSpectralTrees.LowContact.Sector.beyond_X

#check HeunSpectralTrees.LowContact.Sector.other_poles
#print HeunSpectralTrees.LowContact.Sector.other_poles
#print axioms HeunSpectralTrees.LowContact.Sector.other_poles

#check HeunSpectralTrees.LowContact.Sector.pullback_turn
#print HeunSpectralTrees.LowContact.Sector.pullback_turn
#print axioms HeunSpectralTrees.LowContact.Sector.pullback_turn

#check HeunSpectralTrees.LowContact.Motion.Broken.bend_admissible
#print HeunSpectralTrees.LowContact.Motion.Broken.bend_admissible
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.bend_admissible

#check HeunSpectralTrees.LowContact.Motion.Broken.bend_follows
#print HeunSpectralTrees.LowContact.Motion.Broken.bend_follows
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.bend_follows

#check HeunSpectralTrees.LowContact.Motion.Broken.Follows.z
#print HeunSpectralTrees.LowContact.Motion.Broken.Follows.z
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Follows.z

#check HeunSpectralTrees.LowContact.Motion.Broken.Follows.y
#print HeunSpectralTrees.LowContact.Motion.Broken.Follows.y
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.Follows.y

#check HeunSpectralTrees.LowContact.Motion.Broken.connector_limit
#print HeunSpectralTrees.LowContact.Motion.Broken.connector_limit
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.connector_limit

#check HeunSpectralTrees.LowContact.Motion.Broken.bridge_limit
#print HeunSpectralTrees.LowContact.Motion.Broken.bridge_limit
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.bridge_limit

#check HeunSpectralTrees.LowContact.Motion.Broken.bridge_regular
#print HeunSpectralTrees.LowContact.Motion.Broken.bridge_regular
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.bridge_regular

#check HeunSpectralTrees.LowContact.Motion.Broken.matching_interior
#print HeunSpectralTrees.LowContact.Motion.Broken.matching_interior
#print axioms HeunSpectralTrees.LowContact.Motion.Broken.matching_interior

#check HeunSpectralTrees.LowContact.Hull.slant_nonzero
#print HeunSpectralTrees.LowContact.Hull.slant_nonzero
#print axioms HeunSpectralTrees.LowContact.Hull.slant_nonzero

#check HeunSpectralTrees.LowContact.Hull.shrunken
#print HeunSpectralTrees.LowContact.Hull.shrunken
#print axioms HeunSpectralTrees.LowContact.Hull.shrunken

#check HeunSpectralTrees.LowContact.Hull.vertex_zero
#print HeunSpectralTrees.LowContact.Hull.vertex_zero
#print axioms HeunSpectralTrees.LowContact.Hull.vertex_zero

#check HeunSpectralTrees.Geometry.cone_path_of_deriv
#print HeunSpectralTrees.Geometry.cone_path_of_deriv
#print axioms HeunSpectralTrees.Geometry.cone_path_of_deriv

#check HeunSpectralTrees.Geometry.cone_weight
#print HeunSpectralTrees.Geometry.cone_weight
#print axioms HeunSpectralTrees.Geometry.cone_weight

#check HeunSpectralTrees.Geometry.cone_inverse_cost
#print HeunSpectralTrees.Geometry.cone_inverse_cost
#print axioms HeunSpectralTrees.Geometry.cone_inverse_cost

#check HeunSpectralTrees.Geometry.IsShortestRay.cone_power
#print HeunSpectralTrees.Geometry.IsShortestRay.cone_power
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.cone_power

#check HeunSpectralTrees.Geometry.inverse_cone_equation
#print HeunSpectralTrees.Geometry.inverse_cone_equation
#print axioms HeunSpectralTrees.Geometry.inverse_cone_equation

#check HeunSpectralTrees.Geometry.difference_equation
#print HeunSpectralTrees.Geometry.difference_equation
#print axioms HeunSpectralTrees.Geometry.difference_equation

#check HeunSpectralTrees.Geometry.critical_slope
#print HeunSpectralTrees.Geometry.critical_slope
#print axioms HeunSpectralTrees.Geometry.critical_slope

#check HeunSpectralTrees.Geometry.re_negative_contracts
#print HeunSpectralTrees.Geometry.re_negative_contracts
#print axioms HeunSpectralTrees.Geometry.re_negative_contracts

#check HeunSpectralTrees.Geometry.contract_eq_near
#print HeunSpectralTrees.Geometry.contract_eq_near
#print axioms HeunSpectralTrees.Geometry.contract_eq_near

#check HeunSpectralTrees.Geometry.innerPolynomial
#print HeunSpectralTrees.Geometry.innerPolynomial
#print axioms HeunSpectralTrees.Geometry.innerPolynomial

#check HeunSpectralTrees.Geometry.innerPolynomial_zero
#print HeunSpectralTrees.Geometry.innerPolynomial_zero
#print axioms HeunSpectralTrees.Geometry.innerPolynomial_zero

#check HeunSpectralTrees.Geometry.innerChart
#print HeunSpectralTrees.Geometry.innerChart
#print axioms HeunSpectralTrees.Geometry.innerChart

#check HeunSpectralTrees.Geometry.inner_chart
#print HeunSpectralTrees.Geometry.inner_chart
#print axioms HeunSpectralTrees.Geometry.inner_chart

#check HeunSpectralTrees.Geometry.vertical_analytic
#print HeunSpectralTrees.Geometry.vertical_analytic
#print axioms HeunSpectralTrees.Geometry.vertical_analytic

#check HeunSpectralTrees.Geometry.joint_dslope_analytic
#print HeunSpectralTrees.Geometry.joint_dslope_analytic
#print axioms HeunSpectralTrees.Geometry.joint_dslope_analytic

#check HeunSpectralTrees.Geometry.isClosed_labelled_rays
#print HeunSpectralTrees.Geometry.isClosed_labelled_rays
#print axioms HeunSpectralTrees.Geometry.isClosed_labelled_rays

#check HeunSpectralTrees.Geometry.compact_labelled_rays
#print HeunSpectralTrees.Geometry.compact_labelled_rays
#print axioms HeunSpectralTrees.Geometry.compact_labelled_rays

#check HeunSpectralTrees.Geometry.eventually_labelled_rays
#print HeunSpectralTrees.Geometry.eventually_labelled_rays
#print axioms HeunSpectralTrees.Geometry.eventually_labelled_rays

#check HeunSpectralTrees.Geometry.IsShortestRay.real_time
#print HeunSpectralTrees.Geometry.IsShortestRay.real_time
#print axioms HeunSpectralTrees.Geometry.IsShortestRay.real_time

#check HeunSpectralTrees.Geometry.moving_ray_eval
#print HeunSpectralTrees.Geometry.moving_ray_eval
#print axioms HeunSpectralTrees.Geometry.moving_ray_eval

#check HeunSpectralTrees.Geometry.SampleHistory
#print HeunSpectralTrees.Geometry.SampleHistory
#print axioms HeunSpectralTrees.Geometry.SampleHistory

#check HeunSpectralTrees.Geometry.simple_integrable
#print HeunSpectralTrees.Geometry.simple_integrable
#print axioms HeunSpectralTrees.Geometry.simple_integrable

#check HeunSpectralTrees.Geometry.simple_integral_bound
#print HeunSpectralTrees.Geometry.simple_integral_bound
#print axioms HeunSpectralTrees.Geometry.simple_integral_bound

#check HeunSpectralTrees.Geometry.uniform_start
#print HeunSpectralTrees.Geometry.uniform_start
#print axioms HeunSpectralTrees.Geometry.uniform_start

#check HeunSpectralTrees.Geometry.uniform_scaled_power
#print HeunSpectralTrees.Geometry.uniform_scaled_power
#print axioms HeunSpectralTrees.Geometry.uniform_scaled_power

#check HeunSpectralTrees.Periods.endLog
#print HeunSpectralTrees.Periods.endLog
#print axioms HeunSpectralTrees.Periods.endLog

#check HeunSpectralTrees.Periods.endLog_exp
#print HeunSpectralTrees.Periods.endLog_exp
#print axioms HeunSpectralTrees.Periods.endLog_exp

#check HeunSpectralTrees.Periods.end_cutoff
#print HeunSpectralTrees.Periods.end_cutoff
#print axioms HeunSpectralTrees.Periods.end_cutoff

#check HeunSpectralTrees.Periods.end_action_limit
#print HeunSpectralTrees.Periods.end_action_limit
#print axioms HeunSpectralTrees.Periods.end_action_limit

#check HeunSpectralTrees.Periods.line_jump
#print HeunSpectralTrees.Periods.line_jump
#print axioms HeunSpectralTrees.Periods.line_jump

#check HeunSpectralTrees.Periods.average_planar_absolute
#print HeunSpectralTrees.Periods.average_planar_absolute
#print axioms HeunSpectralTrees.Periods.average_planar_absolute

#check HeunSpectralTrees.Periods.dirichlet_planar_solution
#print HeunSpectralTrees.Periods.dirichlet_planar_solution
#print axioms HeunSpectralTrees.Periods.dirichlet_planar_solution

#check HeunSpectralTrees.Periods.second_solution_of_null_support
#print HeunSpectralTrees.Periods.second_solution_of_null_support
#print axioms HeunSpectralTrees.Periods.second_solution_of_null_support

#check HeunSpectralTrees.Periods.slitBoundary_derivative
#print HeunSpectralTrees.Periods.slitBoundary_derivative
#print axioms HeunSpectralTrees.Periods.slitBoundary_derivative

#check HeunSpectralTrees.Periods.slit_continuity
#print HeunSpectralTrees.Periods.slit_continuity
#print axioms HeunSpectralTrees.Periods.slit_continuity

#check HeunSpectralTrees.Periods.slitBoundary
#print HeunSpectralTrees.Periods.slitBoundary
#print axioms HeunSpectralTrees.Periods.slitBoundary

#check HeunSpectralTrees.Periods.sidePeriod
#print HeunSpectralTrees.Periods.sidePeriod
#print axioms HeunSpectralTrees.Periods.sidePeriod

#check HeunSpectralTrees.Periods.sidePeriod_analytic
#print HeunSpectralTrees.Periods.sidePeriod_analytic
#print axioms HeunSpectralTrees.Periods.sidePeriod_analytic

#check HeunSpectralTrees.Periods.sidePeriod_exterior
#print HeunSpectralTrees.Periods.sidePeriod_exterior
#print axioms HeunSpectralTrees.Periods.sidePeriod_exterior

#check HeunSpectralTrees.Periods.sidePeriod_half
#print HeunSpectralTrees.Periods.sidePeriod_half
#print axioms HeunSpectralTrees.Periods.sidePeriod_half

#check HeunSpectralTrees.Periods.sidePeriod_germ
#print HeunSpectralTrees.Periods.sidePeriod_germ
#print axioms HeunSpectralTrees.Periods.sidePeriod_germ

#check HeunSpectralTrees.Planar.RegularCorner.wins
#print HeunSpectralTrees.Planar.RegularCorner.wins
#print axioms HeunSpectralTrees.Planar.RegularCorner.wins

#check HeunSpectralTrees.Planar.RegularCorner.local_description
#print HeunSpectralTrees.Planar.RegularCorner.local_description
#print axioms HeunSpectralTrees.Planar.RegularCorner.local_description

#check HeunSpectralTrees.Operator.uniform_radius
#print HeunSpectralTrees.Operator.uniform_radius
#print axioms HeunSpectralTrees.Operator.uniform_radius

#check HeunSpectralTrees.Selection.auxiliary_segment
#print HeunSpectralTrees.Selection.auxiliary_segment
#print axioms HeunSpectralTrees.Selection.auxiliary_segment

#check HeunSpectralTrees.Selection.auxiliary_ray
#print HeunSpectralTrees.Selection.auxiliary_ray
#print axioms HeunSpectralTrees.Selection.auxiliary_ray

#check HeunSpectralTrees.Selection.rayComplement
#print HeunSpectralTrees.Selection.rayComplement
#print axioms HeunSpectralTrees.Selection.rayComplement

#check HeunSpectralTrees.Selection.closed_ray
#print HeunSpectralTrees.Selection.closed_ray
#print axioms HeunSpectralTrees.Selection.closed_ray

#check HeunSpectralTrees.Selection.open_rayComplement
#print HeunSpectralTrees.Selection.open_rayComplement
#print axioms HeunSpectralTrees.Selection.open_rayComplement

#check HeunSpectralTrees.Selection.zero_invariant_on_component
#print HeunSpectralTrees.Selection.zero_invariant_on_component
#print axioms HeunSpectralTrees.Selection.zero_invariant_on_component

#check HeunSpectralTrees.Selection.fieldVariation
#print HeunSpectralTrees.Selection.fieldVariation
#print axioms HeunSpectralTrees.Selection.fieldVariation

#check HeunSpectralTrees.Selection.field_variation
#print HeunSpectralTrees.Selection.field_variation
#print axioms HeunSpectralTrees.Selection.field_variation

#check HeunSpectralTrees.Selection.chart_variation
#print HeunSpectralTrees.Selection.chart_variation
#print axioms HeunSpectralTrees.Selection.chart_variation

#check HeunSpectralTrees.Finite.High.Slice
#print HeunSpectralTrees.Finite.High.Slice
#print axioms HeunSpectralTrees.Finite.High.Slice

#check HeunSpectralTrees.Finite.High.Slice.signed
#print HeunSpectralTrees.Finite.High.Slice.signed
#print axioms HeunSpectralTrees.Finite.High.Slice.signed

#check HeunSpectralTrees.Finite.High.Slice.energy
#print HeunSpectralTrees.Finite.High.Slice.energy
#print axioms HeunSpectralTrees.Finite.High.Slice.energy

#check HeunSpectralTrees.Finite.High.Slice.coupled
#print HeunSpectralTrees.Finite.High.Slice.coupled
#print axioms HeunSpectralTrees.Finite.High.Slice.coupled

#check HeunSpectralTrees.Finite.High.Slice.derivative
#print HeunSpectralTrees.Finite.High.Slice.derivative
#print axioms HeunSpectralTrees.Finite.High.Slice.derivative

#check HeunSpectralTrees.Finite.High.Slice.angular_series
#print HeunSpectralTrees.Finite.High.Slice.angular_series
#print axioms HeunSpectralTrees.Finite.High.Slice.angular_series

#check HeunSpectralTrees.Finite.High.Slice.area_sum
#print HeunSpectralTrees.Finite.High.Slice.area_sum
#print axioms HeunSpectralTrees.Finite.High.Slice.area_sum

#check HeunSpectralTrees.Finite.High.Slice.energy_sum
#print HeunSpectralTrees.Finite.High.Slice.energy_sum
#print axioms HeunSpectralTrees.Finite.High.Slice.energy_sum

#check HeunSpectralTrees.Finite.High.Slice.nonneg
#print HeunSpectralTrees.Finite.High.Slice.nonneg
#print axioms HeunSpectralTrees.Finite.High.Slice.nonneg

#check HeunSpectralTrees.Finite.High.Radii
#print HeunSpectralTrees.Finite.High.Radii
#print axioms HeunSpectralTrees.Finite.High.Radii

#check HeunSpectralTrees.Finite.High.Radii.hk0
#print HeunSpectralTrees.Finite.High.Radii.hk0
#print axioms HeunSpectralTrees.Finite.High.Radii.hk0

#check HeunSpectralTrees.Finite.High.Radii.hkR
#print HeunSpectralTrees.Finite.High.Radii.hkR
#print axioms HeunSpectralTrees.Finite.High.Radii.hkR

#check HeunSpectralTrees.Finite.High.Radii.v
#print HeunSpectralTrees.Finite.High.Radii.v
#print axioms HeunSpectralTrees.Finite.High.Radii.v

#check HeunSpectralTrees.Finite.High.Radii.positive
#print HeunSpectralTrees.Finite.High.Radii.positive
#print axioms HeunSpectralTrees.Finite.High.Radii.positive

#check HeunSpectralTrees.Finite.High.Radii.bounded
#print HeunSpectralTrees.Finite.High.Radii.bounded
#print axioms HeunSpectralTrees.Finite.High.Radii.bounded

#check HeunSpectralTrees.Finite.High.Radii.continuous
#print HeunSpectralTrees.Finite.High.Radii.continuous
#print axioms HeunSpectralTrees.Finite.High.Radii.continuous

#check HeunSpectralTrees.Finite.High.Radii.scale
#print HeunSpectralTrees.Finite.High.Radii.scale
#print axioms HeunSpectralTrees.Finite.High.Radii.scale

#check HeunSpectralTrees.Finite.High.Radii.logS
#print HeunSpectralTrees.Finite.High.Radii.logS
#print axioms HeunSpectralTrees.Finite.High.Radii.logS

#check HeunSpectralTrees.Finite.High.Radii.s
#print HeunSpectralTrees.Finite.High.Radii.s
#print axioms HeunSpectralTrees.Finite.High.Radii.s

#check HeunSpectralTrees.Finite.High.Radii.ρ
#print HeunSpectralTrees.Finite.High.Radii.ρ
#print axioms HeunSpectralTrees.Finite.High.Radii.ρ

#check HeunSpectralTrees.Finite.High.Radii.dlogS
#print HeunSpectralTrees.Finite.High.Radii.dlogS
#print axioms HeunSpectralTrees.Finite.High.Radii.dlogS

#check HeunSpectralTrees.Finite.High.Radii.ds
#print HeunSpectralTrees.Finite.High.Radii.ds
#print axioms HeunSpectralTrees.Finite.High.Radii.ds

#check HeunSpectralTrees.Finite.High.Radii.dρ
#print HeunSpectralTrees.Finite.High.Radii.dρ
#print axioms HeunSpectralTrees.Finite.High.Radii.dρ

#check HeunSpectralTrees.Finite.High.Radii.logS_bot
#print HeunSpectralTrees.Finite.High.Radii.logS_bot
#print axioms HeunSpectralTrees.Finite.High.Radii.logS_bot

#check HeunSpectralTrees.Finite.High.Radii.logS_top
#print HeunSpectralTrees.Finite.High.Radii.logS_top
#print axioms HeunSpectralTrees.Finite.High.Radii.logS_top

#check HeunSpectralTrees.Finite.High.Radii.sectors
#print HeunSpectralTrees.Finite.High.Radii.sectors
#print axioms HeunSpectralTrees.Finite.High.Radii.sectors

#check HeunSpectralTrees.Finite.High.Radii.ofLengths
#print HeunSpectralTrees.Finite.High.Radii.ofLengths
#print axioms HeunSpectralTrees.Finite.High.Radii.ofLengths

#check HeunSpectralTrees.Finite.High.Sectors.tail_top
#print HeunSpectralTrees.Finite.High.Sectors.tail_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.tail_top

#check HeunSpectralTrees.Finite.High.Sectors.tail_bot
#print HeunSpectralTrees.Finite.High.Sectors.tail_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.tail_bot

#check HeunSpectralTrees.Finite.High.Sectors.convolution_pos
#print HeunSpectralTrees.Finite.High.Sectors.convolution_pos
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution_pos

#check HeunSpectralTrees.Finite.High.Sectors.convolution_top
#print HeunSpectralTrees.Finite.High.Sectors.convolution_top
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution_top

#check HeunSpectralTrees.Finite.High.Sectors.convolution_bot
#print HeunSpectralTrees.Finite.High.Sectors.convolution_bot
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution_bot

#check HeunSpectralTrees.Finite.High.Sectors.dconvolution
#print HeunSpectralTrees.Finite.High.Sectors.dconvolution
#print axioms HeunSpectralTrees.Finite.High.Sectors.dconvolution

#check HeunSpectralTrees.Finite.High.Sectors.convolution_mix
#print HeunSpectralTrees.Finite.High.Sectors.convolution_mix
#print axioms HeunSpectralTrees.Finite.High.Sectors.convolution_mix

#check HeunSpectralTrees.Finite.High.Modes.first_sum
#print HeunSpectralTrees.Finite.High.Modes.first_sum
#print axioms HeunSpectralTrees.Finite.High.Modes.first_sum

#check HeunSpectralTrees.Finite.High.Modes.opposite
#print HeunSpectralTrees.Finite.High.Modes.opposite
#print axioms HeunSpectralTrees.Finite.High.Modes.opposite

#check HeunSpectralTrees.Finite.High.Modes.opposite_bound
#print HeunSpectralTrees.Finite.High.Modes.opposite_bound
#print axioms HeunSpectralTrees.Finite.High.Modes.opposite_bound

#check HeunSpectralTrees.Finite.High.Modes.allotment
#print HeunSpectralTrees.Finite.High.Modes.allotment
#print axioms HeunSpectralTrees.Finite.High.Modes.allotment

#check HeunSpectralTrees.Finite.High.Modes.zero_pair
#print HeunSpectralTrees.Finite.High.Modes.zero_pair
#print axioms HeunSpectralTrees.Finite.High.Modes.zero_pair

#check HeunSpectralTrees.Finite.High.Profile.b_eq
#print HeunSpectralTrees.Finite.High.Profile.b_eq
#print axioms HeunSpectralTrees.Finite.High.Profile.b_eq

#check HeunSpectralTrees.Finite.High.Profile.drift_le
#print HeunSpectralTrees.Finite.High.Profile.drift_le
#print axioms HeunSpectralTrees.Finite.High.Profile.drift_le

#check HeunSpectralTrees.Finite.High.Profile.mean_eq
#print HeunSpectralTrees.Finite.High.Profile.mean_eq
#print axioms HeunSpectralTrees.Finite.High.Profile.mean_eq

#check HeunSpectralTrees.Finite.High.velocity_bound
#print HeunSpectralTrees.Finite.High.velocity_bound
#print axioms HeunSpectralTrees.Finite.High.velocity_bound

#check HeunSpectralTrees.Finite.High.mean_bound
#print HeunSpectralTrees.Finite.High.mean_bound
#print axioms HeunSpectralTrees.Finite.High.mean_bound

#check HeunSpectralTrees.Finite.High.Strip.alpha_small
#print HeunSpectralTrees.Finite.High.Strip.alpha_small
#print axioms HeunSpectralTrees.Finite.High.Strip.alpha_small

#check HeunSpectralTrees.Finite.High.Strip.D_phase
#print HeunSpectralTrees.Finite.High.Strip.D_phase
#print axioms HeunSpectralTrees.Finite.High.Strip.D_phase

#check HeunSpectralTrees.Finite.High.Strip.D_re
#print HeunSpectralTrees.Finite.High.Strip.D_re
#print axioms HeunSpectralTrees.Finite.High.Strip.D_re

#check HeunSpectralTrees.Finite.High.Strip.D_slope
#print HeunSpectralTrees.Finite.High.Strip.D_slope
#print axioms HeunSpectralTrees.Finite.High.Strip.D_slope

#check HeunSpectralTrees.Finite.High.Strip.core_norm
#print HeunSpectralTrees.Finite.High.Strip.core_norm
#print axioms HeunSpectralTrees.Finite.High.Strip.core_norm

#check HeunSpectralTrees.Finite.High.Strip.core_ne
#print HeunSpectralTrees.Finite.High.Strip.core_ne
#print axioms HeunSpectralTrees.Finite.High.Strip.core_ne

#check HeunSpectralTrees.Finite.High.Strip.D_norm
#print HeunSpectralTrees.Finite.High.Strip.D_norm
#print axioms HeunSpectralTrees.Finite.High.Strip.D_norm

#check HeunSpectralTrees.Finite.High.Strip.D_tail
#print HeunSpectralTrees.Finite.High.Strip.D_tail
#print axioms HeunSpectralTrees.Finite.High.Strip.D_tail

#check HeunSpectralTrees.Finite.High.Strip.D_bot
#print HeunSpectralTrees.Finite.High.Strip.D_bot
#print axioms HeunSpectralTrees.Finite.High.Strip.D_bot

#check HeunSpectralTrees.Finite.High.Strip.core_local
#print HeunSpectralTrees.Finite.High.Strip.core_local
#print axioms HeunSpectralTrees.Finite.High.Strip.core_local

#check HeunSpectralTrees.Finite.Low.boundary_orientation
#print HeunSpectralTrees.Finite.Low.boundary_orientation
#print axioms HeunSpectralTrees.Finite.Low.boundary_orientation

#check HeunSpectralTrees.Finite.Low.low_of_deformation
#print HeunSpectralTrees.Finite.Low.low_of_deformation
#print axioms HeunSpectralTrees.Finite.Low.low_of_deformation

#check HeunSpectralTrees.Phase.Cells.T16
#print HeunSpectralTrees.Phase.Cells.T16
#print axioms HeunSpectralTrees.Phase.Cells.T16

#check HeunSpectralTrees.Phase.Cells.caps16
#print HeunSpectralTrees.Phase.Cells.caps16
#print axioms HeunSpectralTrees.Phase.Cells.caps16

#check HeunSpectralTrees.Phase.Cells.check16
#print HeunSpectralTrees.Phase.Cells.check16
#print axioms HeunSpectralTrees.Phase.Cells.check16

#check HeunSpectralTrees.Phase.Cells.T21
#print HeunSpectralTrees.Phase.Cells.T21
#print axioms HeunSpectralTrees.Phase.Cells.T21

#check HeunSpectralTrees.Phase.Cells.caps21
#print HeunSpectralTrees.Phase.Cells.caps21
#print axioms HeunSpectralTrees.Phase.Cells.caps21

#check HeunSpectralTrees.Phase.Cells.check21
#print HeunSpectralTrees.Phase.Cells.check21
#print axioms HeunSpectralTrees.Phase.Cells.check21

#check HeunSpectralTrees.Phase.Cells.T24
#print HeunSpectralTrees.Phase.Cells.T24
#print axioms HeunSpectralTrees.Phase.Cells.T24

#check HeunSpectralTrees.Phase.Cells.caps24
#print HeunSpectralTrees.Phase.Cells.caps24
#print axioms HeunSpectralTrees.Phase.Cells.caps24

#check HeunSpectralTrees.Phase.Cells.check24
#print HeunSpectralTrees.Phase.Cells.check24
#print axioms HeunSpectralTrees.Phase.Cells.check24

#check HeunSpectralTrees.Phase.Cells.T28
#print HeunSpectralTrees.Phase.Cells.T28
#print axioms HeunSpectralTrees.Phase.Cells.T28

#check HeunSpectralTrees.Phase.Cells.caps28
#print HeunSpectralTrees.Phase.Cells.caps28
#print axioms HeunSpectralTrees.Phase.Cells.caps28

#check HeunSpectralTrees.Phase.Cells.check28
#print HeunSpectralTrees.Phase.Cells.check28
#print axioms HeunSpectralTrees.Phase.Cells.check28

#check HeunSpectralTrees.Phase.Cells.T32
#print HeunSpectralTrees.Phase.Cells.T32
#print axioms HeunSpectralTrees.Phase.Cells.T32

#check HeunSpectralTrees.Phase.Cells.caps32
#print HeunSpectralTrees.Phase.Cells.caps32
#print axioms HeunSpectralTrees.Phase.Cells.caps32

#check HeunSpectralTrees.Phase.Cells.check32
#print HeunSpectralTrees.Phase.Cells.check32
#print axioms HeunSpectralTrees.Phase.Cells.check32

#check HeunSpectralTrees.Phase.Cells.T36
#print HeunSpectralTrees.Phase.Cells.T36
#print axioms HeunSpectralTrees.Phase.Cells.T36

#check HeunSpectralTrees.Phase.Cells.caps36
#print HeunSpectralTrees.Phase.Cells.caps36
#print axioms HeunSpectralTrees.Phase.Cells.caps36

#check HeunSpectralTrees.Phase.Cells.check36
#print HeunSpectralTrees.Phase.Cells.check36
#print axioms HeunSpectralTrees.Phase.Cells.check36

#check HeunSpectralTrees.Phase.Cells.T40
#print HeunSpectralTrees.Phase.Cells.T40
#print axioms HeunSpectralTrees.Phase.Cells.T40

#check HeunSpectralTrees.Phase.Cells.caps40
#print HeunSpectralTrees.Phase.Cells.caps40
#print axioms HeunSpectralTrees.Phase.Cells.caps40

#check HeunSpectralTrees.Phase.Cells.check40
#print HeunSpectralTrees.Phase.Cells.check40
#print axioms HeunSpectralTrees.Phase.Cells.check40

#check HeunSpectralTrees.Phase.Cells.T44
#print HeunSpectralTrees.Phase.Cells.T44
#print axioms HeunSpectralTrees.Phase.Cells.T44

#check HeunSpectralTrees.Phase.Cells.caps44
#print HeunSpectralTrees.Phase.Cells.caps44
#print axioms HeunSpectralTrees.Phase.Cells.caps44

#check HeunSpectralTrees.Phase.Cells.check44
#print HeunSpectralTrees.Phase.Cells.check44
#print axioms HeunSpectralTrees.Phase.Cells.check44

#check HeunSpectralTrees.Phase.Cells.T48
#print HeunSpectralTrees.Phase.Cells.T48
#print axioms HeunSpectralTrees.Phase.Cells.T48

#check HeunSpectralTrees.Phase.Cells.caps48
#print HeunSpectralTrees.Phase.Cells.caps48
#print axioms HeunSpectralTrees.Phase.Cells.caps48

#check HeunSpectralTrees.Phase.Cells.check48
#print HeunSpectralTrees.Phase.Cells.check48
#print axioms HeunSpectralTrees.Phase.Cells.check48

#check HeunSpectralTrees.Phase.pair
#print HeunSpectralTrees.Phase.pair
#print axioms HeunSpectralTrees.Phase.pair

#check HeunSpectralTrees.Phase.corner_le
#print HeunSpectralTrees.Phase.corner_le
#print axioms HeunSpectralTrees.Phase.corner_le

#check HeunSpectralTrees.Phase.pair_swap
#print HeunSpectralTrees.Phase.pair_swap
#print axioms HeunSpectralTrees.Phase.pair_swap

#check HeunSpectralTrees.Phase.Slabs.swap
#print HeunSpectralTrees.Phase.Slabs.swap
#print axioms HeunSpectralTrees.Phase.Slabs.swap

#check HeunSpectralTrees.Phase.Cells.ordered_bound
#print HeunSpectralTrees.Phase.Cells.ordered_bound
#print axioms HeunSpectralTrees.Phase.Cells.ordered_bound

#check HeunSpectralTrees.Phase.Cells.actual_bound
#print HeunSpectralTrees.Phase.Cells.actual_bound
#print axioms HeunSpectralTrees.Phase.Cells.actual_bound

#check HeunSpectralTrees.Spatial.dual_of_modes
#print HeunSpectralTrees.Spatial.dual_of_modes
#print axioms HeunSpectralTrees.Spatial.dual_of_modes

#check HeunSpectralTrees.Spatial.action_of_modes
#print HeunSpectralTrees.Spatial.action_of_modes
#print axioms HeunSpectralTrees.Spatial.action_of_modes

#check HeunSpectralTrees.Spatial.leastNorm
#print HeunSpectralTrees.Spatial.leastNorm
#print axioms HeunSpectralTrees.Spatial.leastNorm

#check HeunSpectralTrees.Spatial.exact_of_modes
#print HeunSpectralTrees.Spatial.exact_of_modes
#print axioms HeunSpectralTrees.Spatial.exact_of_modes

#check HeunSpectralTrees.Spatial.exact_arc
#print HeunSpectralTrees.Spatial.exact_arc
#print axioms HeunSpectralTrees.Spatial.exact_arc

#check HeunSpectralTrees.Spatial.exact_difference
#print HeunSpectralTrees.Spatial.exact_difference
#print axioms HeunSpectralTrees.Spatial.exact_difference

#check HeunSpectralTrees.Spatial.ordered_spikes
#print HeunSpectralTrees.Spatial.ordered_spikes
#print axioms HeunSpectralTrees.Spatial.ordered_spikes

#check HeunSpectralTrees.Spatial.cutoff_mixture
#print HeunSpectralTrees.Spatial.cutoff_mixture
#print axioms HeunSpectralTrees.Spatial.cutoff_mixture

#check HeunSpectralTrees.Spatial.upper
#print HeunSpectralTrees.Spatial.upper
#print axioms HeunSpectralTrees.Spatial.upper

#check HeunSpectralTrees.Spatial.upper_integral
#print HeunSpectralTrees.Spatial.upper_integral
#print axioms HeunSpectralTrees.Spatial.upper_integral

#check HeunSpectralTrees.Spatial.decline
#print HeunSpectralTrees.Spatial.decline
#print axioms HeunSpectralTrees.Spatial.decline

#check HeunSpectralTrees.Spatial.cutoffDensity
#print HeunSpectralTrees.Spatial.cutoffDensity
#print axioms HeunSpectralTrees.Spatial.cutoffDensity

#check HeunSpectralTrees.Spatial.decline_eq
#print HeunSpectralTrees.Spatial.decline_eq
#print axioms HeunSpectralTrees.Spatial.decline_eq
