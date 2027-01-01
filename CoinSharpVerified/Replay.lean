import Lean.Replay
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-! Recheck local module data in a kernel environment containing only dependency imports. -/
open Lean
run_cmd do
  let modules := [`Tape, `TapeBox, `TapeDelete, `Chart, `Rotation, `PacketSigns, `Realize, `Score, `Transverse, `Dyadic, `Comparison, `Steering, `Decode, `Assembly, `GridDecode, `AtomSum, `BinomialAtom, `KernelCost, `TiltSum, `PacketAnalytic, `FourierPacket, `Decay, `Gap, `Localization, `Oscillatory, `Reconstruction, `IntegerCounts, `GlobalMass, `LocalMass, `Critical, `AngularCount, `Longitudinal, `PhaseBounds, `GraphPhase, `Explicit, `PlaneMix, `PlaneStep, `PlaneParts, `Plane, `CriticalGeometry, `RootSelect, `Joint, `Profiles, `Primitive, `Parameters, `NormalFrame, `SymbolFamily, `FixedKernel, `SmoothFrame, `SmoothPartition, `SectorGate, `ProfilesFixed, `UniformJet, `UniformBox, `Concrete, `Annuli, `SourceMass, `RateBand, `Centered, `Charges, `Batch, `CubeKey, `RadialIntegral, `BandRestore, `MatchedRoot, `SwapRestore, `Regroup, `AlignedCube, `CriticalArcs, `TapeExchange, `LongFirst, `LongFirstArcs, `LongFirstBudget, `ShearMass, `EndMass, `TapeSymmetry, `SplitScale, `RateCoords, `Canonical, `Sectors, `WindowCost, `SectorCost, `CubeTest, `Noncritical, `ShortArc, `ParityPatch, `NoncriticalTorus, `ShortCost, `SectorCover, `SectorBridge, `RegularCost, `Cutoffs, `EndGeometry, `EndKernel, `SectorComplete, `ErrorSum, `Interior, `EndCost, `InteriorFinal, `RareDirection, `RareRoot, `RareCoords, `RareBend, `RareGain, `RareProfile, `RareGraph, `RareSlope, `RareStrip, `RareStripCost, `RareFar, `RareRootJac, `RareRootNear, `RareRootMatch, `RareRootPatch, `RareSector, `RareTransform, `RareSectorLift, `RareLift, `RareSectorCost, `RareGrid, `RareCutoffs, `RarePlaneMix, `RarePlaneStep, `RarePlane, `RareEndMass, `RareEndGeometry, `RareEndCost, `RareAggregate, `SmallSplit, `InteriorCover, `PrefixDefect, `LowRate, `Uncovered, `RareAssembly, `RareCertificate, `SharpGap, `Universal, `Mixture, `BorelWitness, `BorelEquality, `TranscriptModel]
  let mut kernel := (← getEnv).toKernelEnv
  for mod in modules do
    let file ← findOLean mod
    let (data, _) ← readModuleData file
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for decl in data.constants do
      constants := constants.insert decl.name decl
    kernel ← kernel.replay constants
    IO.println s!"Replayed {mod} ({constants.size} entries)"
  IO.println s!"Lean kernel replay passed for {modules.length} local modules."
