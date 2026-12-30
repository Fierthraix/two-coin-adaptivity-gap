import Lean.Replay
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-! Recheck local module data in a kernel environment containing only dependency imports. -/
open Lean
run_cmd do
  let modules := [`Tape, `TapeBox, `TapeDelete, `Chart, `Rotation, `PacketSigns, `Realize, `Score, `Transverse, `Dyadic, `Comparison, `Steering, `Decode, `Assembly, `GridDecode, `AtomSum, `BinomialAtom, `KernelCost, `TiltSum, `PacketAnalytic, `FourierPacket, `Decay, `Gap, `Localization, `Oscillatory, `Reconstruction, `IntegerCounts, `GlobalMass, `LocalMass, `Critical, `AngularCount, `Longitudinal, `PhaseBounds, `GraphPhase, `Explicit, `PlaneMix, `PlaneStep, `PlaneParts, `Plane, `CriticalGeometry, `RootSelect, `Joint, `Profiles]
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
