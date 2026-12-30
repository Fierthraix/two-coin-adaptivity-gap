import Tape
import TapeBox
import TapeDelete
import Chart
import Rotation
import PacketSigns
import Realize
import Score
import Transverse
import Dyadic
import Comparison
import Steering
import Decode
import Assembly
import GridDecode
import AtomSum
import BinomialAtom
import KernelCost
import TiltSum
import PacketAnalytic
import FourierPacket
import Decay
import Gap
import Localization
import Oscillatory
import Reconstruction
import IntegerCounts
import GlobalMass
import LocalMass
import Critical
import AngularCount
import Longitudinal
import PhaseBounds
import GraphPhase
import Explicit
import PlaneMix
import PlaneStep
import PlaneParts
import Plane
import CriticalGeometry
import RootSelect
import Joint
import Profiles


/-! Kernel dependency inspection only. This command declares no facts. -/
open Lean
run_cmd do
  let env ← getEnv
  let modules := [`Tape, `TapeBox, `TapeDelete, `Chart, `Rotation, `PacketSigns, `Realize, `Score, `Transverse, `Dyadic, `Comparison, `Steering, `Decode, `Assembly, `GridDecode, `AtomSum, `BinomialAtom, `KernelCost, `TiltSum, `PacketAnalytic, `FourierPacket, `Decay, `Gap, `Localization, `Oscillatory, `Reconstruction, `IntegerCounts, `GlobalMass, `LocalMass, `Critical, `AngularCount, `Longitudinal, `PhaseBounds, `GraphPhase, `Explicit, `PlaneMix, `PlaneStep, `PlaneParts, `Plane, `CriticalGeometry, `RootSelect, `Joint, `Profiles]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom {info.name}"
      if info.isTheorem then
        let ax ← collectAxioms info.name
        for a in ax do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected dependency {a} in {info.name}"
        IO.println s!"{mod}|{privateToUserName info.name}|{info.name}|{ax.toList}"
