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
import Primitive
import Parameters
import NormalFrame
import SymbolFamily
import FixedKernel
import SmoothFrame
import SmoothPartition
import SectorGate
import ProfilesFixed
import UniformJet
import UniformBox
import Concrete
import Annuli
import SourceMass
import RateBand
import Centered
import Charges
import Batch
import CubeKey
import RadialIntegral
import BandRestore
import MatchedRoot
import SwapRestore
import Regroup
import AlignedCube
import CriticalArcs
import TapeExchange
import LongFirst
import LongFirstArcs
import LongFirstBudget
import ShearMass
import EndMass
import TapeSymmetry
import SplitScale
import RateCoords
import Canonical
import Sectors
import WindowCost
import SectorCost
import CubeTest
import Noncritical
import ShortArc
import ParityPatch
import NoncriticalTorus
import ShortCost
import SectorCover
import SectorBridge
import RegularCost
import Cutoffs
import EndGeometry
import EndKernel
import SectorComplete
import ErrorSum
import Interior
import EndCost
import InteriorFinal
import RareDirection
import RareRoot
import RareCoords
import RareBend
import RareGain
import RareProfile
import RareGraph
import RareSlope
import RareStrip
import RareStripCost
import RareFar
import RareRootJac
import RareRootNear
import RareRootMatch
import RareRootPatch
import RareSector
import RareTransform
import RareSectorLift
import RareLift
import RareSectorCost
import RareGrid
import RareCutoffs
import RarePlaneMix
import RarePlaneStep
import RarePlane
import RareEndMass
import RareEndGeometry
import RareEndCost
import RareAggregate
import SmallSplit
import InteriorCover
import PrefixDefect
import LowRate
import Uncovered
import RareAssembly
import RareCertificate
import SharpGap
import Universal
import Mixture
import BorelWitness
import BorelEquality
import TranscriptModel


/-! Kernel dependency inspection only. This command declares no facts. -/
open Lean
run_cmd do
  let env ← getEnv
  let modules := [`Tape, `TapeBox, `TapeDelete, `Chart, `Rotation, `PacketSigns, `Realize, `Score, `Transverse, `Dyadic, `Comparison, `Steering, `Decode, `Assembly, `GridDecode, `AtomSum, `BinomialAtom, `KernelCost, `TiltSum, `PacketAnalytic, `FourierPacket, `Decay, `Gap, `Localization, `Oscillatory, `Reconstruction, `IntegerCounts, `GlobalMass, `LocalMass, `Critical, `AngularCount, `Longitudinal, `PhaseBounds, `GraphPhase, `Explicit, `PlaneMix, `PlaneStep, `PlaneParts, `Plane, `CriticalGeometry, `RootSelect, `Joint, `Profiles, `Primitive, `Parameters, `NormalFrame, `SymbolFamily, `FixedKernel, `SmoothFrame, `SmoothPartition, `SectorGate, `ProfilesFixed, `UniformJet, `UniformBox, `Concrete, `Annuli, `SourceMass, `RateBand, `Centered, `Charges, `Batch, `CubeKey, `RadialIntegral, `BandRestore, `MatchedRoot, `SwapRestore, `Regroup, `AlignedCube, `CriticalArcs, `TapeExchange, `LongFirst, `LongFirstArcs, `LongFirstBudget, `ShearMass, `EndMass, `TapeSymmetry, `SplitScale, `RateCoords, `Canonical, `Sectors, `WindowCost, `SectorCost, `CubeTest, `Noncritical, `ShortArc, `ParityPatch, `NoncriticalTorus, `ShortCost, `SectorCover, `SectorBridge, `RegularCost, `Cutoffs, `EndGeometry, `EndKernel, `SectorComplete, `ErrorSum, `Interior, `EndCost, `InteriorFinal, `RareDirection, `RareRoot, `RareCoords, `RareBend, `RareGain, `RareProfile, `RareGraph, `RareSlope, `RareStrip, `RareStripCost, `RareFar, `RareRootJac, `RareRootNear, `RareRootMatch, `RareRootPatch, `RareSector, `RareTransform, `RareSectorLift, `RareLift, `RareSectorCost, `RareGrid, `RareCutoffs, `RarePlaneMix, `RarePlaneStep, `RarePlane, `RareEndMass, `RareEndGeometry, `RareEndCost, `RareAggregate, `SmallSplit, `InteriorCover, `PrefixDefect, `LowRate, `Uncovered, `RareAssembly, `RareCertificate, `SharpGap, `Universal, `Mixture, `BorelWitness, `BorelEquality, `TranscriptModel]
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
