import SplitScale
import RateCoords

noncomputable section
namespace Canonical
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset
open SplitScale CriticalArcs Realize Comparison

def anchor (N i : ℕ) (q : Point) := AlignedCube.anchor (m N i) (cellsAt N i) q

def a (N i : ℕ) (q : Point) : ℝ := (anchor N i q).2.1 / ((anchor N i q).1:ℝ)
def b (N i : ℕ) (q : Point) : ℝ := (anchor N i q).2.2 / ((N-(anchor N i q).1:ℕ):ℝ)

def tile (sw : Bool) (N i : ℕ) (q : Point) :=
  AlignedCube.tile N (AlignedCube.fiber (m N i) (cellsAt N i) q) (anchor N i q)
    (RateCoords.l (a N i q) (RateBand.bias sw (b N i q)))
    (RateCoords.u (a N i q) (RateBand.bias sw (b N i q)))

def selected (N i : ℕ) :=
  ((cellsAt N i).image (AlignedCube.tag (m N i))).filter
    (fun q => 1/20 ≤ a N i q ∧ a N i q ≤ b N i q ∧ b N i q ≤ 1-a N i q)

def row (sw : Bool) (N : ℕ) (J A : ℕ → ℕ) (i : ℕ) : Row where
  sw := sw
  m := m N i
  J := J i
  H := H N i
  A := selected N i
  c := tile sw N i
  angles := fun q => angles (H N i) (tile sw N i q).y (J i) (A i)

variable {N n D i : ℕ} {q : Point} {P : Pair D}

theorem rates {sw : Bool} (hq : q ∈ selected N i) :
    (tile sw N i q).x ∈ Set.Icc 0 (9/10) ∧ (tile sw N i q).y ∈ Set.Icc 0 (9/10) ∧
    1-(tile sw N i q).a-(RateBand.bias sw (tile sw N i q).b) = CriticalGeometry.D (tile sw N i q).x (tile sw N i q).y ∧
    (RateBand.bias sw (tile sw N i q).b)-(tile sw N i q).a = CriticalGeometry.E (tile sw N i q).x (tile sw N i q).y := by
  obtain ⟨_,ha,hab,hb⟩ := mem_filter.mp hq
  have h₁ : a N i q ≤ RateBand.bias sw (b N i q) := by
    cases sw <;> simp [RateBand.bias] <;> linarith
  have h₂ : RateBand.bias sw (b N i q) ≤ 1-a N i q := by
    cases sw <;> simp [RateBand.bias] <;> linarith
  exact RateCoords.spec_full ha h₁ h₂

theorem ranges (hs' : Side.long = false) (sw : Bool) (hn : 5 ≤ n) (N : ℕ) (J A : ℕ → ℕ) :
    Ranges (row sw N J A) (large N n).card N n := by
  intro i hi
  obtain ⟨hs,hH⟩ := valid hn hi
  refine ⟨⟨hs,?_,?_,?_,fun _ hq => (rates (sw:=sw) hq).2.2.1,fun _ hq => (rates (sw:=sw) hq).2.2.2⟩,hH⟩
  · intro q hq
    exact ⟨anchor N i q,AlignedCube.ofFiber (fun _ hu => (mem_cellsAt hu).1)
      (fun _ hu => leftBand hs' hu) (mem_filter.mp hq).1 _ _⟩
  · exact fun _ _ => AlignedCube.patch_key _ _ _ _ _ _
  · intro q hq j hj
    exact admissible (zero_lt_one.trans_le hs.one) (rates (sw:=sw) hq).1 (rates (sw:=sw) hq).2.1 hj

theorem rangesLong (hs' : Side.long = true) (sw : Bool) (hn : 5 ≤ n) (N : ℕ) (J A : ℕ → ℕ) :
    LongFirstArcs.Ranges (row sw N J A) (large N n).card N n := by
  intro i hi
  obtain ⟨hs,hH⟩ := valid hn hi
  refine ⟨⟨hs,?_,?_,?_,fun _ hq => (rates (sw:=sw) hq).2.2.1,fun _ hq => (rates (sw:=sw) hq).2.2.2⟩,hH⟩
  · intro q hq
    exact ⟨anchor N i q,LongFirstArcs.ofFiber (fun _ hu => (mem_cellsAt hu).1)
      (fun _ hu => rightBand hs' hu) (mem_filter.mp hq).1 _ _⟩
  · exact fun _ _ => AlignedCube.patch_key _ _ _ _ _ _
  · intro q hq j hj
    exact admissible (zero_lt_one.trans_le hs.one) (rates (sw:=sw) hq).1 (rates (sw:=sw) hq).2.1 hj

/-- An estimate for actual reconstructed terms, using the canonical split
ranges and cube partition. J and A are arbitrary transverse and angular
truncation indices per split range. -/
theorem critical (n : ℕ) (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ (sw : Bool) (tree : Tape.Tree) (J A : ℕ → ℕ),
      cost (row sw N J A) (large N n).card N n P tree ≤ C*(N:ℝ)^((6:ℝ)/7) := by
  cases hs : Side.long with
  | false =>
    obtain ⟨C,hC,h⟩ := CriticalArcs.main n
    exact ⟨C,hC,fun hN hp sw tree J A => h hN hp (ranges hs sw hn _ J A) tree⟩
  | true =>
    obtain ⟨C,hC,h⟩ := LongFirstArcs.main n
    exact ⟨C,hC,fun hN hp sw tree J A => h hN hp (rangesLong hs sw hn _ J A) tree⟩

end Canonical
