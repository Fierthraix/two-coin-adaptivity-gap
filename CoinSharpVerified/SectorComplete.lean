import SectorBridge
import EndKernel
import CubeTest

/-!
Exact torus multiplier on a selected cube, with both active shell sums,
the complementary sheared sums, and the angular end rectangles. The error
uses input mass at the deletion radius. All cost inequalities here apply
to one cube, without any hypothesis on the size of the surrounding grid.
-/
noncomputable section
namespace SectorComplete
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction MeasureTheory
open SplitScale Canonical Realize Comparison WindowCost
open AngularCount (tau)
open SectorBridge (scale omitted)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def endPart (N : ℕ) (A : ℕ → ℕ) (i : ℕ) (q : Point) :=
  EndGeometry.ends (A i) (a N i q) (b N i q)

def multiplier (N : ℕ) (J A : ℕ → ℕ) (i : ℕ) (q : Point) (s : Torus) :=
  SectorCost.criticalPart N J A i q s + omitted N J A i q s + endPart N A i q s

variable {N n D i : ℕ} {J A : ℕ → ℕ} {q : Point} {P : Pair D} {tree : Tape.Tree}

omit side in
theorem scale_pos (hn : 5 ≤ n) (hi : i < (large N n).card) (J : ℕ → ℕ) :
    0 < scale N J i :=
  div_pos (zero_lt_one.trans_le (valid hn hi).1.one) (by positivity)

omit side in
theorem turns {k : ℕ} (hh : tau k ≤ 1/16) : 1 ≤ k := by
  cases k
  · norm_num [tau] at hh
  · exact Nat.succ_pos _

theorem integrable (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) :
    Integrable (multiplier N J A i q) :=
  ((SectorCost.integrable hn hi hq J A).add
    (SectorBridge.integrable hq (scale_pos hn hi J) hs)).add (EndKernel.ends_integrable _ _ _)

theorem norm_bound (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) (hh : tau (A i) ≤ 1/16)
    (s : Torus) : ‖multiplier N J A i q s‖ ≤ 1 := by
  have h := CubeTest.regular hq
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _)
    (EndGeometry.end_bound (a:=a N i q) (b:=b N i q) hh h.ha h.hb s)).trans
  exact SectorBridge.norm_bound hq (scale_pos hn hi J) hs (turns hh) s

theorem plateau (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) (hh : tau (A i) ≤ 1/16)
    (s : Torus) (hz : 100000 * scale N J i *
      ‖symbol (character centered s) (weights (a N i q) (b N i q))‖ ≤ 1) :
    multiplier N J A i q s = 1 := by
  have h := CubeTest.regular hq
  have hp := scale_pos hn hi J
  have hsmall : SectorCover.Small (a N i q) (b N i q) (scale N J i) s := by
    rw [SectorCover.Small,le_div_iff₀ (by positivity),mul_comm]
    exact hz
  have ht : 1/(100000 * scale N J i) ≤ tau (A i)^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [MatchedRoot.scaleAt hp hs (le_refl (A i))]
  rw [multiplier,endPart,EndGeometry.plateau (a:=a N i q) (b:=b N i q) hh h.ha h.hb ht hsmall]
  exact SectorBridge.plateau hq hp hs (turns hh) hsmall

def inputMass (N n i : ℕ) (q : Point) (P : Pair D) :=
  ∑ z ∈ input (CubeTest.patches N i q) (m N i) n, |U N P z|

def err (N n i : ℕ) (q : Point) (P : Pair D) (J : ℕ → ℕ) :=
  2 * ((100000 * scale N J i / m N i)^n *
    (constant n (AlignedCube.L n) (2^n) * (2*(n:ℝ)+1)^3 * inputMass N n i q P))

def weight (N i : ℕ) (q : Point) (tree : Tape.Tree) :=
  ∑ u ∈ box N i q, fraction tree N u

theorem evaluation (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) (hh : tau (A i) ≤ 1/16)
    {u : Cell} (hu : u ∈ box N i q) (P : Pair D) :
    ‖evaluate N n i q P (multiplier N J A i q) u - ↑(U N P (embed u))‖ ≤
      err N n i q P J := by
  have h := CubeTest.regular hq
  have hw := (valid hn hi).1
  have hp := scale_pos hn hi J
  have hy : ∀ y ∈ input (CubeTest.patches N i q) (m N i) n,
      Aligned N (a N i q) (b N i q) (m N i) (AlignedCube.L n) y :=
    fun _ hmem => h.aligned hw hmem
  unfold err
  nth_rw 1 [show (2:ℝ) = 1+1 by norm_num]
  exact Reconstruction.reconstruction centered (bias₁ P) (bias₂ P) (IntegerCounts.coeff N P)
    (CubeTest.patches N i q) (by positivity : 0 ≤ 100000 * scale N J i)
    hw.width.m0 hw.width.L0 (a:=a N i q) (b:=b N i q) h.ha h.hb hy
    (integrable hn hi hq hs).aestronglyMeasurable (norm_bound hn hi hq hs hh)
    (plateau hn hi hq hs hh) (embed u) (mem_image_of_mem embed hu)

theorem error_mass (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) (hh : tau (A i) ≤ 1/16) :
    mass N n i q P tree (fun s => 1 - multiplier N J A i q s) ≤
      weight N i q tree * err N n i q P J := by
  unfold WindowCost.mass weight
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  have hu' : evaluate N n i q P (fun _ => 1) u = ↑(U N P (embed u)) :=
    restore_one centered (valid hn hi).1.width.m0 _ _ _ _ (mem_image_of_mem embed hu)
  have h := evaluation hn hi hq hs hh hu P
  rw [← hu',norm_sub_rev] at h
  unfold evaluate restore at h ⊢
  simp_rw [sub_mul]
  rw [integral_sub (BandRestore.integrable_weighted (integrable_const (1:ℂ)) _ _ _)
    (BandRestore.integrable_weighted (integrable hn hi hq hs) _ _ _)]
  exact h

theorem mass_bound (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) :
    WindowCost.mass N n i q P tree (multiplier N J A i q) ≤
      WindowCost.mass N n i q P tree (SectorCost.criticalPart N J A i q) +
      WindowCost.mass N n i q P tree (omitted N J A i q) +
      WindowCost.mass N n i q P tree (endPart N A i q) := by
  have hc := SectorCost.integrable hn hi hq J A
  have hu := SectorBridge.integrable hq (scale_pos hn hi J) hs
  have he : Integrable (endPart N A i q) := EndKernel.ends_integrable _ _ _
  exact (mass_add (hM := hc.add hu) he).trans (add_le_add (mass_add hc hu) le_rfl)

/-- Cost of one selected cube with no residual transform hypothesis. -/
theorem cost (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hs : 1700 / √(scale N J i) ≤ tau (A i)) (hh : tau (A i) ≤ 1/16) :
    (∑ u ∈ box N i q, fraction tree N u * |U N P (embed u)|) ≤
      WindowCost.mass N n i q P tree (SectorCost.criticalPart N J A i q) +
      WindowCost.mass N n i q P tree (omitted N J A i q) +
      WindowCost.mass N n i q P tree (endPart N A i q) +
      weight N i q tree * err N n i q P J := by
  exact (WindowCost.reconstruction (valid hn hi).1.width.m0 (integrable hn hi hq hs)).trans
    (add_le_add (mass_bound hn hi hq hs) (error_mass hn hi hq hs hh))

end SectorComplete
