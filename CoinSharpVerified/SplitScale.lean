import CriticalArcs
import MatchedRoot
import LongFirstBudget
import TapeSymmetry

/-! Canonical split bands and admissible angles. -/
noncomputable section
namespace SplitScale
open Real Localization IntegerCounts AlignedCube Charges Oscillatory AngularCount Finset

def H (N i : ℕ) := √((N:ℝ) / 2^(i+1))

def large (N n : ℕ) :=
  (range N).filter (fun i => L n ≤ H N i)

def m (N i : ℕ) := ⌊H N i / 2⌋₊

variable {N n i j : ℕ}

theorem antitone (N : ℕ) : Antitone (H N) := by
  intro i j hij
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij))

theorem large_eq (N n : ℕ) : large N n = range (large N n).card := by
  apply eq_of_subset_of_card_le _ (by rw [card_range])
  intro j hj
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  rw [mem_range]
  have hs : range (j+1) ⊆ large N n := by
    apply range_subset.mpr
    intro i hi
    have hi' := Nat.le_of_lt_succ hi
    exact mem_filter.mpr ⟨mem_range.mpr (hi'.trans_lt (mem_range.mp hj)),
      h.trans (antitone N hi')⟩
  simpa only [card_range,Nat.succ_le_iff] using card_le_card hs

theorem valid (hn : 5 ≤ n) (hi : i < (large N n).card) :
    AlignedCube.Scale (m N i) n (H N i) ∧ H N i ^ 2 ≤ (N:ℝ)/2^i := by
  have hs : i ∈ large N n := (large_eq N n).symm ▸ mem_range.mpr hi
  refine ⟨AlignedCube.Scale.floor hn (mem_filter.mp hs).2,?_⟩
  rw [H,sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i))

class Side where
  long : Bool

def oriented (N : ℕ) (u : Cell) : Prop :=
  1/20 ≤ TapeSymmetry.firstRate u ∧ TapeSymmetry.firstRate u ≤ TapeSymmetry.secondRate N u ∧
  TapeSymmetry.secondRate N u ≤ 1-TapeSymmetry.firstRate u

section
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]

def length (N : ℕ) (u : Cell) := if Side.long then N-u.1 else u.1

def goodCell (N i : ℕ) (u : Cell) : Prop :=
  u.1 ≤ N ∧ H N i ^ 2 ≤ (u.1:ℝ) ∧ H N i ^ 2 ≤ ((N-u.1:ℕ):ℝ) ∧
    (length N u:ℝ) < 2*H N i^2 ∧ oriented N u

open scoped Classical in
def cellsAt (N i : ℕ) := (cells N).filter (goodCell N i)

open scoped Classical in
theorem cellsAt_iff {u : Cell} :
    u ∈ cellsAt N i ↔ u ∈ cells N ∧ goodCell N i u := mem_filter

theorem mem_cellsAt {u : Cell} (hu : u ∈ cellsAt N i) : u ∈ cells N ∧ goodCell N i u :=
  cellsAt_iff.mp hu

theorem leftBand (h : Side.long = false) {u : Cell} (hu : u ∈ cellsAt N i) :
    AlignedCube.Band N (H N i) u := by
  obtain ⟨_,hN,hk,hl,hh,_⟩ := mem_cellsAt hu
  exact ⟨hN,hk,hl,by simpa only [length,h,ite_false,Bool.false_eq_true] using hh.le⟩

theorem rightBand (h : Side.long = true) {u : Cell} (hu : u ∈ cellsAt N i) :
    LongFirstArcs.Band N (H N i) u := by
  obtain ⟨_,hN,hk,hl,hh,_⟩ := mem_cellsAt hu
  exact ⟨hN,hk,hl,by simpa only [length,h,ite_true] using hh.le⟩

theorem split_disjoint (h : i < j) : Disjoint (cellsAt N i) (cellsAt N j) := by
  rw [disjoint_left]
  intro u hi hj
  obtain ⟨_,_,h₁,h₂,_⟩ := mem_cellsAt hi
  have hk : H N i^2 ≤ (length N u:ℝ) := by
    unfold length
    split <;> assumption
  have hk' := (mem_cellsAt hj).2.2.2.2.1
  have hs : 2*H N j ^ 2 ≤ H N i ^ 2 := by
    unfold H
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity),pow_succ _ j,
      show ∀ x y : ℝ, 2 * (x / (y * 2)) = x/y from fun x y => by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) h)
  exact not_lt_of_ge (hs.trans hk) hk'

end

def angles (h y : ℝ) (J A : ℕ) := (range A).filter (fun j =>
  y ≤ tau j ∧ 2880000 ≤ (h/2^J) * tau j ^ 2)

theorem admissible {h x y : ℝ} {J A : ℕ} (hh : 0 < h)
    (hx : x ∈ Set.Icc 0 (9/10)) (hy : y ∈ Set.Icc 0 (9/10))
    (hj : j ∈ angles h y J A) :
    Annuli.Valid (tau j) x y h J := by
  obtain ⟨_,he,hs⟩ := mem_filter.mp hj
  have ht := SmoothPartition.tau_pos j
  refine ⟨ht,?_,hx,hy,he,hh,?_⟩
  · exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  · have hr : MatchedRoot.Scale (tau j) (h/2^J) := by unfold MatchedRoot.Scale; linarith
    exact hr.dyadic (by positivity) ht rfl le_rfl

theorem angles_eq {h y : ℝ} {J A : ℕ} (hh : 0 < h)
    (he : 1700 / √(h/2^J) ≤ tau A) :
    angles h y J A = (range A).filter (fun j => y ≤ tau j) := by
  ext j
  rw [angles,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h =>
    ⟨h.1,h.2,MatchedRoot.scaleAt (by positivity) he (mem_range.mp h.1).le⟩⟩

end SplitScale
