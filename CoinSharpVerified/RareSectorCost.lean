import RareSectorLift

/-! Kernel bounds for the complete symmetry sum at an arbitrary source.
Only bounds on the two original torus multipliers are required. -/
noncomputable section
namespace RareSector
open MeasureTheory Reconstruction Finset Localization Oscillatory IntegerCounts
open AngularCount (tau)
open RareRoot (Rates Scale)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {a b x y S B : ℝ} {n j : ℕ} {f g : ℕ → ℝ → ℂ}
  {M G : Torus → ℂ} {N : ℕ} {E : Finset Cell} {tree : Tape.Tree} {z : Point}

/-- Testing reconstruction against a single site isolates one
coefficient of the inverse Fourier transform. -/
theorem single (hi : Integrable M) (p : Point) :
    restore centered M {0} (fun _ => 1) p = kernel centered M p := by
  rw [convolution _ _ _ _ hi]
  simp

theorem kernel_add (hi : Integrable M) (hj : Integrable G) (p : Point) :
    kernel centered (fun s => M s + G s) p = kernel centered M p + kernel centered G p := by
  have hm : Integrable (fun s => M s + G s) := hi.add hj
  rw [← single hm,← single hi,← single hj]
  unfold restore
  simp_rw [add_mul]
  exact integral_add (BandRestore.integrable_weighted hi _ _ _)
    (BandRestore.integrable_weighted hj _ _ _)

theorem branch_bound (sw : Bool) (h : Rates a b x y) (hs : Scale a (tau n) S)
    (hf : Family n f) (p : Point) :
    ‖kernel centered (branch sw x y S n f) p‖ ≤
      32 * ∑ j ∈ range n, ‖kernel centered (mult sw x y S (tau j) (f j)) p‖ := by
  rw [← single (branch_integrable sw h hs hf)]
  have hi (j : ℕ) (hj : j ∈ range n) := hf.integrable sw h hs (mem_range.mp hj)
  apply (SectorCover.regular_restore (M:=fun j => mult sw x y S (tau j) (f j)) hi
    (fun _ _ => real _ _ _ _ _ _) {0} (fun _ => 1) p).trans_eq
  exact congrArg (32 * ·) (sum_congr rfl fun j hj => congrArg norm (single (hi j hj) p))

theorem kernel_bound (h : Rates a b x y) (hs : Scale a (tau n) S)
    (hf : Family n f) (hg : Family n g) (p : Point) :
    ‖kernel centered (regular x y S n f g) p‖ ≤
      32 * ∑ j ∈ range n, ‖kernel centered (mult false x y S (tau j) (f j)) p‖ +
      32 * ∑ j ∈ range n, ‖kernel centered (mult true x y S (tau j) (g j)) p‖ := by
  unfold regular
  rw [kernel_add (branch_integrable false h hs hf) (branch_integrable true h hs hg)]
  exact (norm_add_le _ _).trans (add_le_add (branch_bound false h hs hf p)
    (branch_bound true h hs hg p))

def policy (N : ℕ) (tree : Tape.Tree) (E : Finset Cell) (z : Point) (M : Torus → ℂ) :=
  ∑ u ∈ E, fraction tree N u * ‖kernel centered M (embed u-z)‖

theorem cost (h : Rates a b x y) (hs : Scale a (tau n) S)
    (hf : Family n f) (hg : Family n g) (N : ℕ) (tree : Tape.Tree) (E : Finset Cell) (z : Point) :
    policy N tree E z (regular x y S n f g) ≤
      32 * ∑ j ∈ range n, policy N tree E z (mult false x y S (tau j) (f j)) +
      32 * ∑ j ∈ range n, policy N tree E z (mult true x y S (tau j) (g j)) := by
  unfold policy
  rw [sum_comm (s:=range n),sum_comm (s:=range n),mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← mul_sum,← mul_sum,mul_left_comm (32:ℝ),mul_left_comm (32:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (kernel_bound h hs hf hg _) (fractionNonneg _ _ _)

theorem policy_bound (h : Rates a b x y) (hs : Scale a (tau n) S)
    (hf : Family n f) (hg : Family n g)
    (hc : ∀ (sw : Bool) (j : ℕ), j < n →
        policy N tree E z (mult sw x y S (tau j) (if sw then g j else f j)) ≤ B) :
    policy N tree E z (regular x y S n f g) ≤ 64*n*B := by
  apply (cost h hs hf hg N tree E z).trans
  have hw (sw : Bool) := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range n) fun j hj => hc sw j (mem_range.mp hj)) (by norm_num : (0:ℝ) ≤ 32)
  apply (add_le_add (hw false) (hw true)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end RareSector
