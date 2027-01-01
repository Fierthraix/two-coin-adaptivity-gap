import RadialIntegral

/-!
Finite convolution for the regular torus band. Each power of the centered
symbol transfers to the localized source array. After taking absolute
values the annular costs can be summed pointwise at each source.
-/
noncomputable section
namespace BandRestore
open Reconstruction RadialIntegral Localization MeasureTheory Finset

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {m n j J : ℕ} {t l μ H : ℝ}

theorem order_le (j : ℕ) (g : Bool) : Annuli.m j g ≤ 5 := by
  unfold Annuli.m ProfilesFixed.order
  split_ifs <;> omega

theorem integrable_weighted {M : Torus → ℂ} (hM : Integrable M)
    (s : Finset Point) (f : Arr) (x : Point) :
    Integrable (fun w => M w * (character centered w x * transform (character centered w) s f)) := by
  have hc := continuous_weighted centered s f x
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hM.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun w => hB w (Set.mem_univ _)))

/-- Linearity for the finite signed sum. Each term is integrable. -/
theorem split (h : Annuli.Valid t l μ H J) (a b : ℝ) (s : Finset Point)
    (f : Arr) (x : Point) :
    restore centered (band t l μ H a b J) s f x =
      ∑ j ∈ range (J+1),
        (restore centered (term t l μ H a b j false) s f x -
         restore centered (term t l μ H a b j true) s f x) := by
  have hi (j : ℕ) (hj : j ∈ range (J+1)) (g : Bool) :=
    integrable_weighted (term_integrable (h.sub (Nat.le_of_lt_succ (mem_range.mp hj))) g a b)
      s f x
  unfold restore band
  simp only [sum_mul,sub_mul]
  rw [integral_finsetSum]
  · exact sum_congr rfl (fun j hj => integral_sub (hi j hj false) (hi j hj true))
  · exact fun j hj => (hi j hj false).sub (hi j hj true)

/-- Transfer of each power to the masked source, retaining its H-factor. -/
theorem transfer (hm : 0 < m) (hn : 5 ≤ n) (t l μ H a b : ℝ) (j : ℕ) (g : Bool)
    (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (term t l μ H a b j g) (output s m n)
      (fun y => mask m n s y * f y) x =
      (H:ℂ)^Annuli.m j g * restore centered (mult t l μ H j g) (output s m n)
        (power (weights a b) (Annuli.m j g) (fun y => mask m n s y * f y)) x := by
  rw [← move_power centered _ s f (weights a b) hm ((order_le j g).trans hn)]
  unfold restore term
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  dsimp only
  rw [mul_pow]
  ring

theorem convolve (h : Annuli.Valid t l μ H j) (hm : 0 < m) (hn : 5 ≤ n)
    (a b : ℝ) (g : Bool) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (term t l μ H a b j g) (output s m n)
      (fun y => mask m n s y * f y) x =
      ∑ y ∈ output s m n,
        (H:ℂ)^Annuli.m j g *
          ↑(power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y) *
          Reconstruction.kernel centered (mult t l μ H j g) (x-y) := by
  rw [transfer hm hn,convolution centered _ _ _ (mult_integrable h g),mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem haar_le : ((2*Real.pi)^3)⁻¹ ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))

theorem mult_le (h : Annuli.Valid t l μ H j) (g : Bool) (q : Point) :
    ‖Reconstruction.kernel centered (mult t l μ H j g) q‖ ≤
      ‖Annuli.K t l μ H (Centered.X q) (Centered.Y q) (Centered.d q) j g‖ := by
  rw [mult_norm h]
  exact mul_le_of_le_one_left (norm_nonneg _) haar_le

theorem term_bound (h : Annuli.Valid t l μ H j) (hm : 0 < m) (hn : 5 ≤ n)
    (a b : ℝ) (g : Bool) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (term t l μ H a b j g) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.X (x-y)) (Centered.Y (x-y)) (Centered.d (x-y)) j g‖ := by
  rw [convolve h hm hn]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y _
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg h.hH.le,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mult_le h g (x-y))
    (mul_nonneg (pow_nonneg h.hH.le _) (abs_nonneg _))

/-- Regular-band reconstruction in source-first order. The two values
    of g refer to the two consecutive deletion powers. -/
theorem bound (h : Annuli.Valid t l μ H J) (hm : 0 < m) (hn : 5 ≤ n)
    (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (band t l μ H a b J) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n, ∑ j ∈ range (J+1), ∑ g : Bool,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.X (x-y)) (Centered.Y (x-y)) (Centered.d (x-y)) j g‖ := by
  rw [split h,sum_comm (s := output s m n)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  have hv := h.sub (Nat.le_of_lt_succ (mem_range.mp hj))
  apply (norm_sub_le _ _).trans
  simp only [Fintype.sum_bool,sum_add_distrib]
  rw [add_comm]
  exact add_le_add (term_bound hv hm hn a b true s f x) (term_bound hv hm hn a b false s f x)

end BandRestore
