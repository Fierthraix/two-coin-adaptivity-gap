import TapeBox
import Score
import Transverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
A smooth version of the oscillatory estimate (6) in §3 of SharpUpper.md.
The real weight R y / (R² + y²) interpolates across the stationary region.
The cost of its derivative and the cost of the uncancelled term are both
controlled by variation of arctan (φ' / R).
-/
noncomputable section
namespace Oscillatory
open MeasureTheory
open scoped Real

/-- The regularized inverse phase derivative and its derivative along a curve. -/
def weight (R y : ℝ) : ℝ := R*y / (R^2 + y^2)
def speed (R y z : ℝ) : ℝ := R*z / (R^2 + y^2)
def weightSpeed (R y z : ℝ) : ℝ :=
  speed R y z * ((R^2 - y^2) / (R^2 + y^2))

variable {R C a b : ℝ} {v v' : ℝ → ℝ}

private theorem denPos (hR : 0 < R) (y : ℝ) : 0 < R^2+y^2 := by positivity

theorem weightBound (hR : 0 < R) (y : ℝ) : |weight R y| ≤ 1 := by
  rw [weight, abs_div, abs_of_pos (denPos hR y), div_le_iff₀ (denPos hR y), one_mul]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (R+y)], by nlinarith [sq_nonneg (R-y)]⟩

theorem weightSpeedBound (hR : 0 < R) (y z : ℝ) :
    |weightSpeed R y z| ≤ |speed R y z| := by
  rw [weightSpeed, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_div, abs_of_pos (denPos hR y), div_le_iff₀ (denPos hR y), one_mul]
  exact abs_sub_le_iff.mpr ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg R]⟩

theorem residualBound (hR : 0 < R) (y z L : ℝ) (hc : R^2 * L ≤ C * |z|) :
    |R - weight R y * y| * L ≤ C * |speed R y z| := by
  have hd := denPos hR y
  have h : R - weight R y * y = R * R^2 / (R^2+y^2) := by
    unfold weight
    field_simp
    ring
  rw [h, abs_of_pos (by positivity), speed, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hd]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc hR.le]

theorem weightDeriv (hR : 0 < R) {x : ℝ} (hv : HasDerivAt v (v' x) x) :
    HasDerivAt (fun t => weight R (v t)) (weightSpeed R (v x) (v' x)) x := by
  have h := (hv.const_mul R).div ((hasDerivAt_const x (R^2)).add (hv.pow 2))
    (denPos hR (v x)).ne'
  apply h.congr_deriv
  simp only [weightSpeed, speed, Pi.add_apply, Pi.pow_apply]
  have hd := denPos hR (v x)
  field_simp
  ring

theorem arctanDeriv (hR : 0 < R) {x : ℝ} (hv : HasDerivAt v (v' x) x) :
    HasDerivAt (fun t => Real.arctan (v t / R)) (speed R (v x) (v' x)) x := by
  apply (hv.div_const R).arctan.congr_deriv
  unfold speed
  have hd := denPos hR (v x)
  have hd' : 0 < 1 + (v x / R)^2 := by positivity
  field_simp

private theorem speedContinuous (hR : 0 < R)
    (hv : ContinuousOn v (Set.Icc a b)) (hv' : ContinuousOn v' (Set.Icc a b)) :
    ContinuousOn (fun x => speed R (v x) (v' x)) (Set.Icc a b) :=
  (hv'.const_mul R).div (continuousOn_const.add (hv.pow 2))
    (fun x _ => (denPos hR (v x)).ne')

theorem speedIntegral (hR : 0 < R) (hab : a ≤ b)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc a b))
    (hm : MonotoneOn v (Set.Icc a b) ∨ AntitoneOn v (Set.Icc a b)) :
    (∫ x in a..b, |speed R (v x) (v' x)|) ≤ π := by
  rcases hab.eq_or_lt with he|hlt
  · rw [he, intervalIntegral.integral_same]
    exact Real.pi_pos.le
  have hc : ContinuousOn v (Set.Icc a b) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun x => speed R (v x) (v' x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact speedContinuous hR hc hv'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.arctan (v t / R))
    (fun x hx => arctanDeriv hR (hv x ((Set.uIcc_of_le hab) ▸ hx))) hint
  have hd : ∀ x ∈ Set.Icc a b, derivWithin v (Set.Icc a b) x = v' x :=
    fun x hx => (hv x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt x hx)
  rcases hm with hm|hm
  · have e : (∫ x in a..b, |speed R (v x) (v' x)|) =
        ∫ x in a..b, speed R (v x) (v' x) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro x hx
      have hp : 0 ≤ v' x := (hd x hx) ▸ (hm.derivWithin_nonneg (x := x))
      exact abs_of_nonneg (div_nonneg (mul_nonneg hR.le hp) (denPos hR _).le)
    rw [e, hi]
    linarith [Real.arctan_lt_pi_div_two (v b/R), Real.neg_pi_div_two_lt_arctan (v a/R)]
  · have e : (∫ x in a..b, |speed R (v x) (v' x)|) =
        ∫ x in a..b, -speed R (v x) (v' x) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro x hx
      have hp : v' x ≤ 0 := (hd x hx) ▸ (hm.derivWithin_nonpos (x := x))
      exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hR.le hp) (denPos hR _).le)
    rw [e, intervalIntegral.integral_neg, hi]
    linarith [Real.arctan_lt_pi_div_two (v a/R), Real.neg_pi_div_two_lt_arctan (v b/R)]

/-- Piecewise monotonicity costs at most π per interval, including degenerate pieces. -/
theorem speedSum (hR : 0 < R) (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc (u 0) (u n)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1)))) :
    (∫ x in u 0..u n, |speed R (v x) (v' x)|) ≤ n * π := by
  have sub : ∀ k < n, Set.Icc (u k) (u (k+1)) ⊆ Set.Icc (u 0) (u n) :=
    fun k hk => Set.Icc_subset_Icc (hu (Nat.zero_le k)) (hu hk)
  have hc : ContinuousOn v (Set.Icc (u 0) (u n)) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hi : ∀ k < n, IntervalIntegrable (fun x => |speed R (v x) (v' x)|)
      volume (u k) (u (k+1)) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hu (Nat.le_succ _))]
    exact (speedContinuous hR hc hv').abs.mono (sub k hk)
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi]
  refine le_trans (Finset.sum_le_card_nsmul _ _ π ?_) ?_
  · intro k hk
    have ht := Finset.mem_range.mp hk
    exact speedIntegral hR (hu (Nat.le_succ k)) (fun x hx => hv x (sub k ht hx))
      (hv'.mono (sub k ht)) (hm k ht)
  · simp

/-- The boundary quantity in the smooth first-derivative argument. -/
def boundary (R θ y : ℝ) (A : ℂ) : ℂ :=
  Complex.exp (↑θ * Complex.I) * ((weight R y : ℂ) * A)

def boundaryDeriv (R θ y z : ℝ) (A A' : ℂ) : ℂ :=
  Complex.exp (↑θ * Complex.I) *
    (↑(weightSpeed R y z) * A + ↑(weight R y) * A' +
      (↑y * Complex.I) * (↑(weight R y) * A))

variable {φ : ℝ → ℝ} {f f' : ℝ → ℂ}

theorem boundaryHasDeriv (hR : 0 < R) {x : ℝ} (hφ : HasDerivAt φ (v x) x)
    (hv : HasDerivAt v (v' x) x) (hf : HasDerivAt f (f' x) x) :
    HasDerivAt (fun t => boundary R (φ t) (v t) (f t))
      (boundaryDeriv R (φ x) (v x) (v' x) (f x) (f' x)) x := by
  apply ((hφ.ofReal_comp.mul_const Complex.I).cexp.mul
    ((weightDeriv hR hv).ofReal_comp.mul hf)).congr_deriv
  simp only [boundaryDeriv, Pi.mul_apply]
  ring

theorem boundaryBound (hR : 0 < R) (θ y : ℝ) (A : ℂ) :
    ‖boundary R θ y A‖ ≤ ‖A‖ := by
  rw [boundary, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (weightBound hR y)

theorem boundaryError (hR : 0 < R) (θ y z : ℝ) (A A' : ℂ) (ha : ‖A‖ ≤ C)
    (hc : R^2 * ‖A‖ ≤ C * |z|) :
    ‖(↑R * Complex.I) * (Complex.exp (↑θ * Complex.I) * A) -
      boundaryDeriv R θ y z A A'‖ ≤ ‖A'‖ + (2*C) * |speed R y z| := by
  have e : (↑R * Complex.I) * (Complex.exp (↑θ * Complex.I) * A) -
        boundaryDeriv R θ y z A A' =
      Complex.exp (↑θ * Complex.I) *
        ((↑(R - weight R y*y) * Complex.I) * A -
          (↑(weightSpeed R y z) * A + ↑(weight R y) * A')) := by
    unfold boundaryDeriv
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (le_refl _) (norm_add_le _ _)).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have h1 := mul_le_mul (weightSpeedBound hR y z) ha (norm_nonneg _) (abs_nonneg _)
  have h2 := mul_le_of_le_one_left (norm_nonneg A') (weightBound hR y)
  linarith [residualBound hR y z ‖A‖ hc]

/-- An elementary integrated error estimate, with the two boundary terms retained. -/
theorem integralError {g G G' : ℝ → ℂ} {L : ℝ → ℝ} (hab : a ≤ b)
    (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x)
    (hg : IntervalIntegrable g volume a b)
    (hG' : IntervalIntegrable G' volume a b)
    (hL : IntervalIntegrable L volume a b)
    (he : ∀ x ∈ Set.Icc a b, ‖g x - G' x‖ ≤ L x) :
    ‖∫ x in a..b, g x‖ ≤ ‖G b‖ + ‖G a‖ + ∫ x in a..b, L x := by
  have h : ‖(∫ x in a..b, g x) - ∫ x in a..b, G' x‖ ≤ ∫ x in a..b, L x := by
    rw [← intervalIntegral.integral_sub hg hG']
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab (hg.sub hG').norm hL he)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hG x ((Set.uIcc_of_le hab) ▸ hx)) hG'] at h
  linarith [norm_sub_le (G b) (G a), norm_sub_norm_le (∫ x in a..b, g x) (G b - G a)]

private theorem boundaryDerivContinuous (hR : 0 < R)
    (hφ : ContinuousOn φ (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hv' : ContinuousOn v' (Set.Icc a b)) (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ContinuousOn (fun x => boundaryDeriv R (φ x) (v x) (v' x) (f x) (f' x))
      (Set.Icc a b) := by
  have hw : ContinuousOn (fun x => weight R (v x)) (Set.Icc a b) :=
    (hv.const_mul R).div (continuousOn_const.add (hv.pow 2))
      (fun x _ => (denPos hR (v x)).ne')
  have hw' : ContinuousOn (fun x => weightSpeed R (v x) (v' x)) (Set.Icc a b) :=
    (speedContinuous hR hv hv').mul ((continuousOn_const.sub (hv.pow 2)).div
      (continuousOn_const.add (hv.pow 2)) (fun x _ => (denPos hR (v x)).ne'))
  have hwc := Complex.continuous_ofReal.comp_continuousOn hw
  have hvc := Complex.continuous_ofReal.comp_continuousOn hv
  have hwc' := Complex.continuous_ofReal.comp_continuousOn hw'
  exact ((Complex.continuous_ofReal.comp_continuousOn hφ).mul_const Complex.I).cexp.mul
    (((hwc'.mul hf).add (hwc.mul hf')).add ((hvc.mul_const Complex.I).mul (hwc.mul hf)))

/-- The smooth van der Corput bound without a monotonicity assumption.
The last integral measures the variation of the regularized phase angle. -/
theorem smoothBound (hR : 0 < R) (hab : a ≤ b)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (ha : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C)
    (hc : ∀ x ∈ Set.Icc a b, R^2 * ‖f x‖ ≤ C * |v' x|) :
    R * ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤
      2*C + (∫ x in a..b, ‖f' x‖) + (2*C) * ∫ x in a..b, |speed R (v x) (v' x)| := by
  have cφ : ContinuousOn φ (Set.Icc a b) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Set.Icc a b) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have ii : ∀ {E : Type} [NormedAddCommGroup E] {g : ℝ → E},
      ContinuousOn g (Set.Icc a b) → IntervalIntegrable g volume a b := by
    intro E _ g h
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hi : IntervalIntegrable (fun x => Complex.exp (↑(φ x) * Complex.I) * f x)
      volume a b := ii (((Complex.continuous_ofReal.comp_continuousOn cφ).mul_const
        Complex.I).cexp.mul cf)
  have h₁ := ii hf'.norm
  have h₂ := (ii (speedContinuous hR cv hv').abs).const_mul (2*C)

  have hd : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => boundary R (φ x) (v x) (f x))
      (boundaryDeriv R (φ x) (v x) (v' x) (f x) (f' x)) x :=
    fun x hx => boundaryHasDeriv (φ := φ) (v := v) (v' := v') (f := f) (f' := f')
      hR (hφ x hx) (hv x hx) (hf x hx)
  have hii := ii (boundaryDerivContinuous hR cφ cv hv' cf hf')
  have hi₂ := hi.const_mul (↑R * Complex.I)
  have hi₃ := h₁.add h₂
  have herr : ∀ x ∈ Set.Icc a b, ‖(↑R * Complex.I) * (Complex.exp (↑(φ x) * Complex.I) * f x) -
      boundaryDeriv R (φ x) (v x) (v' x) (f x) (f' x)‖ ≤ ‖f' x‖ + 2*C * |speed R (v x) (v' x)| :=
    fun x hx => boundaryError hR (φ x) (v x) (v' x) (f x) (f' x) (ha x hx) (hc x hx)
  have e := integralError hab hd hi₂ hii hi₃ herr
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR, Complex.norm_I, mul_one,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul] at e
  have eb := (boundaryBound hR (φ b) (v b) (f b)).trans (ha b (Set.right_mem_Icc.mpr hab))
  have ea := (boundaryBound hR (φ a) (v a) (f a)).trans (ha a (Set.left_mem_Icc.mpr hab))
  linarith only [e, eb, ea]

/-- Van der Corput estimate allowing the curvature to vanish. The amplitude must
decay where the curvature is small. No bound on the length of the interval is
needed. -/
theorem oscillatory (hR : 0 < R) (hC : 0 ≤ C)
    (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc (u 0) (u n)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (hf : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (u 0) (u n)))
    (ha : ∀ x ∈ Set.Icc (u 0) (u n), ‖f x‖ ≤ C)
    (hc : ∀ x ∈ Set.Icc (u 0) (u n), R^2 * ‖f x‖ ≤ C * |v' x|) :
    R * ‖∫ x in u 0..u n, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤
      2*C * (1 + n * π) + ∫ x in u 0..u n, ‖f' x‖ := by
  have bnd := smoothBound hR (hu (Nat.zero_le n)) hφ hv hv' hf hf' ha hc
  have sp := mul_le_mul_of_nonneg_left (speedSum hR u n hu hv hv' hm)
    (show 0 ≤ 2*C by positivity)
  linarith only [bnd, sp]

theorem trivialBound (hab : a ≤ b)
    (hφ : ContinuousOn φ (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b))
    (ha : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤ (b-a)*C := by
  have hi : IntervalIntegrable (fun x => Complex.exp (↑(φ x) * Complex.I) * f x)
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact ((Complex.continuous_ofReal.comp_continuousOn hφ).mul_const Complex.I).cexp.mul hf
  have he : (∫ _x in a..b, C) = (b-a)*C := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  rw [← he]
  apply intervalIntegral.integral_mono_on hab hi.norm intervalIntegrable_const
  intro x hx
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ha x hx

private theorem combineScales {J V Q K : ℝ} (n : ℕ) (hJ : 0 < J) (hV : 0 ≤ V)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (h₀ : K ≤ V)
    (h₁ : 1 ≤ Q → (√Q / J) * K ≤ 2*(V/J) * (1+n*π) + V/J) :
    K ≤ (4+2*n*π) * V / √(1+Q) := by
  have hh : 0 < √(1+Q) := by positivity
  apply (le_div_iff₀ hh).mpr
  by_cases h : 1 ≤ Q
  · have e : √(1+Q) ≤ 1 + √Q := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1+Q by positivity),
        Real.sq_sqrt hQ, Real.sqrt_nonneg Q, hh]
    have h₂ := h₁ h
    field_simp at h₂
    nlinarith only [h₀, h₂, mul_le_mul_of_nonneg_left e hK]
  · have e : √(1+Q) ≤ 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1+Q by positivity)]
    have hx : 0 ≤ (2*(n:ℝ)*π)*V := by positivity
    nlinarith only [h₀, hV, hx, mul_le_mul_of_nonneg_left e hK]

/-- Normalized estimate (6) of SharpUpper.md. The scale J bounds the chart
length, V controls the amplitude and its variation after normalization, and
Q is the dimensionless curvature scale. The cancellation hypothesis is only
needed when Q ≥ 1. The count n is the number of monotonicity pieces. -/
theorem chartBound {J V Q : ℝ} (hJ : 0 < J) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ J)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc (u 0) (u n)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (hf : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (u 0) (u n)))
    (ha : ∀ x ∈ Set.Icc (u 0) (u n), ‖f x‖ ≤ V/J)
    (htv : (∫ x in u 0..u n, ‖f' x‖) ≤ V/J)
    (hc : 1 ≤ Q → ∀ x ∈ Set.Icc (u 0) (u n), Q * ‖f x‖ ≤ V * J * |v' x|) :
    ‖∫ x in u 0..u n, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤
      (4+2*n*π) * V / √(1+Q) := by
  apply combineScales n hJ hV hQ (norm_nonneg _)
  · have cφ : ContinuousOn φ (Set.Icc (u 0) (u n)) :=
      fun x hx => (hφ x hx).continuousAt.continuousWithinAt
    have cf : ContinuousOn f (Set.Icc (u 0) (u n)) :=
      fun x hx => (hf x hx).continuousAt.continuousWithinAt
    apply (trivialBound (hu (Nat.zero_le _)) cφ cf ha).trans
    apply (mul_le_mul_of_nonneg_right hlen (div_nonneg hV hJ.le)).trans
    exact (mul_div_cancel₀ V hJ.ne').le
  · intro h
    have hr : 0 < √Q / J := div_pos (Real.sqrt_pos_of_pos (by linarith)) hJ
    have hh : ∀ x ∈ Set.Icc (u 0) (u n), (√Q/J)^2 * ‖f x‖ ≤ (V/J) * |v' x| := by
      intro x hx
      rw [div_pow, Real.sq_sqrt hQ]
      field_simp
      linarith only [hc h x hx]
    exact (oscillatory hr (div_nonneg hV hJ.le) u n hu hφ hv hv' hm hf hf' ha hh).trans
      (add_le_add (le_refl _) htv)

/-- Fourier integral in two transverse coordinates. The first integration
variable s points along the curvature direction. -/
def plane (g : ℝ → ℝ → ℂ) (ω η : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (↑(η*t) * Complex.I) *
    ∫ s : ℝ, Complex.exp (↑(ω*s) * Complex.I) * g t s

theorem planeMass (g : ℝ → ℝ → ℂ) (ω η : ℝ)
    (hi : Integrable (fun t : ℝ => ∫ s : ℝ, ‖g t s‖)) :
    ‖plane g ω η‖ ≤ ∫ t : ℝ, ∫ s : ℝ, ‖g t s‖ := by
  unfold plane
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi
  apply Filter.Eventually.of_forall
  intro t
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using
    norm_integral_le_integral_norm (fun s => Complex.exp (↑(ω*s) * Complex.I) * g t s)

/-- Exact slice cancellation gives a first moment bound in the curvature
direction, uniformly in the other Fourier variable. -/
theorem planeGain (g : ℝ → ℝ → ℂ) (ω η : ℝ)
    (hg : ∀ t, Integrable (g t))
    (hz : ∀ t, (∫ s, g t s) = 0)
    (hw : ∀ t, Integrable (fun s : ℝ => ‖s‖ * ‖g t s‖))
    (hi : Integrable (fun t : ℝ => ∫ s : ℝ, ‖s‖ * ‖g t s‖)) :
    ‖plane g ω η‖ ≤ 2 * |ω| * ∫ t : ℝ, ∫ s : ℝ, ‖s‖ * ‖g t s‖ := by
  unfold plane
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hi.const_mul _)
  apply Filter.Eventually.of_forall
  intro t
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hp : Continuous (fun s : ℝ => Complex.exp (↑(ω*s) * Complex.I)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul_const
      Complex.I).cexp
  have hphase := (hg t).bdd_mul (c := 1) hp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => (Complex.norm_exp_ofReal_mul_I (ω*s)).le)
  simpa only [Real.norm_eq_abs] using Transverse.lineGain (g t) ω (hg t) (hz t) (hw t) hphase

/-- Matrix-free coordinate verification of the projection used in §3.
Here (u,w) is e, (x,y) is z, the rows of B are (a,b),(c,d), and
(P,Q) are the second derivatives of the two graph coordinates. -/
theorem curvatureProjection (a b c d u w x y J L P Q : ℝ)
    (h₁ : a * (L*u) + b * (L*w) = J^2 * P)
    (h₂ : c * (L*u) + d * (L*w) = J^2 * Q) :
    L * (u*(a*x+c*y) + w*(b*x+d*y)) = J^2 * (x*P+y*Q) := by
  linear_combination x * h₁ + y * h₂

/-- Sufficient data for a single transverse plane. For the low-curvature
case Q < 1, neither a projection identity nor zero integrals are required. -/
structure PlaneControl (g : ℝ → ℝ → ℂ) (ω J V Q z : ℝ) : Prop where
  massInt : Integrable (fun t : ℝ => ∫ s : ℝ, ‖g t s‖)
  mass : (∫ t : ℝ, ∫ s : ℝ, ‖g t s‖) ≤ V/J
  cancellation : 1 ≤ Q →
    (∀ t, Integrable (g t)) ∧ (∀ t, (∫ s, g t s) = 0) ∧
    (∀ t, Integrable (fun s : ℝ => ‖s‖ * ‖g t s‖)) ∧
    Integrable (fun t : ℝ => ∫ s : ℝ, ‖s‖ * ‖g t s‖) ∧
    (∫ t : ℝ, ∫ s : ℝ, ‖s‖ * ‖g t s‖) ≤ V/(2*J) ∧
    ∃ D : ℝ, Q ≤ |D| ∧ D * ω = J^2 * z

theorem PlaneControl.gain {g : ℝ → ℝ → ℂ} {ω J V Q z : ℝ}
    (h : PlaneControl g ω J V Q z) (η : ℝ) (hJ : 0 < J) (hV : 0 ≤ V)
    (hQ : 1 ≤ Q) :
    Q * ‖plane g ω η‖ ≤ V * J * |z| := by
  obtain ⟨hg, hz, hw, hi, hm, D, hd, he⟩ := h.cancellation hQ
  have hω : Q * |ω| ≤ J^2 * |z| := by
    apply (mul_le_mul_of_nonneg_right hd (abs_nonneg ω)).trans
    rw [← abs_mul, he, abs_mul, abs_of_nonneg (sq_nonneg J)]
  have h' := (planeGain g ω η hg hz hw hi).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  calc
    _ ≤ Q * (2 * |ω| * (V / (2*J))) :=
      mul_le_mul_of_nonneg_left h' (by linarith)
    _ = (Q * |ω|) * (V/J) := by ring
    _ ≤ (J^2 * |z|) * (V/J) := mul_le_mul_of_nonneg_right hω (by positivity)
    _ = _ := by field_simp

/-- Oscillatory estimate (6) starting from transverse slice data. All fixed
Jacobian and longitudinal cutoff factors can be included in g. The remaining
analytic inputs are smoothness and variation of the integrated amplitude,
piecewise monotonicity of the phase derivative, and the explicit moment
and projection conditions in PlaneControl. -/
theorem kernelBound {J V Q : ℝ} (hJ : 0 < J) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ J)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc (u 0) (u n)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (g : ℝ → ℝ → ℝ → ℂ) (ω η : ℝ → ℝ)
    (hg : ∀ x ∈ Set.Icc (u 0) (u n), PlaneControl (g x) (ω x) J V Q (v' x))
    (hf : ∀ x ∈ Set.Icc (u 0) (u n),
      HasDerivAt (fun r => plane (g r) (ω r) (η r)) (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (u 0) (u n)))
    (htv : (∫ x in u 0..u n, ‖f' x‖) ≤ V/J) :
    ‖∫ x in u 0..u n, Complex.exp (↑(φ x) * Complex.I) * plane (g x) (ω x) (η x)‖ ≤
      (4+2*n*π) * V / √(1+Q) := by
  refine chartBound hJ hV hQ u n hu hlen hφ hv hv' hm hf hf' ?_ htv ?_
  · intro x hx
    exact (planeMass (g x) (ω x) (η x) (hg x hx).massInt).trans (hg x hx).mass
  · intro h x hx
    exact (hg x hx).gain (η x) hJ hV h

/-! ## Arbitrary transverse frequency decay with cancellation

The order N need not be fixed in advance. The estimates at the two endpoints
of a derivative chain suffice. No uniform integrability estimate on its
intermediate derivatives is needed.
-/

private theorem lineIBP (g g' : ℝ → ℂ) (ω : ℝ)
    (hd : ∀ s, HasDerivAt g (g' s) s) (h : Integrable g) (h' : Integrable g') :
    (∫ s : ℝ, Complex.exp (↑(ω*s) * Complex.I) * g' s) =
    -(↑ω * Complex.I) * ∫ s : ℝ, Complex.exp (↑(ω*s) * Complex.I) * g s := by
  let E := fun s : ℝ => Complex.exp (↑(ω*s) * Complex.I)
  let c : ℂ := ↑ω * Complex.I
  have de : ∀ s, HasDerivAt E (c * E s) s := by
    intro s
    have hω : HasDerivAt (fun x : ℝ => ω*x) ω s := by
      simpa using (hasDerivAt_id' s).const_mul ω
    exact (hω.ofReal_comp.mul_const Complex.I).cexp.congr_deriv (mul_comm _ _)
  have hm : AEStronglyMeasurable E volume :=
    (continuous_iff_continuousAt.mpr fun s => (de s).continuousAt).aestronglyMeasurable
  have hb : ∀ᵐ s ∂volume, ‖E s‖ ≤ 1 :=
    Filter.Eventually.of_forall fun s => (Complex.norm_exp_ofReal_mul_I (ω*s)).le
  have hi := h.bdd_mul hm hb
  have hi' : Integrable ((fun s => c * E s) * g) := by
    simpa only [Pi.mul_def, mul_assoc] using hi.const_mul c
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := E) (u' := fun s => c * E s) (v := g) (v' := g')
    (fun s _ => de s) (fun s _ => hd s) (h'.bdd_mul hm hb) hi' hi
  simp only [mul_assoc, integral_const_mul] at e
  rw [neg_mul]
  exact e

/-- Arbitrary transverse coordinates may be interchanged by Fubini. -/
theorem planeSwap (g : ℝ → ℝ → ℂ) (ω η : ℝ)
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) :
    plane g ω η = plane (fun t s => g s t) η ω := by
  let E := fun p : ℝ × ℝ =>
    Complex.exp (↑(η*p.1) * Complex.I) * Complex.exp (↑(ω*p.2) * Complex.I)
  have he : Continuous E := by
    unfold E
    fun_prop
  have hb : ∀ᵐ p ∂(volume.prod volume), ‖E p‖ ≤ 1 := by
    apply Filter.Eventually.of_forall
    intro p
    simp only [E, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have h := integral_integral_swap
    (f := fun t s => E (t,s) * g t s) (hg.bdd_mul he.aestronglyMeasurable hb)
  unfold plane
  trans (∫ t : ℝ, ∫ s : ℝ, E (t,s) * g t s)
  · simp only [E, mul_assoc, integral_const_mul]
  rw [h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only [E]
  ring

theorem planeDeriv (g g' : ℝ → ℝ → ℂ) (ω η : ℝ)
    (hd : ∀ t s, HasDerivAt (g t) (g' t s) s)
    (h : ∀ t, Integrable (g t)) (h' : ∀ t, Integrable (g' t)) :
    plane g' ω η = -(↑ω * Complex.I) * plane g ω η := by
  unfold plane
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [lineIBP _ _ _ (hd t) (h t) (h' t)]
  ring

/-- A derivative chain in the s direction. For t derivatives use the
transposed function. The product integral condition permits either order. -/
structure Chain (G : ℕ → ℝ → ℝ → ℂ) (N : ℕ) : Prop where
  prodInt : ∀ k ≤ N, Integrable (Function.uncurry (G k)) (volume.prod volume)
  lineInt : ∀ k ≤ N, ∀ t, Integrable (G k t)
  diff : ∀ k < N, ∀ t s, HasDerivAt (G k t) (G (k+1) t s) s

theorem Chain.normPlane {G : ℕ → ℝ → ℝ → ℂ} {N : ℕ} (h : Chain G N) (ω η : ℝ) :
    ‖plane (G N) ω η‖ = |ω|^N * ‖plane (G 0) ω η‖ := by
  have step : ∀ k ≤ N, ‖plane (G k) ω η‖ = |ω|^k * ‖plane (G 0) ω η‖ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' := (Nat.le_succ k).trans hk
      rw [planeDeriv (G k) (G (k+1)) ω η (h.diff k hk)
        (h.lineInt k hk') (h.lineInt (k+1) hk), norm_mul, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, ih hk', pow_succ]
      ring
  exact step N (le_refl _)

/-- Derivative data for each transverse axis. The estimates on plane G N and
the transpose of T N are imposed on the differentiated profiles themselves,
before oscillation. -/
structure RapidControl (g : ℝ → ℝ → ℂ) (ω J V Q z : ℝ) (N : ℕ) : Prop where
  raw : PlaneControl g ω J V Q z
  along : ∃ G : ℕ → ℝ → ℝ → ℂ, Chain G N ∧ G 0 = g ∧ PlaneControl (G N) ω J V Q z
  across : ∃ T : ℕ → ℝ → ℝ → ℂ, Chain T N ∧ T 0 = (fun t s => g s t) ∧
    PlaneControl (fun t s => T N s t) ω J V Q z

/-- Exact frequency recovery on the large transverse axis. -/
theorem RapidControl.recover {g : ℝ → ℝ → ℂ} {ω η J V Q z W : ℝ} {N : ℕ}
    (h : RapidControl g ω J V Q z N) (hW : 0 < W) (hw : W ≤ max 1 (max |ω| |η|)) :
    ∃ G : ℝ → ℝ → ℂ, PlaneControl G ω J V Q z ∧
      W^N * ‖plane g ω η‖ ≤ ‖plane G ω η‖ := by
  rcases le_max_iff.mp hw with h₀ | h₁
  · refine ⟨g, h.raw, mul_le_of_le_one_left (norm_nonneg _) ?_⟩
    simpa only [one_pow] using pow_le_pow_left₀ hW.le h₀ N
  rcases le_max_iff.mp h₁ with hω|hη
  · obtain ⟨G, hc, h₀, hi⟩ := h.along
    refine ⟨G N, hi, ?_⟩
    rw [hc.normPlane, h₀]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW.le hω N) (norm_nonneg _)
  · obtain ⟨T, hc, h₀, hi⟩ := h.across
    have hs := planeSwap (T 0) η ω (hc.prodInt 0 (Nat.zero_le N))
    rw [h₀] at hs
    refine ⟨fun t s => T N s t, hi, ?_⟩
    rw [← planeSwap (T N) η ω (hc.prodInt N le_rfl), hc.normPlane, h₀, hs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW.le hη N) (norm_nonneg _)

/-- Transverse rapid decay and curvature gain occur simultaneously. -/
theorem RapidControl.bounds {g : ℝ → ℝ → ℂ} {ω η J V Q z W : ℝ} {N : ℕ}
    (h : RapidControl g ω J V Q z N) (hW : 0 < W) (hw : W ≤ max 1 (max |ω| |η|))
    (hJ : 0 < J) (hV : 0 ≤ V) :
    ‖plane g ω η‖ ≤ (V / W^N)/J ∧
      (1 ≤ Q → Q * ‖plane g ω η‖ ≤ (V / W^N) * J * |z|) := by
  obtain ⟨G,hg,he⟩ := h.recover hW hw
  have hw' : 0 < W^N := by positivity
  constructor
  · have ha := he.trans ((planeMass G ω η hg.massInt).trans hg.mass)
    rw [div_right_comm, le_div_iff₀ hw', mul_comm]
    exact ha
  · intro hq
    have hc := (mul_le_mul_of_nonneg_left he (show 0 ≤ Q by linarith)).trans
      (hg.gain η hJ hV hq)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hw']
    linarith only [hc]

/-- Estimate (6) with simultaneous arbitrary transverse decay, as used in
§4.5. A lower bound W on max(1,|ω|,|η|) can be shared across a whole arc
even when the transverse coordinate axes rotate with the phase curvature. -/
theorem rapidKernelBound {J V Q W : ℝ} (hJ : 0 < J) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (N : ℕ) (hW : 0 < W) (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ J)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc (u 0) (u n)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (g : ℝ → ℝ → ℝ → ℂ) (ω η : ℝ → ℝ)
    (hw : ∀ x ∈ Set.Icc (u 0) (u n), W ≤ max 1 (max |ω x| |η x|))
    (hg : ∀ x ∈ Set.Icc (u 0) (u n), RapidControl (g x) (ω x) J V Q (v' x) N)
    (hf : ∀ x ∈ Set.Icc (u 0) (u n),
      HasDerivAt (fun r => plane (g r) (ω r) (η r)) (f' x) x)
    (hf' : ContinuousOn f' (Set.Icc (u 0) (u n)))
    (htv : (∫ x in u 0..u n, ‖f' x‖) ≤ (V/W^N)/J) :
    ‖∫ x in u 0..u n, Complex.exp (↑(φ x) * Complex.I) * plane (g x) (ω x) (η x)‖ ≤
      (4+2*n*π) * (V/W^N) / √(1+Q) := by
  refine chartBound hJ (div_nonneg hV (by positivity)) hQ u n hu hlen hφ hv hv' hm
    hf hf' ?_ htv ?_
  · exact fun x hx => ((hg x hx).bounds hW (hw x hx) hJ hV).1
  · exact fun h x hx => ((hg x hx).bounds hW (hw x hx) hJ hV).2 h

/-! ## Obtaining variation from longitudinal derivatives of the profiles -/

/-- Integrand of the transverse Fourier transform in the order (t,s). -/
def wave (g : ℝ → ℝ → ℂ) (ω η : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (↑(η*p.1) * Complex.I) *
    (Complex.exp (↑(ω*p.2) * Complex.I) * g p.1 p.2)

private theorem waveIntegral {g : ℝ → ℝ → ℂ} {ω η : ℝ}
    (h : Integrable (wave g ω η) (volume.prod volume)) :
    (∫ p : ℝ × ℝ, wave g ω η p ∂volume.prod volume) = plane g ω η := by
  rw [integral_prod _ h]
  simp only [wave, plane, integral_const_mul]

theorem waveNorm (g : ℝ → ℝ → ℂ) (ω η : ℝ) (p : ℝ × ℝ) :
    ‖wave g ω η p‖ = ‖g p.1 p.2‖ := by
  simp only [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem waveIntegrable {g : ℝ → ℝ → ℂ} (ω η : ℝ)
    (hi : Integrable (Function.uncurry g) (volume.prod volume)) :
    Integrable (wave g ω η) (volume.prod volume) := by
  have he : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (↑(η*p.1) * Complex.I) * Complex.exp (↑(ω*p.2) * Complex.I)) := by
    fun_prop
  have hb : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ‖Complex.exp (↑(η*p.1) * Complex.I) * Complex.exp (↑(ω*p.2) * Complex.I)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun p => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold wave
  simpa only [Function.uncurry, mul_assoc] using
    hi.bdd_mul he.aestronglyMeasurable hb

/-- The derivative profile includes both derivatives of the rotating
frequency coordinates. -/
def movingDerivative (g g' : ℝ → ℝ → ℂ) (ω' η' : ℝ) (t s : ℝ) : ℂ :=
  g' t s + ↑(ω'*s + η'*t) * Complex.I * g t s

theorem waveDerivative {g g' : ℝ → ℝ → ℝ → ℂ} {ω η : ℝ → ℝ} {ω' η' x : ℝ}
    (hω : HasDerivAt ω ω' x) (hη : HasDerivAt η η' x)
    (hg : ∀ t s, HasDerivAt (fun r => g r t s) (g' x t s) x) (p : ℝ × ℝ) :
    HasDerivAt (fun r => wave (g r) (ω r) (η r) p)
      (wave (movingDerivative (g x) (g' x) ω' η') (ω x) (η x) p) x := by
  have a := ((hη.mul_const p.1).ofReal_comp.mul_const Complex.I).cexp
  have b := ((hω.mul_const p.2).ofReal_comp.mul_const Complex.I).cexp
  apply (a.mul (b.mul (hg p.1 p.2))).congr_deriv
  simp only [wave, movingDerivative, Pi.mul_apply]
  push_cast
  ring

/-- Local hypotheses for differentiating a transverse Fourier integral.
The integrable majorant is only needed in a neighborhood of x and may
depend on the fixed external frequencies. -/
def PlaneMotion (g G : ℝ → ℝ → ℝ → ℂ) (ω η : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ (U : Set ℝ) (L : ℝ × ℝ → ℝ), U ∈ nhds x ∧ Integrable L (volume.prod volume) ∧
    (∀ r ∈ U, Integrable (Function.uncurry (g r)) (volume.prod volume)) ∧
    (∀ r ∈ U, Integrable (Function.uncurry (G r)) (volume.prod volume)) ∧
    (∀ p : ℝ × ℝ, ∀ r ∈ U, ‖G r p.1 p.2‖ ≤ L p) ∧
    (∀ p : ℝ × ℝ, ∀ r ∈ U, HasDerivAt (fun y => wave (g y) (ω y) (η y) p)
      (wave (G r) (ω r) (η r) p) r) ∧
    (∀ p : ℝ × ℝ, ContinuousAt (fun r => wave (G r) (ω r) (η r) p) x)

theorem PlaneMotion.derivative {g G : ℝ → ℝ → ℝ → ℂ} {ω η : ℝ → ℝ} {x : ℝ}
    (h : PlaneMotion g G ω η x) :
    HasDerivAt (fun r => plane (g r) (ω r) (η r)) (plane (G x) (ω x) (η x)) x ∧
      ContinuousAt (fun r => plane (G r) (ω r) (η r)) x := by
  obtain ⟨U, L, hu, hL, hi, hi', hb, hd, hc⟩ := h
  have hx := mem_of_mem_nhds hu
  have i : ∀ r ∈ U, Integrable (wave (g r) (ω r) (η r)) (volume.prod volume) :=
    fun r hr => waveIntegrable _ _ (hi r hr)
  have i' : ∀ r ∈ U, Integrable (wave (G r) (ω r) (η r)) (volume.prod volume) :=
    fun r hr => waveIntegrable _ _ (hi' r hr)
  have b : ∀ p : ℝ × ℝ, ∀ r ∈ U, ‖wave (G r) (ω r) (η r) p‖ ≤ L p :=
    fun p r hr => (waveNorm _ _ _ _).le.trans (hb p r hr)
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => wave (g r) (ω r) (η r)) (F' := fun r => wave (G r) (ω r) (η r))
    hu (Filter.eventually_of_mem hu fun r hr => (i r hr).aestronglyMeasurable) (i x hx)
    (i' x hx).aestronglyMeasurable (Filter.Eventually.of_forall b) hL
    (Filter.Eventually.of_forall hd)
  have c := continuousAt_of_dominated (F := fun r => wave (G r) (ω r) (η r))
    (Filter.eventually_of_mem hu fun r hr => (i' r hr).aestronglyMeasurable)
    (Filter.eventually_of_mem hu fun r hr =>
      Filter.Eventually.of_forall fun p => b p r hr) hL (Filter.Eventually.of_forall hc)
  constructor
  · exact (d.2.congr_deriv (waveIntegral (i' x hx))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hu fun r hr => (waveIntegral (i r hr)).symm)
  · exact c.congr (Filter.eventuallyEq_of_mem hu fun r hr => waveIntegral (i' r hr))

/-- Upper bound for normalized chart kernels directly from profiles.
The derivative profile G can cost a factor W from rotating frequency
coordinates. Its N+1 transverse derivatives recover this factor. No
estimate on the already-integrated amplitude or its derivative is assumed. -/
theorem profileKernelBound {J V Q W : ℝ} (hJ : 0 < J) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (N : ℕ) (hW : 0 < W) (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ J)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc (u 0) (u n)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (g G : ℝ → ℝ → ℝ → ℂ) (ω η : ℝ → ℝ)
    (hw : ∀ x ∈ Set.Icc (u 0) (u n), W ≤ max 1 (max |ω x| |η x|))
    (hg : ∀ x ∈ Set.Icc (u 0) (u n), RapidControl (g x) (ω x) J V Q (v' x) N)
    (hG : ∀ x ∈ Set.Icc (u 0) (u n), RapidControl (G x) (ω x) J (V*W/J) 0 0 (N+1))
    (hd : ∀ x ∈ Set.Icc (u 0) (u n), PlaneMotion g G ω η x) :
    ‖∫ x in u 0..u n, Complex.exp (↑(φ x) * Complex.I) * plane (g x) (ω x) (η x)‖ ≤
      (4+2*n*π) * (V/W^N) / √(1+Q) := by
  have hc : ContinuousOn (fun x => plane (G x) (ω x) (η x)) (Set.Icc (u 0) (u n)) :=
    fun x hx => (hd x hx).derivative.2.continuousWithinAt
  refine rapidKernelBound hJ hV hQ N hW u n hu hlen hφ hv hv' hm g ω η hw hg
    (fun x hx => (hd x hx).derivative.1) hc ?_
  have hab : u 0 ≤ u n := hu (Nat.zero_le n)
  have hi : IntervalIntegrable (fun x => ‖plane (G x) (ω x) (η x)‖)
      volume (u 0) (u n) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hc.norm
  have hbound : ∀ x ∈ Set.Icc (u 0) (u n),
      ‖plane (G x) (ω x) (η x)‖ ≤ (V*W/J)/W^(N+1)/J :=
    fun x hx => ((hG x hx).bounds hW (hw x hx) hJ (by positivity)).1
  apply (intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hbound).trans
  rw [intervalIntegral.integral_const, smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hlen (by positivity)).trans
  rw [pow_succ]
  field_simp
  exact le_rfl

/-! ## Exact policy mass by a quadratic terminal test

We apply the extension budgets of TapeBox directly. This avoids the bias
grid, binomial local limit estimates and restrictions on rates for the
global square bound of §4.6. The same moment formula also keeps the short
extension variance needed for the local strip bound (4). -/

open Tape Finset

/-- Mean of the posterior beta distribution at one tape prefix. -/
def post (k i : ℕ) : ℝ := (i+1:ℝ)/(k+2:ℝ)

/-- Quadratic prediction for the total head count plus one at length K.
The last term is the exact finite-length conditional variance. -/
def predicted (K : ℕ) (A : ℝ) (k i : ℕ) : ℝ :=
  (((K:ℝ)+2)*post k i-A)^2 +
    ((K:ℝ)+2)*(K-k:ℝ)*post k i*(1-post k i)/((k:ℝ)+3)

private theorem predictStepAux (x y T A : ℝ) (hx : 0 < x) :
    (T*(y/x)-A)^2 + T*(T-x)*(y/x)*(1-y/x)/(x+1) =
    ((x-y)/x) * ((T*(y/(x+1))-A)^2 + T*(T-(x+1))*(y/(x+1))*(1-y/(x+1))/(x+2)) +
    (y/x) * ((T*((y+1)/(x+1))-A)^2 +
      T*(T-(x+1))*((y+1)/(x+1))*(1-(y+1)/(x+1))/(x+2)) := by
  field_simp
  ring

theorem predictStep (K : ℕ) (A : ℝ) (k i : ℕ) :
    predicted K A k i = (1-post k i) * predicted K A (k+1) i +
      post k i * predicted K A (k+1) (i+1) := by
  have h := predictStepAux ((k:ℝ)+2) ((i:ℝ)+1) ((K:ℝ)+2) A (by positivity)
  unfold predicted post
  push_cast
  rw [show ((k:ℝ)+2-(i+1:ℝ))/(k+2:ℝ) = 1 - ((i:ℝ)+1)/(k+2:ℝ) by field_simp,
    show (K:ℝ)+2-(k+2:ℝ) = (K:ℝ)-k by ring,
    show (K:ℝ)+2-((k:ℝ)+2+1) = (K:ℝ)-(k+1:ℝ) by ring,
    show (k:ℝ)+2+2 = (k:ℝ)+1+3 by ring,
    show (k:ℝ)+2+1 = (k:ℝ)+1+2 by ring] at h
  rw [show (k:ℝ)+3 = (k:ℝ)+1+2 by ring]
  exact h

/-- Integer centers of tickets at the terminal length are measured in
counts shifted by one, consistently with the posterior mean. -/
def tickets (K : ℕ) (A R : ℝ) :=
  (Finset.range (K+1)).filter (fun i : ℕ => |((i:ℝ)+1)-A| ≤ R)

theorem ticketCard (K : ℕ) (A R : ℝ) (hR : 0 < R) :
    ((tickets K A R).card:ℝ) ≤ 2*R+1 := by
  let S := tickets K A R
  by_cases hs : S.Nonempty
  · have hc : S ⊆ Finset.Icc (S.min' hs) (S.max' hs) :=
      fun i hi => Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hl : S.min' hs ≤ S.max' hs+1 := (S.min'_le_max' hs).trans (Nat.le_succ _)
    have hm : S.min' hs ∈ tickets K A R := S.min'_mem hs
    have hM : S.max' hs ∈ tickets K A R := S.max'_mem hs
    have hm' := (abs_le.mp (Finset.mem_filter.mp hm).2).1
    have hM' := (abs_le.mp (Finset.mem_filter.mp hM).2).2
    apply ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hc)).trans
    rw [Nat.card_Icc, Nat.cast_sub hl, Nat.cast_add, Nat.cast_one]
    linarith only [hm', hM']
  · change (S.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    positivity

def predictiveWeight (K : ℕ) (A R : ℝ) (k i : ℕ) : ℝ :=
  ((K:ℝ)+1)/((k:ℝ)+1) * inv k i * (1 - predicted K A k i / R^2)

private theorem weightStepAux (k i K I D x y : ℝ) (hk : 0 ≤ k) :
    (K+1)/(k+1) * I * (1 - ((1-(i+1)/(k+2))*x + (i+1)/(k+2)*y)/D) =
    (K+1)/(k+1+1) * ((k+1-i)/(k+1)*I) * (1 - x/D) +
    (K+1)/(k+1+1) * ((i+1)/(k+1)*I) * (1 - y/D) := by
  rw [show k+1+1 = k+2 by ring]
  simp only [div_eq_mul_inv, add_mul]
  have h1 : k+2 ≠ 0 := by positivity
  field_simp
  ring

theorem weightStep (K : ℕ) (A R : ℝ) (k i : ℕ) (hi : i ≤ k) :
    predictiveWeight K A R k i = predictiveWeight K A R (k+1) i +
      predictiveWeight K A R (k+1) (i+1) := by
  unfold predictiveWeight
  rw [predictStep K A k i, (inv_next k i hi).1, (inv_next k i hi).2, Nat.cast_add, Nat.cast_one]
  exact weightStepAux k i K (inv k i) (R^2) _ _ (by positivity)

theorem predictFinal (K i : ℕ) (A : ℝ) :
    predicted K A K i = (((i:ℝ)+1)-A)^2 := by
  unfold predicted post
  rw [sub_self (K:ℝ), mul_zero, zero_mul, zero_mul, zero_div, add_zero,
    mul_div_cancel₀ _ (show (K:ℝ)+2 ≠ 0 by positivity)]

/-- A quadratic minorant at final length K extends to every shorter prefix.
Only algebraic deletion recurrences are used. -/
theorem predictiveBudget (K : ℕ) (A R : ℝ) (hR : 0 < R)
    (k i : ℕ) (hk : k ≤ K) (hi : i ≤ k) :
    predictiveWeight K A R k i ≤ budget (tickets K A R) K k i := by
  generalize he : K-k = d
  induction d generalizing k i with
  | zero =>
    have : k = K := by omega
    subst k
    rw [budget, ite_eq_left le_rfl, Nat.sub_self, extSum, predictiveWeight, predictFinal,
      div_self (by positivity), one_mul, ticket]
    split
    · apply mul_le_of_le_one_right (inv_nn _ _)
      exact sub_le_self _ (by positivity)
    next hn =>
      have h : R < |((i:ℝ)+1)-A| := by
        by_contra! h
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      have h' : R^2 ≤ (((i:ℝ)+1)-A)^2 := sq_le_sq.mpr
        (by rw [abs_of_pos hR]; exact h.le)
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nn _ _)
        (sub_nonpos.mpr ((one_le_div (by positivity : 0 < R^2)).mpr h'))
  | succ d ih =>
    rw [weightStep K A R k i hi]
    apply le_trans _ (budget_decr _ _ _ _)
    exact add_le_add (ih _ _ (by omega) (by omega) (by omega))
      (ih _ _ (by omega) (by omega) (by omega))

theorem posteriorTicket (K : ℕ) (A R : ℝ) (hR : 0 < R)
    (k i : ℕ) (hk : k ≤ K) (hi : i ≤ k) (hp : 2*predicted K A k i ≤ R^2) :
    inv k i ≤ 2 * budget (tickets K A R) K k i := by
  have h₁ : 1 ≤ ((K:ℝ)+1)/((k:ℝ)+1) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hk 1)
  have h₂ : 1/2 ≤ 1 - predicted K A k i / R^2 := by
    have he : predicted K A k i / R^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr
      (by linarith only [hp])
    linarith
  have h₃ := mul_le_mul
    (le_mul_of_one_le_left (inv_nn k i) h₁) h₂
    (by norm_num) ((inv_nn k i).trans (le_mul_of_one_le_left (inv_nn k i) h₁))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (predictiveBudget K A R hR k i hk hi) (by norm_num : (0:ℝ) ≤ 2))
  unfold predictiveWeight
  linarith only [h₃]

/-- A translated posterior box with terminal widths R and S controls
adaptive policy mass for any tree and any subset of the indicated leaves. -/
theorem posteriorBox (K L : ℕ) (A B R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (w : Pay) (hw : ∀ k i l j, i ≤ k → j ≤ l → w k i l j ≤ inv k i * inv l j)
    (hs : ∀ k i l j, i ≤ k → j ≤ l → 0 < w k i l j →
      k ≤ K ∧ l ≤ L ∧ 2*predicted K A k i ≤ R^2 ∧ 2*predicted L B l j ≤ S^2)
    (t : Tree) :
    total w t 0 0 0 0 ≤ 4*(2*R+1)*(2*S+1) := by
  let P := tickets K A R
  let T := tickets L B S
  let W : Pay := fun k i l j => 4*(budget P K k i * budget T L l j)
  have h : Super 0 0 W := by
    constructor
    · intro k i l j _ _ _ _
      exact mul_nonneg (by norm_num) (mul_nonneg (budget_nn _ _ _ _) (budget_nn _ _ _ _))
    · intro k i l j _ _ _ _
      unfold W
      rw [← mul_add, ← add_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (budget_decr _ _ _ _) (budget_nn _ _ _ _)) (by norm_num)
    · intro k i l j _ _ _ _
      unfold W
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (budget_decr _ _ _ _) (budget_nn _ _ _ _)) (by norm_num)
  have he (k i l j : ℕ) (hi : i ≤ k) (hj : j ≤ l) : w k i l j ≤ W k i l j := by
    by_cases hx : 0 < w k i l j
    · obtain ⟨hk,hl,hk',hl'⟩ := hs k i l j hi hj hx
      have h₁ := posteriorTicket K A R hR k i hk hi hk'
      have h₂ := posteriorTicket L B S hS l j hl hj hl'
      apply (hw k i l j hi hj).trans
      apply (mul_le_mul h₁ h₂ (inv_nn _ _) ((inv_nn _ _).trans h₁)).trans
      unfold W P T
      exact le_of_eq (by ring)
    · exact (le_of_not_gt hx).trans (h.nn k i l j (Nat.zero_le k) (Nat.zero_le l) hi hj)
  have h₁ := (budget_start P K).trans (ticketCard K A R hR)
  have h₂ := (budget_start T L).trans (ticketCard L B S hS)
  apply (control h he t 0 0 0 0 le_rfl le_rfl).trans
  unfold W
  rw [mul_assoc (4:ℝ) (2*R+1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (budget_nn _ _ _ _) (by positivity)) (by norm_num)

theorem postNonneg (k i : ℕ) : 0 ≤ post k i := by unfold post; positivity

theorem postLeOne {k i : ℕ} (hi : i ≤ k) : post k i ≤ 1 := by
  unfold post
  rw [div_le_iff₀ (by positivity)]
  linarith [show (i:ℝ) ≤ k by exact_mod_cast hi]

theorem postError {k i : ℕ} (hi : i ≤ k) (hk : 1 ≤ k) :
    |post k i - (i:ℝ)/k| ≤ 1/(k:ℝ) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h' : (i:ℝ) ≤ k := by exact_mod_cast hi
  unfold post
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem predictedRate {K k i : ℕ} {A W : ℝ} (hW : 0 < W)
    (hk : k ≤ K) (hi : i ≤ k) (hs : 1 ≤ (k:ℝ)*W^2)
    (ha : |(i:ℝ)/k-A| ≤ W) :
    2*predicted K (((K:ℝ)+2)*A) k i ≤ (4*W*((K:ℝ)+2))^2 := by
  have h : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    norm_num [this] at hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast h
  have hk₀ : (0:ℝ) < k := by linarith
  have hW' : 1/(k:ℝ) ≤ W := by
    rw [div_le_iff₀ hk₀]
    have h₀ : 1 ≤ (W*k)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hs hk₀.le, hk']
    nlinarith only [h₀, mul_pos hW hk₀]
  have hμ : |post k i-A| ≤ 2*W := by
    have h₀ := abs_sub_le (post k i) ((i:ℝ)/k) A
    linarith only [h₀, (postError hi h).trans hW', ha]
  have h₁ : (((K:ℝ)+2)*post k i - ((K:ℝ)+2)*A)^2 ≤
      ((K:ℝ)+2)^2*(2*W)^2 := by
    rw [← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (hμ.trans (le_abs_self _))) (sq_nonneg _)
  have hK : (k:ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : ((K:ℝ)+2)*(K-k:ℝ)*post k i*(1-post k i)/((k:ℝ)+3) ≤
      ((K:ℝ)+2)^2*W^2 := by
    rw [div_le_iff₀ (by positivity)]
    have h₀ : ((K:ℝ)+2)*(K-k:ℝ) ≤ ((K:ℝ)+2)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hn := mul_nonneg (by positivity : (0:ℝ) ≤ K+2) (sub_nonneg.mpr hK)
    have hp := postNonneg k i
    apply (mul_le_of_le_one_right (mul_nonneg hn hp) (by linarith : 1-post k i ≤ 1)).trans
    apply ((mul_le_of_le_one_right hn (postLeOne hi)).trans h₀).trans
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg W])
  unfold predicted
  nlinarith only [h₁, h₂, mul_nonneg (sq_nonneg ((K:ℝ)+2)) (sq_nonneg W)]

theorem rateRectangle (K L : ℕ) (A B W Z : ℝ) (hW : 0 < W) (hZ : 0 < Z)
    (w : Pay) (hw : ∀ k i l j, i ≤ k → j ≤ l → w k i l j ≤ inv k i * inv l j)
    (hs : ∀ k i l j, i ≤ k → j ≤ l → 0 < w k i l j →
      k ≤ K ∧ l ≤ L ∧ 1 ≤ (k:ℝ)*W^2 ∧ 1 ≤ (l:ℝ)*Z^2 ∧
        |(i:ℝ)/k-A| ≤ W ∧ |(j:ℝ)/l-B| ≤ Z)
    (t : Tree) :
    total w t 0 0 0 0 ≤ 4*(2*(4*W*((K:ℝ)+2))+1)*(2*(4*Z*((L:ℝ)+2))+1) := by
  refine posteriorBox K L (((K:ℝ)+2)*A) (((L:ℝ)+2)*B)
    _ _ (by positivity) (by positivity) w hw ?_ t
  intro k i l j hi hj hx
  obtain ⟨hk,hl,hs₁,hs₂,ha,hb⟩ := hs k i l j hi hj hx
  exact ⟨hk,hl,predictedRate hW hk hi hs₁ ha,predictedRate hZ hl hj hs₂ hb⟩

private theorem rectangleCost {K n : ℕ} {D H : ℝ} (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (n:ℝ)) :
    4*(2*(4*(D/H)*((K:ℝ)+2))+1)*(2*(4*(D/H)*((n:ℝ)+2))+1) ≤
      3300*D^2*n := by
  have hp : 0 < H := by linarith
  have hd : 0 < D := by linarith
  have hk : (K:ℝ)+2 ≤ 4*H^2 := by nlinarith
  have hn' : (n:ℝ)+2 ≤ 3*n := by nlinarith
  have e₁ : 2*(4*(D/H)*((K:ℝ)+2))+1 ≤ 33*D*H := by
    have b₁ := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 4*(D/H))
    rw [show 4*(D/H)*(4*H^2) = 16*D*H by field_simp; norm_num] at b₁
    nlinarith
  have e₂ : 2*(4*(D/H)*((n:ℝ)+2))+1 ≤ 25*D*n/H := by
    have b₂ := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 4*(D/H))
    have hdn : H ≤ D*n := by
      apply le_trans _ (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ n) hD)
      nlinarith
    field_simp at b₂ ⊢
    linarith [mul_le_mul_of_nonneg_left b₂ hd.le]
  calc
    _ ≤ 4*(33*D*H)*(25*D*n/H) := mul_le_mul
      (mul_le_mul_of_nonneg_left e₁ (by norm_num)) e₂ (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-- The global rate-square estimate from §4.6. On a dyadic split range,
H² is a lower bound on both lengths and 2H² an upper bound on the short
length. The cost is uniform in the tree, the square and the two rates. -/
theorem globalSquare {K n : ℕ} {D H : ℝ} (A B : ℝ) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (n:ℝ))
    (w : Pay) (hw : ∀ k i l j, i ≤ k → j ≤ l → w k i l j ≤ inv k i * inv l j)
    (hs : ∀ k i l j, i ≤ k → j ≤ l → 0 < w k i l j →
      k ≤ K ∧ l ≤ n ∧ H^2 ≤ (k:ℝ) ∧ H^2 ≤ (l:ℝ) ∧
        |(i:ℝ)/k-A| ≤ D/H ∧ |(j:ℝ)/l-B| ≤ D/H)
    (t : Tree) :
    total w t 0 0 0 0 ≤ 3300*D^2*n := by
  have hp : 0 < H := by linarith
  have hd : 0 < D := by linarith
  have ht : ∀ y : ℕ, H^2 ≤ (y:ℝ) → 1 ≤ (y:ℝ)*(D/H)^2 := by
    intro y hy
    apply le_trans _ (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
    rw [div_pow, mul_div_cancel₀ _ (by positivity : H^2 ≠ 0)]
    nlinarith
  apply le_trans _ (rectangleCost hD hH hK hn)
  apply rateRectangle K n A B (D/H) (D/H) (by positivity) (by positivity) w hw _ t
  intro k i l j hi hj hx
  obtain ⟨hk,hl,hs₁,hs₂,ha,hb⟩ := hs k i l j hi hj hx
  exact ⟨hk,hl,ht k hs₁,ht l hs₂,ha,hb⟩

/-- Local posterior prediction when k is at most T below the terminal
length K. The width is uniform under translations of the drift strip. -/
theorem predictedStrip {K k i : ℕ} {D T p W A : ℝ}
    (hD : 1 ≤ D) (hp : 0 ≤ p) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hk : k ≤ K) (hi : i ≤ k) (hk₁ : 1 ≤ k) (hTk : T ≤ (k:ℝ))
    (hrt : (K:ℝ)-k ≤ T) (hs : T * |(i:ℝ)/k-p| ≤ D)
    (ha : |(i:ℝ)-k*p-A| ≤ W) :
    2*predicted K ((K:ℝ)*p+A+1) k i ≤ (4*(W+D+√(p*T)))^2 := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
  have hr : 0 ≤ (K:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk)
  have h₀ : T * |post k i-(i:ℝ)/k| ≤ 1 := by
    apply (mul_le_mul hTk (postError hi hk₁) (abs_nonneg _) hk₀.le).trans
    rw [mul_div_cancel₀ _ hk₀.ne']
  have h₁ : T * |post k i-p| ≤ 2*D := by
    have hh := mul_le_mul_of_nonneg_left (abs_sub_le (post k i) ((i:ℝ)/k) p) hT
    linarith only [hh,h₀,hs,hD]
  have h₂ : |((K:ℝ)+2)*post k i - ((K:ℝ)*p+A+1)| ≤ W+2*D := by
    have e : ((K:ℝ)+2)*post k i - ((K:ℝ)*p+A+1) =
        ((i:ℝ)-k*p-A) + ((K:ℝ)-k)*(post k i-p) := by
      have eq : ((k:ℝ)+2)*post k i = (i:ℝ)+1 := by unfold post; field_simp
      linarith only [eq]
    rw [e]
    apply (abs_add_le _ _).trans
    apply add_le_add ha
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_right hrt (abs_nonneg _)).trans h₁
  have h₃ : ((K:ℝ)+2)*(K-k:ℝ)*post k i*(1-post k i)/((k:ℝ)+3) ≤
      2*(p*T+2*D) := by
    have hh : ((K:ℝ)-k)*post k i ≤ p*T+2*D := by
      apply (mul_le_mul_of_nonneg_right hrt (postNonneg k i)).trans
      have hh := mul_le_mul_of_nonneg_left (le_abs_self (post k i - p)) hT
      linarith only [hh,h₁]
    have hi' := mul_nonneg hr (postNonneg k i)
    have hq : ((K:ℝ)+2)/((k:ℝ)+3) ≤ 2 := (div_le_iff₀ (by positivity)).mpr
      (by linarith)
    rw [show ((K:ℝ)+2)*(K-k:ℝ)*post k i*(1-post k i)/((k:ℝ)+3) =
      (((K:ℝ)+2)/((k:ℝ)+3))*(((K:ℝ)-k)*post k i*(1-post k i)) by ring]
    apply mul_le_mul hq _ (mul_nonneg hi' (sub_nonneg.mpr (postLeOne hi))) (by norm_num)
    exact (mul_le_of_le_one_right hi' (by linarith [postNonneg k i])).trans hh
  have h₄ := sq_le_sq.mpr (h₂.trans (le_abs_self _))
  have hsqrt := Real.sq_sqrt (mul_nonneg hp hT)
  have hd : 0 ≤ D := by linarith
  unfold predicted
  nlinarith [Real.sqrt_nonneg (p*T), mul_nonneg hW hd,
    mul_nonneg hW (Real.sqrt_nonneg (p*T)), mul_nonneg hd (Real.sqrt_nonneg (p*T))]

def driftStrip (K : ℕ) (D T p W A : ℝ) (k i : ℕ) : Prop :=
  k ≤ K ∧ 1 ≤ k ∧ T ≤ (k:ℝ) ∧ (K:ℝ)-k ≤ T ∧ T * |(i:ℝ)/k-p| ≤ D ∧
    |(i:ℝ)-k*p-A| ≤ W

/-- Estimate (4) for translated rectangles. The lengths vary in the final
T positions of the two tapes. A constant D ≥ 1 bounds the drift error
times T. There is no assumption that either rate is away from zero. -/
theorem localStrips (K L : ℕ) (D T p q W Z A B : ℝ)
    (hD : 1 ≤ D) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (w : Pay) (hw : ∀ k i l j, i ≤ k → j ≤ l → w k i l j ≤ inv k i * inv l j)
    (hs : ∀ k i l j, i ≤ k → j ≤ l → 0 < w k i l j →
      driftStrip K D T p W A k i ∧ driftStrip L D T q Z B l j)
    (t : Tree) :
    total w t 0 0 0 0 ≤ 324*(W+D+√(p*T))*(Z+D+√(q*T)) := by
  have h₁ : 1 ≤ W+D+√(p*T) := by linarith [Real.sqrt_nonneg (p*T)]
  have h₂ : 1 ≤ Z+D+√(q*T) := by linarith [Real.sqrt_nonneg (q*T)]
  apply le_trans (posteriorBox K L ((K:ℝ)*p+A+1) ((L:ℝ)*q+B+1)
    (4*(W+D+√(p*T))) (4*(Z+D+√(q*T))) (by linarith) (by linarith) w hw ?_ t)
  · have h : 0 < D := by linarith
    apply (mul_le_mul (show 4*(2*(4*(W+D+√(p*T)))+1) ≤ 4*(9*(W+D+√(p*T))) by linarith)
      (show 2*(4*(Z+D+√(q*T)))+1 ≤ 9*(Z+D+√(q*T)) by linarith)
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  · intro k i l j hi hj hx
    obtain ⟨⟨hk,hk₁,hTk,hrt,hs₁,ha⟩,⟨hl,hl₁,hTl,hst,hs₂,hb⟩⟩ := hs k i l j hi hj hx
    exact ⟨hk,hl,predictedStrip hD hp hW hT hk hi hk₁ hTk hrt hs₁ ha,
      predictedStrip hD hq hZ hT hl hj hl₁ hTl hst hs₂ hb⟩

/-- A terminal cell is (length on the first tape, heads on the first tape,
heads on the second tape). Its mass includes inverse binomial weights for
each successful pair of words. -/
abbrev Cell := ℕ × ℕ × ℕ

def cellPay (n : ℕ) (x : Cell) : Pay := fun k i l j =>
  if k+l = n ∧ (k,i,j) = x then inv k i * inv l j else 0

def fraction (t : Tree) (n : ℕ) (x : Cell) : ℝ :=
  total (cellPay n x) t 0 0 0 0

def cellsPay (n : ℕ) (E : Finset Cell) : Pay := fun k i l j =>
  if k+l = n ∧ (k,i,j) ∈ E then inv k i * inv l j else 0

theorem cellsLinear (n : ℕ) (E : Finset Cell) (t : Tree) (k i l j : ℕ) :
    (∑ x ∈ E, total (cellPay n x) t k i l j) = total (cellsPay n E) t k i l j := by
  induction t generalizing k i l j with
  | leaf =>
    by_cases h : k+l = n <;> simp [cellPay,cellsPay,total,h]
  | first u v hu hv | second u v hu hv =>
    simp only [total, Finset.sum_add_distrib, hu, hv]

theorem fractionNonneg (t : Tree) (n : ℕ) (x : Cell) : 0 ≤ fraction t n x := by
  have h : ∀ k i l j, 0 ≤ total (cellPay n x) t k i l j := by
    induction t with
    | leaf =>
      intro k i l j
      unfold total cellPay
      split
      · exact mul_nonneg (inv_nn _ _) (inv_nn _ _)
      · exact le_rfl
    | first u v hu hv | second u v hu hv =>
      intro k i l j
      unfold total
      exact add_nonneg (hu _ _ _ _) (hv _ _ _ _)
  exact h 0 0 0 0

theorem cellsUpper (n : ℕ) (E : Finset Cell) (k i l j : ℕ) :
    cellsPay n E k i l j ≤ inv k i * inv l j := by
  unfold cellsPay
  split
  · exact le_rfl
  · exact mul_nonneg (inv_nn _ _) (inv_nn _ _)

theorem cellsMem {n k i l j : ℕ} {E : Finset Cell}
    (hx : 0 < cellsPay n E k i l j) : k+l = n ∧ (k,i,j) ∈ E := by
  by_contra h
  simp [cellsPay,h] at hx

/-- The fixed-rate square estimate explicitly summed over terminal cells. -/
theorem sumGlobalSquare {K n : ℕ} {D H : ℝ} (A B : ℝ) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (n:ℝ)) (E : Finset Cell)
    (hs : ∀ k i j, (k,i,j) ∈ E →
      k ≤ K ∧ H^2 ≤ (k:ℝ) ∧ H^2 ≤ ((n-k:ℕ):ℝ) ∧
        |(i:ℝ)/k-A| ≤ D/H ∧ |(j:ℝ)/((n-k:ℕ):ℝ)-B| ≤ D/H)
    (t : Tree) :
    (∑ x ∈ E, fraction t n x) ≤ 3300*D^2*n := by
  unfold fraction
  rw [cellsLinear]
  refine globalSquare A B hD hH hK hn (cellsPay n E)
    (fun k i l j _ _ => cellsUpper _ _ k i l j) ?_ t
  intro k i l j _ _ hx
  obtain ⟨hn',hm⟩ := cellsMem hx
  obtain ⟨hk,h⟩ := hs k i j hm
  rw [show n-k=l by omega] at h
  exact ⟨hk,by omega,h⟩

/-- The local strip estimate explicitly summed over terminal cells. -/
theorem sumLocalStrips (n K L : ℕ) (D T p q W Z A B : ℝ)
    (hD : 1 ≤ D) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (E : Finset Cell)
    (hs : ∀ k i j, (k,i,j) ∈ E →
      driftStrip K D T p W A k i ∧ driftStrip L D T q Z B (n-k) j)
    (t : Tree) :
    (∑ x ∈ E, fraction t n x) ≤ 324*(W+D+√(p*T))*(Z+D+√(q*T)) := by
  unfold fraction
  rw [cellsLinear]
  refine localStrips K L D T p q W Z A B hD hT hp hq hW hZ (cellsPay n E)
    (fun k i l j _ _ => cellsUpper _ _ k i l j) ?_ t
  intro k i l j _ _ hx
  obtain ⟨hn',hm⟩ := cellsMem hx
  simpa only [show n-k=l by omega] using hs k i j hm

/-! ## Passing the bounds to the original transcript model -/

/-- Forget the length index on a fixed-depth transcript tree. -/
def toTree : {m : ℕ} → Score.Policy m → Tape.Tree
  | _, .leaf => .leaf
  | _, .first t h => .first (toTree t) (toTree h)
  | _, .second t h => .second (toTree t) (toTree h)

/-- Counts with lengths summing to the full budget. -/
def cells (n : ℕ) : Finset Cell :=
  ((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter
    (fun x => x.2.1 ≤ x.1 ∧ x.2.2 ≤ n-x.1)

/-- Count weight associated to a word table. -/
def countWeight (G : Realize.Table) (n : ℕ) (x : Cell) : ℝ :=
  let k := x.1
  let i := x.2.1
  let j := x.2.2
  ((k.choose i):ℝ) * (((n-k).choose j):ℝ) * G i (k-i) j (n-k-j)

theorem weightedLeaves (G : Realize.Table) (n : ℕ) {m : ℕ}
    (t : Score.Policy m) (a b c d : ℕ) (h : a+b+c+d+m=n) :
    (∑ x ∈ cells n, total (cellPay n x) (toTree t) (a+b) a (c+d) c * countWeight G n x) =
      Score.leaves G t a b c d := by
  induction t generalizing a b c d with
  | leaf =>
    have hmem : (a+b,a,c) ∈ cells n := by
      simp only [cells, mem_filter, mem_product, mem_range]
      omega
    rw [Finset.sum_eq_single_of_mem (a+b,a,c) hmem]
    · rw [toTree, total, cellPay, ite_eq_left
        (show (a+b)+(c+d)=n ∧ (a+b,a,c)=(a+b,a,c) from ⟨by omega,rfl⟩)]
      simp only [countWeight,Score.leaves,show n-(a+b) = c+d by omega,Nat.add_sub_cancel_left]
      have ha : 0 < ((a+b).choose a : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : a ≤ a+b)
      have hc : 0 < ((c+d).choose c : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : c ≤ c+d)
      unfold inv
      field_simp
    · intro x _ hx
      simp [toTree,total,cellPay,Ne.symm hx]
  | first t u ht hu =>
    simp only [toTree,total,Score.leaves,add_mul,sum_add_distrib]
    rw [show a+b+1 = a+(b+1) by omega, ht _ _ _ _ (by omega)]
    rw [show a+(b+1) = (a+1)+b by omega, hu _ _ _ _ (by omega)]
  | second t u ht hu =>
    simp only [toTree,total,Score.leaves,add_mul,sum_add_distrib]
    rw [show c+d+1 = c+(d+1) by omega, ht _ _ _ _ (by omega)]
    rw [show c+(d+1) = (c+1)+d by omega, hu _ _ _ _ (by omega)]

/-- The h-weighted count formula for the actual adaptive TV in Score.lean. -/
theorem adaptiveExpansion {n : ℕ} (P : Realize.Pair n) (t : Score.Policy n) :
    Score.adaptiveTV P t = ∑ x ∈ cells n, fraction (toTree t) n x *
      countWeight (Score.tv P) n x := by
  exact (weightedLeaves (Score.tv P) n t 0 0 0 0 (by omega)).symm

private theorem rollExt (f : Score.Line) (t a b K : ℕ) (h : a+b+t=K) :
    Score.roll f t a b = extSum (fun i => f i (K-i)) t a := by
  induction t generalizing a b with
  | zero => simp only [Score.roll,extSum,show K-a=b by omega]
  | succ t ih =>
    simp only [Score.roll,extSum]
    rw [ih a (b+1) (by omega),ih (a+1) b (by omega)]

theorem rollFormula (f : Score.Line) (k : ℕ) :
    Score.roll f k 0 0 = ∑ i ∈ range (k+1), (k.choose i:ℝ)*f i (k-i) := by
  rw [rollExt f k 0 0 k (by omega), binom]
  simp only [zero_add]

/-- Fixed-split TV uses the same count weights as the adaptive expansion. -/
theorem fixedExpansion {n : ℕ} (P : Realize.Pair n) (k : ℕ) :
    Score.fixedTV P k = ∑ i ∈ range (k+1), ∑ j ∈ range (n-k+1),
      countWeight (Score.tv P) n (k,i,j) := by
  unfold Score.fixedTV Score.cost
  rw [rollFormula, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [rollFormula,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [countWeight, Score.tv]
  ring

private theorem totalMono {w W : Pay} (h : ∀ k i l j, w k i l j ≤ W k i l j)
    (t : Tree) (k i l j : ℕ) : total w t k i l j ≤ total W t k i l j := by
  induction t generalizing k i l j with
  | leaf => exact h k i l j
  | first _ _ h₁ h₂ | second _ _ h₁ h₂ =>
    simp only [total]
    exact add_le_add (h₁ _ _ _ _) (h₂ _ _ _ _)

theorem fractionLeOne (t : Tree) (n : ℕ) (x : Cell) : fraction t n x ≤ 1 := by
  obtain ⟨k,i,j⟩ := x
  have h : ∀ a b c d, cellPay n (k,i,j) a b c d ≤ boxPay k (n-k) i j 0 a b c d := by
    intro a b c d
    simp only [cellPay, boxPay, Prod.mk.injEq]
    split
    next he =>
      split
      · exact le_rfl
      next hn => unfold inside at hn; omega
    next =>
      split
      · exact mul_nonneg (inv_nn _ _) (inv_nn _ _)
      · exact le_rfl
  apply (totalMono h t 0 0 0 0).trans
  simpa using Tape.box k (n-k) i j 0 t

end Oscillatory
