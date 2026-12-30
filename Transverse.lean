import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact consecutive-power cancellation on a transverse line.
    All integrals are Lebesgue integrals on ℝ. -/
noncomputable section
namespace Transverse
open MeasureTheory

variable {Z Z' φ φ' : ℝ → ℂ}

theorem zeroDerivative (hp : ∀ s, HasDerivAt φ (φ' s) s)
    (hi : Integrable φ) (hd : Integrable φ') :
    (∫ s, φ' s) = 0 := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun _ => (1:ℂ)) (u' := fun _ => (0:ℂ)) (v := φ) (v' := φ')
    (fun s _ => hasDerivAt_const s 1) (fun s _ => hp s)
    (by simpa [Pi.mul_def] using hd) (by simp [Pi.mul_def])
    (by simpa [Pi.mul_def] using hi)
  simpa using h

theorem denominator (L : ℂ) (ε : ℝ) (hε : ε < ‖L‖)
    (hp : ∀ s, HasDerivAt φ (φ' s) s) (hz : ∀ s, HasDerivAt Z (Z' s) s)
    (hi : Integrable φ) (hn : (∫ s, φ s) = 1) (hm : (∫ s, ‖φ s‖) = 1)
    (hzp : Integrable (Z * φ)) (hzd : Integrable (Z * φ'))
    (hdp : Integrable (Z' * φ)) (he : ∀ s, φ s ≠ 0 → ‖L - Z' s‖ ≤ ε) :
    0 < ‖L‖ - ε ∧ ‖L‖ - ε ≤ ‖∫ s, Z s * φ' s‖ := by
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := Z) (u' := Z') (v := φ) (v' := φ') (fun s _ => hz s) (fun s _ => hp s)
    hzd hdp hzp
  rw [ibp, norm_neg]
  refine ⟨sub_pos.mpr hε, ?_⟩
  have b : ‖L - ∫ s, Z' s * φ s‖ ≤ ε := by
    have hy : (∫ s, L * φ s - Z' s * φ s) = L - ∫ s, Z' s * φ s := by
      rw [integral_sub (hi.const_mul L) (show Integrable (fun s => Z' s * φ s) by exact hdp),
        integral_const_mul, hn, mul_one]
    rw [← hy]
    apply (norm_integral_le_integral_norm _).trans
    have ht : (∫ s, ε * ‖φ s‖) = ε := by rw [integral_const_mul, hm, mul_one]
    apply le_trans _ ht.le
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hi.norm.const_mul ε)
    apply Filter.Eventually.of_forall
    intro s
    change ‖L * φ s - Z' s * φ s‖ ≤ ε * ‖φ s‖
    by_cases hs : φ s = 0
    · simp [hs]
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (he s hs) (norm_nonneg _)
  linarith [norm_sub_norm_le L (∫ s, Z' s * φ s)]

def profileC (f Z φ' : ℝ → ℂ) (s : ℝ) : ℂ :=
  φ' s * ((∫ t, f t) / ∫ t, Z t * φ' t)

def profileB (f Z φ' : ℝ → ℂ) (s : ℝ) : ℂ :=
  f s - Z s * profileC f Z φ' s

/-- Equation (9). The input f is the smooth quotient of ψ by Z^p,
    defined by zero near the origin on an annulus. -/
theorem profiles (p : ℕ) (f ψ : ℝ → ℂ) (hf : Integrable f)
    (hψ : ∀ s, ψ s = Z s ^ p * f s)
    (hd : Integrable φ') (hd0 : (∫ s, φ' s) = 0)
    (hzd : Integrable (Z * φ')) (hne : (∫ s, Z s * φ' s) ≠ 0) :
    let B := profileB f Z φ'
    let C := profileC f Z φ'
    Integrable B ∧ Integrable C ∧ (∫ s, B s) = 0 ∧ (∫ s, C s) = 0 ∧
    ∀ s, ψ s = Z s ^ p * B s + Z s ^ (p+1) * C s := by
  let r := (∫ t, f t) / ∫ t, Z t * φ' t
  have e : profileB f Z φ' = fun s => f s - (Z * φ') s * r := by
    funext s
    simp only [profileB, profileC, Pi.mul_apply, mul_assoc, r]
  dsimp only
  rw [e]
  refine ⟨hf.sub (hzd.mul_const r), hd.mul_const r, ?_, ?_, ?_⟩
  · rw [integral_sub hf (hzd.mul_const r), integral_mul_const]
    change (∫ s, f s) - (∫ s, Z s * φ' s) * ((∫ s, f s) / ∫ s, Z s * φ' s) = 0
    field_simp
    ring
  · unfold profileC
    rw [integral_mul_const, hd0, zero_mul]
  · intro s
    simp only [hψ, pow_succ, Pi.mul_apply, profileC, r]
    ring

theorem phaseBound (x : ℝ) :
    ‖Complex.exp ((x:ℂ) * Complex.I) - 1‖ ≤ 2 * ‖x‖ := by
  by_cases h : ‖x‖ ≤ 1
  · have t : ‖(x:ℂ) * Complex.I‖ ≤ 1 := by simpa using h
    simpa using Complex.norm_exp_sub_one_le t
  · apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp_ofReal_mul_I, norm_one]
    linarith

/-- Cancellation supplies a factor proportional to the frequency along e. -/
theorem lineGain (g : ℝ → ℂ) (t : ℝ) (hg : Integrable g)
    (hz : (∫ s, g s) = 0)
    (hw : Integrable (fun s : ℝ => ‖s‖ * ‖g s‖))
    (hphase : Integrable (fun s : ℝ => Complex.exp ((↑(t*s):ℂ) * Complex.I) * g s)) :
    ‖∫ s, Complex.exp ((↑(t*s):ℂ) * Complex.I) * g s‖ ≤
      2 * ‖t‖ * ∫ s, ‖s‖ * ‖g s‖ := by
  have he := integral_sub hphase hg
  rw [hz, sub_zero] at he
  rw [← he, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hw.const_mul _)
  apply Filter.Eventually.of_forall
  intro s
  change ‖Complex.exp ((↑(t*s):ℂ) * Complex.I) * g s - g s‖ ≤
    2 * ‖t‖ * (‖s‖ * ‖g s‖)
  rw [← sub_one_mul, norm_mul]
  have h := mul_le_mul_of_nonneg_right (phaseBound (t*s)) (norm_nonneg (g s))
  rw [norm_mul t] at h
  linarith

end Transverse
