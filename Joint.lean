import CriticalGeometry
import RootSelect

/-! The regular critical branch is localized on the scale (ε,ε/τ).
    Projective distances avoid choices of representatives modulo π. -/
noncomputable section
namespace Joint
open CriticalGeometry Real

def tangent (d e s c τ w z : ℝ) : Block :=
  let r := Chart.R d e c s
  let i := Chart.I d e c s
  ⟨r (-sin w) (cos w) (cos z) (sin z), r (cos w) (sin w) (-sin z) (cos z)/τ,
   i (-sin w) (cos w) (cos z) (sin z), i (cos w) (sin w) (-sin z) (cos z)/τ⟩

theorem expansion (d e s c τ w z r t : ℝ) (ht : 0 < τ) :
    reduced d e s c (w+r) (z+t) = (↑(cos r*cos t):ℂ)*reduced d e s c w z +
      (tangent d e s c τ w z).act (sin r*cos t) (τ*cos r*sin t) +
      (↑(sin r*sin t):ℂ)*reduced d e s c (w+π/2) (z+π/2) := by
  unfold reduced tangent Block.act
  simp only [cos_add,sin_add,Chart.R,Chart.I]
  apply Complex.ext <;> simp <;> field_simp <;> ring

variable {τ x y s c : ℝ}

theorem atRoot (h : Arc τ x y s c) :
    tangent (D x y) (E x y) s c τ (w₀ x s c) (z₀ y s c) = J τ x y s c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.trig
  rw [← h.jacobian_eq]
  simp only [tangent,rootJacobian,h₁,h₂,h₃,h₄,neg_div,neg_neg]

theorem normBound (h : Arc τ x y s c) (w z : ℝ) :
    ‖reduced (D x y) (E x y) s c w z‖ ≤ 6 := by
  have hd : |D x y| ≤ 1 := by rw [abs_of_nonneg h.Dnonneg]; linarith [h.Dle,h.x1]
  have he : |E x y| ≤ 1 := by rw [abs_of_nonneg h.Enonneg]; linarith [h.Ele,h.y1]
  have hs : |s| ≤ 1 := by rw [abs_of_pos h.sp]; exact h.sl
  have hc : |c| ≤ 1 := by rw [abs_of_pos h.cp]; exact h.cl
  have mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha
  have sum {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
      |a-b+c| ≤ 3 ∧ |a+b-c| ≤ 3 := by
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]
  unfold reduced
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  rw [show (6:ℝ)=3+3 by norm_num]
  apply add_le_add
  · exact (sum (mul (mul hc (abs_cos_le_one z)) (abs_sin_le_one w))
      (mul (mul (mul hd hs) (abs_cos_le_one z)) (abs_cos_le_one w))
      (mul (mul (mul he hs) (abs_sin_le_one z)) (abs_sin_le_one w))).1
  · exact (sum (mul (mul hs (abs_sin_le_one z)) (abs_cos_le_one w))
      (mul (mul (mul he hc) (abs_cos_le_one z)) (abs_cos_le_one w))
      (mul (mul (mul hd hc) (abs_sin_le_one z)) (abs_sin_le_one w))).2

theorem half {r : ℝ} (h : |sin r| ≤ 1/2) : 1/2 ≤ |cos r| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith only [hs,sin_sq_add_cos_sq r]

/-- A point near the first w branch is close to the matching z branch,
    in the normalized coordinates. No inverse-function constants are assumed. -/
theorem joint (h : Arc τ x y s c) {ε r t : ℝ}
    (hε : ε ≤ τ/1000000) (hr : |sin r| ≤ τ/1000000)
    (hsmall : ‖reduced (D x y) (E x y) s c (w₀ x s c+r) (z₀ y s c+t)‖ ≤ ε) :
    |sin r| ≤ 40000*ε ∧ τ*|sin t| ≤ 40000*ε := by
  have h0 := h.t0
  rw [expansion _ _ _ _ _ _ _ _ _ h0,h.root,mul_zero,zero_add,atRoot h] at hsmall
  have hr' := half (show |sin r| ≤ 1/2 by linarith [h.t1])
  have hh := (Block.bounds h.control (sin r*cos t) (τ*cos r*sin t)).1
  have hn : ‖(J τ x y s c).act (sin r*cos t) (τ*cos r*sin t)‖ ≤
      ε + 6*|sin r| * |sin t| := by
    let X := (J τ x y s c).act (sin r*cos t) (τ*cos r*sin t)
    let Y := (↑(sin r*sin t):ℂ) * reduced (D x y) (E x y) s c (w₀ x s c+π/2) (z₀ y s c+π/2)
    have hy : ‖Y‖ ≤ 6*|sin r| * |sin t| := by
      unfold Y
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (normBound h _ _) (by positivity)).trans
        (le_of_eq (by ring))
    have hxy : ‖X‖ ≤ ‖X+Y‖+‖Y‖ := by simpa using norm_sub_le (X+Y) Y
    exact hxy.trans (add_le_add hsmall hy)
  have e := hh.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  rw [max_le_iff,abs_mul,abs_mul,abs_mul,abs_of_pos h0] at e
  have hr₀ := mul_le_mul_of_nonneg_right hr (abs_nonneg (sin t))
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' h0.le) (abs_nonneg (sin t))
  have h₂ : τ*|sin t| ≤ 40000*ε := by
    linarith only [e.2,hr₀,h₁,mul_nonneg h0.le (abs_nonneg (sin t))]
  have ht' := half (show |sin t| ≤ 1/2 by
    apply le_of_mul_le_mul_left _ h0
    linarith only [h₂,hε,h0])
  have h₃ := mul_le_mul_of_nonneg_left ht' (abs_nonneg (sin r))
  exact ⟨by linarith only [e.1,hr₀,h₂,h₃,abs_nonneg (sin r)],h₂⟩

/-- Outside the indicated tube around branch two, both coordinates
    of branch one are now localized. The sine distances are modulo π. -/
theorem select (h : Arc τ x y s c) {ε w z : ℝ}
    (hε : ε ≤ τ^2/11000000000)
    (hsmall : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    (|sin (w-w₀ x s c)| ≤ 40000*ε ∧ τ*|sin (z-z₀ y s c)| ≤ 40000*ε) ∨
    RootSelect.dist (cos w) (sin w) (x*c) s ≤ 640*ε/|s*c| := by
  have h0 := h.t0
  have hsc := mul_pos h.sp h.cp
  have hd : |D x y| ≤ 1 := by rw [abs_of_nonneg h.Dnonneg]; linarith [h.Dle,h.x1]
  have he : |E x y| ≤ 1 := by rw [abs_of_nonneg h.Enonneg]; linarith [h.Ele,h.y1]
  have hg : 1/10 ≤ 1-E x y*y := by
    linarith [mul_le_mul h.Ele h.y1 h.y0 (by linarith [h.y0] : 0 ≤ y),
      mul_le_mul_of_nonneg_right h.y1 (by norm_num : (0:ℝ) ≤ 9/10)]
  have hs := RootSelect.select h.circle (cos_sq_add_sin_sq w) (cos_sq_add_sin_sq z)
    h.x0 h.x1 h.Drel h.Erel hg hd he (ε:=ε)
    (by simpa [reduced] using (Complex.abs_re_le_norm _).trans hsmall)
    (by simpa [reduced] using (Complex.abs_im_le_norm _).trans hsmall)
    (abs_pos.mpr hsc.ne')
  refine hs.imp_left (fun h₁ => ?_)
  apply joint h (by nlinarith [h.t1])
  · have ht : 640*ε/|s*c| ≤ τ/1000000 := by
      rw [abs_of_pos hsc,div_le_iff₀ hsc]
      linarith only [hε,mul_le_mul_of_nonneg_left h.sc.1 h0.le,sq_nonneg τ]
    rw [sin_sub,h.trig.1,h.trig.2.1,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,
      abs_of_pos h.Lpos,L]
    rw [mul_pow] at h₁
    exact h₁.trans ht
  · simpa using hsmall

end Joint
