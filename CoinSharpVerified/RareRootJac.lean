import RareRoot

/-! Exact Jacobian and drift cancellation at the two selected roots.
All angular offsets in the final estimates are in the original order. -/
noncomputable section
namespace RareRoot
open Real CriticalGeometry

variable {a b x y τ s c w z : ℝ}

theorem dswap (x y : ℝ) : D y x = E x y := by unfold D E; rw [mul_comm (y^2)]
theorem eswap (x y : ℝ) : E y x = D x y := by unfold D E; rw [mul_comm (y^2)]
theorem den_swap (h : 0 < 1-x^2*y^2) : 0 < 1-y^2*x^2 := by rwa [mul_comm (y^2)]

theorem Drel (h : 0 < 1-x^2*y^2) : D x y = x*(1-E x y*y) := by
  unfold D E
  field_simp
  ring

theorem Erel (h : 0 < 1-x^2*y^2) : E x y = y*(1-D x y*x) := by
  rw [← dswap,Drel (den_swap h),eswap]

theorem Arc.Lpos (h : Arc τ s c) (x : ℝ) : 0 < L x s c := by
  have := h.cp
  unfold L
  positivity

theorem Arc.Bpos (h : Arc τ s c) (y : ℝ) : 0 < B y s c := by
  have := h.sp
  unfold B
  positivity

private theorem polar {a : ℝ} (b : ℝ) (ha : 0 < a) :
    cos (arctan (b/a)) = a/√(a^2+b^2) ∧ sin (arctan (b/a)) = b/√(a^2+b^2) := by
  rw [cos_arctan,sin_arctan,show 1+(b/a)^2 = (a^2+b^2)/a^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq ha.le]
  constructor <;> field_simp

theorem Arc.trig (h : Arc τ s c) (x y : ℝ) :
    cos (w₀ x s c) = c/L x s c ∧ sin (w₀ x s c) = x*s/L x s c ∧
    cos (z₀ y s c) = s/B y s c ∧ sin (z₀ y s c) = -(y*c)/B y s c := by
  have hw := polar (x*s) h.cp
  have hz := polar (y*c) h.sp
  rw [mul_pow] at hw hz
  rw [w₀,z₀,cos_neg,sin_neg,neg_div]
  exact ⟨hw.1,hw.2,hz.1,congrArg Neg.neg hz.2⟩

theorem Arc.root (h : Arc τ s c) (hd : 0 < 1-x^2*y^2) :
    reduced (D x y) (E x y) s c (w₀ x s c) (z₀ y s c) = 0 := by
  obtain ⟨hc,hs,hc',he⟩ := h.trig x y
  have hl := (h.Lpos x)
  have hb := (h.Bpos y)
  rw [reduced,hc,hs,hc',he]
  have r : Chart.R (D x y) (E x y) c s (c/L x s c) (x*s/L x s c)
      (s/B y s c) (-(y*c)/B y s c) = 0 := by
    unfold Chart.R
    rw [(Drel hd)]
    field_simp
    ring
  have i : Chart.I (D x y) (E x y) c s (c/L x s c) (x*s/L x s c)
      (s/B y s c) (-(y*c)/B y s c) = 0 := by
    unfold Chart.I
    rw [(Erel hd)]
    field_simp
    ring
  simp [r,i]

theorem Arc.atRoot (h : Arc τ s c) (hd : 0 < 1-x^2*y^2) :
    Joint.tangent (D x y) (E x y) s c 1 (w₀ x s c) (z₀ y s c) = J 1 x y s c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.trig x y
  obtain ⟨ha,hb,hd,he⟩ := Rotation.entries _ _ _ _ _ _ _ _ (h.Lpos x).ne' (h.Bpos y).ne'
    (Lsq _ _ _) (Bsq _ _ _) (Drel hd) (Erel hd)
  simp only [neg_div] at ha hd
  simp only [Joint.tangent,J,h₁,h₂,h₃,h₄,neg_div,neg_neg,ha,hb,hd,he]

theorem Arc.det (h : Arc τ s c) (hd : 0 < 1-x^2*y^2) :
    (J 1 x y s c).det = s*c*r x y := by
  have he : 1-E x y*y-D x y*x = r x y := by
    have hh := den_swap hd
    unfold E D r
    field_simp [hd.ne',hh.ne']
    ring
  rw [← he]
  simp only [Block.det,J,div_one]
  exact Chart.jacobian _ _ _ _ _ _ _ _ (h.Lpos x).ne' (h.Bpos y).ne'

theorem Arc.shear (h : Arc τ s c) (hd : 0 < 1-x^2*y^2) :
    (J 1 x y s c).a * E x y - (J 1 x y s c).b * D x y =
      r x y*s*c*(y*c)/(L x s c*B y s c) ∧
    (J 1 x y s c).d * E x y - (J 1 x y s c).e * D x y =
      -(r x y*s*c*(x*s)/(L x s c*B y s c)) := by
  have hl := h.Lpos x
  have hb := h.Bpos y
  have h₁ : L x s c^2 - x^2 * B y s c^2 = c^2*(1-x^2*y^2) := by
    rw [Lsq,Bsq]; ring
  have h₂ : B y s c^2 - y^2 * L x s c^2 = s^2*(1-x^2*y^2) := by
    rw [Lsq,Bsq]; ring
  have hh := den_swap hd
  simp only [J,div_one,D,E,r]
  constructor <;> field_simp [hd.ne',hh.ne']
  · linear_combination (y*s*(1-x^2)*(1-y^2)) * h₁
  · linear_combination -(x*c*(1-x^2)*(1-y^2)) * h₂

theorem Arc.shear_bound (h : Arc τ s c) (hd : 0 < 1-x^2*y^2)
    (hr : 0 < r x y) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |(J 1 x y s c).a * E x y - (J 1 x y s c).b * D x y| ≤ 2*r x y*τ ∧
    |(J 1 x y s c).d * E x y - (J 1 x y s c).e * D x y| ≤ 2*r x y*τ := by
  have hu : c ≤ L x s c := by
    apply le_of_sq_le_sq _ (h.Lpos _).le
    rw [Lsq]
    exact le_add_of_nonneg_right (by positivity)
  have hv : |y*c| ≤ B y s c := by
    apply le_of_sq_le_sq _ (h.Bpos _).le
    rw [sq_abs,mul_pow,Bsq]
    exact le_add_of_nonneg_left (by positivity)
  have hw : |x*s| ≤ B y s c := by
    rw [abs_of_nonneg (mul_nonneg hx.1 h.sp.le)]
    apply (mul_le_of_le_one_left h.sp.le hx.2).trans
    apply le_of_sq_le_sq _ (h.Bpos _).le
    rw [Bsq]
    exact le_add_of_nonneg_right (by positivity)
  have ht {u : ℝ} (hb : |u| ≤ B y s c) :
      |r x y*s*c*u/(L x s c*B y s c)| ≤ 2*r x y*τ := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos (h.Lpos x) (h.Bpos y)),
      abs_of_pos (mul_pos (mul_pos hr h.sp) h.cp),div_le_iff₀ (mul_pos (h.Lpos x) (h.Bpos y))]
    have := h.t0
    have hp := h.Lpos x
    apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.s1 hr.le)
      hu h.cp.le (by positivity)) hb (abs_nonneg _) (by positivity)).trans_eq
    ring
  rw [(h.shear hd).1,(h.shear hd).2,abs_neg]
  exact ⟨ht hv,ht hw⟩

/-- In the second branch the root angles are interpreted before the
exchange, so the small first displacement always refers to w. -/
structure Root (τ x y s c w z : ℝ) : Prop where
  zero : reduced (D x y) (E x y) s c w z = 0
  det : r x y*τ/16 ≤ |(Joint.tangent (D x y) (E x y) s c 1 w z).det|
  fst : |(Joint.tangent (D x y) (E x y) s c 1 w z).a * E x y -
      (Joint.tangent (D x y) (E x y) s c 1 w z).b * D x y| ≤ 2*r x y*τ
  snd : |(Joint.tangent (D x y) (E x y) s c 1 w z).d * E x y -
      (Joint.tangent (D x y) (E x y) s c 1 w z).e * D x y| ≤ 2*r x y*τ

theorem first (h : Rates a b x y) (g : Arc τ s c) :
    Root τ x y s c (w₀ x s c) (z₀ y s c) := by
  have hh := g.shear_bound h.den h.rpos ⟨h.x0,h.x1.le⟩
  refine ⟨g.root h.den,?_,?_,?_⟩ <;> rw [g.atRoot h.den]
  · rw [g.det h.den]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right g.sc h.rpos.le]) (le_abs_self _)
  · exact hh.1
  · exact hh.2

theorem second (h : Rates a b x y) (g : Arc τ s c) :
    Root τ x y s c (z₀ x s c+π/2) (w₀ y s c+π/2) := by
  let u := w₀ y s c
  let v := z₀ x s c
  let M := Joint.tangent (D x y) (E x y) s c 1 (v+π/2) (u+π/2)
  let N := J 1 y x s c
  have ht : M = ⟨-N.b,-N.a,-N.e,-N.d⟩ := by
    unfold M N u v
    rw [← g.atRoot (den_swap h.den),dswap x y,eswap x y]
    simp only [Joint.tangent,cos_add_pi_div_two,sin_add_pi_div_two,div_one,Chart.R,Chart.I]
    congr 1 <;> ring
  have hm : M.det = -N.det := by rw [ht]; unfold Block.det; ring
  have hh := g.shear_bound (den_swap h.den) (show 0 < r y x by rw [r_swap]; exact h.rpos)
    ⟨h.y0,h.y1.le⟩
  rw [dswap,eswap,r_swap] at hh
  constructor
  · have he := MatchedRoot.swapReduced (D x y) (E x y) s c (v+π/2) (u+π/2)
    rw [add_sub_cancel_right,add_sub_cancel_right] at he
    have hr : reduced (D y x) (E y x) s c u v = 0 := g.root (den_swap h.den)
    rw [dswap x y,eswap x y] at hr
    exact neg_eq_zero.mp (he.symm.trans hr)
  · change _ ≤ |M.det|
    rw [hm,abs_neg,show N.det = s*c*r y x from g.det (den_swap h.den),r_swap x y]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right g.sc h.rpos.le]) (le_abs_self _)
  · change |M.a * E x y - M.b * D x y| ≤ _
    rw [ht,show -N.b * E x y - -N.a * D x y = N.a*D x y-N.b*E x y by ring]
    exact hh.1
  · change |M.d * E x y - M.e * D x y| ≤ _
    rw [ht,show -N.e * E x y - -N.d * D x y = N.d*D x y-N.e*E x y by ring]
    exact hh.2

end RareRoot
