import MatchedRoot

/-! Rate and angular data for the small-rate charts. The original ordering
x ≥ y stays fixed even when the second branch interchanges the angles. -/
noncomputable section
namespace RareRoot
open Real CriticalGeometry

def r (x y : ℝ) := (1-x^2)*(1-y^2)/(1-x^2*y^2)

structure Rates (a b x y : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1/20
  ab : a ≤ b
  b1 : b ≤ 1/2
  y0 : 0 ≤ y
  yx : y ≤ x
  x1 : x < 1
  hd : 1-a-b = D x y
  he : b-a = E x y

structure Arc (τ s c : ℝ) : Prop where
  t0 : 0 < τ
  t1 : τ ≤ 1
  s0 : τ/4 ≤ s
  s1 : s ≤ 2*τ
  c0 : 1/4 ≤ c
  circle : c^2+s^2 = 1

def Scale (a τ S : ℝ) : Prop := 10^40 ≤ a*τ^2*S

def frame (x y S τ u v : ℝ) : ℂ :=
  ↑(S*(u+E x y/D x y*v)) + ↑(S*r x y*τ*v)*Complex.I

variable {a b x y τ s c S : ℝ}

theorem r_swap (x y : ℝ) : r y x = r x y := by
  rw [r,r,mul_comm (1-y^2),mul_comm (y^2)]

theorem Rates.x0 (h : Rates a b x y) : 0 ≤ x := h.y0.trans h.yx
theorem Rates.y1 (h : Rates a b x y) : y < 1 := h.yx.trans_lt h.x1
theorem Rates.b0 (h : Rates a b x y) : 0 < b := h.a0.trans_le h.ab
theorem Rates.dx (h : Rates a b x y) : 0 < 1-x^2 := by
  nlinarith only [h.x1,h.x0]
theorem Rates.dy (h : Rates a b x y) : 0 < 1-y^2 := by
  nlinarith only [h.y1,h.y0]
theorem Rates.dy_le (h : Rates a b x y) : 1-y^2 ≤ 1-x^2*y^2 :=
  sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg y) (by linarith only [h.dx])) _
theorem Rates.den (h : Rates a b x y) : 0 < 1-x^2*y^2 := h.dy.trans_le h.dy_le
theorem Rates.den_le (h : Rates a b x y) : 1-x^2*y^2 ≤ 2*(1-y^2) := by
  have e := pow_le_pow_left₀ h.y0 h.yx 2
  nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg y),sq_nonneg (1-y^2)]

theorem Rates.Dlo (h : Rates a b x y) : 9/20 ≤ D x y := by linarith only [h.hd,h.a1,h.b1]
theorem Rates.Dhi (h : Rates a b x y) : D x y ≤ 1 := by linarith only [h.hd,h.a0,h.b0]
theorem Rates.Elo (h : Rates a b x y) : 0 ≤ E x y := by linarith only [h.he,h.ab]
theorem Rates.Ehi (h : Rates a b x y) : E x y ≤ b := by linarith only [h.he,h.a0]
theorem Rates.Dx (h : Rates a b x y) : D x y ≤ x :=
  (div_le_iff₀ h.den).mpr (mul_le_mul_of_nonneg_left h.dy_le h.x0)
theorem Rates.xlo (h : Rates a b x y) : 1/4 ≤ x := by linarith only [h.Dx,h.Dlo]

theorem Rates.eqa (h : Rates a b x y) :
    2*a*(1+x*y) = (1-x)*(1-y) := by
  have ha : (1-a-b)*(1-x^2*y^2) = x*(1-y^2) := (eq_div_iff h.den.ne').mp h.hd
  have hb : (b-a)*(1-x^2*y^2) = y*(1-x^2) := (eq_div_iff h.den.ne').mp h.he
  have hp : 0 < 1-x*y := by nlinarith only [h.x1,h.y1,h.x0]
  apply mul_right_cancel₀ hp.ne'
  linear_combination -ha - hb

theorem Rates.eqb (h : Rates a b x y) :
    2*b*(1-x*y) = (1-x)*(1+y) := by
  have ha : (1-a-b)*(1-x^2*y^2) = x*(1-y^2) := (eq_div_iff h.den.ne').mp h.hd
  have hb : (b-a)*(1-x^2*y^2) = y*(1-x^2) := (eq_div_iff h.den.ne').mp h.he
  have hp : 0 < 1+x*y := by nlinarith only [h.x0,h.y0]
  apply mul_right_cancel₀ hp.ne'
  linear_combination -ha + hb

theorem Rates.product (h : Rates a b x y) :
    (1-x^2)*(1-y^2) = 2*a*(1+x*y)*(1+x)*(1+y) := by
  rw [h.eqa]
  ring

theorem Rates.alo (h : Rates a b x y) : a ≤ (1-x^2)*(1-y^2) := by
  rw [h.product]
  have hp := h.a0
  have hx := h.x0
  have hy := h.y0
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+y))
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+x))
  exact le_trans (by linarith : a ≤ 2*a)
    (le_mul_of_one_le_right (by positivity) (by nlinarith : 1 ≤ 1+x*y))

theorem Rates.ahi (h : Rates a b x y) : (1-x^2)*(1-y^2) ≤ 100*a := by
  rw [h.product]
  have hp := h.a0
  have hx := h.x0
  have hy := h.y0
  have h₀ := mul_le_mul_of_nonneg_left (show 1+x*y ≤ 2 by nlinarith [h.x1,h.y1])
    (show 0 ≤ 2*a by positivity)
  have h₁ := mul_le_mul h₀ (show 1+x ≤ 2 by linarith [h.x1]) (by positivity) (by positivity)
  linarith only [mul_le_mul h₁ (show 1+y ≤ 2 by linarith [h.y1]) (by positivity) (by positivity),hp]

theorem Rates.rlo (h : Rates a b x y) : a ≤ r x y :=
  (le_div_iff₀ h.den).mpr ((mul_le_of_le_one_right h.a0.le
    (sub_le_self _ (mul_nonneg (sq_nonneg x) (sq_nonneg y)))).trans h.alo)

theorem Rates.rpos (h : Rates a b x y) : 0 < r x y := h.a0.trans_le h.rlo

theorem Rates.r_le (h : Rates a b x y) : r x y ≤ 1-x^2 :=
  (div_le_iff₀ h.den).mpr (mul_le_mul_of_nonneg_left h.dy_le h.dx.le)

theorem Rates.dx_le (h : Rates a b x y) : 1-x^2 ≤ 2*r x y := by
  have h₁ := mul_le_mul_of_nonneg_left h.den_le h.dx.le
  rw [r,← mul_div_assoc,le_div_iff₀ h.den]
  exact h₁.trans_eq (by ring)

theorem Rates.rhi (h : Rates a b x y) : (r x y)^2 ≤ 100*a := by
  have he : 1-x^2 ≤ 1-y^2 := sub_le_sub_left (pow_le_pow_left₀ h.y0 h.yx 2) _
  apply (pow_le_pow_left₀ h.rpos.le h.r_le 2).trans
  rw [sq]
  exact (mul_le_mul_of_nonneg_left he h.dx.le).trans h.ahi

theorem Rates.eqab (h : Rates a b x y) :
    4*a*b*(1-x^2*y^2) = (1-x)^2*(1-y^2) := by
  calc
    _ = (2*a*(1+x*y)) * (2*b*(1-x*y)) := by ring
    _ = _ := by rw [h.eqa,h.eqb]; ring

theorem Rates.r2 (h : Rates a b x y) :
    (r x y)^2 = 4*a*b*(1+x)^2*(1-y^2)/(1-x^2*y^2) := by
  rw [r,div_pow,div_eq_div_iff (pow_ne_zero _ h.den.ne') h.den.ne']
  linear_combination -(1+x)^2*(1-y^2)*(1-x^2*y^2) * h.eqab

theorem Rates.ab_le (h : Rates a b x y) : a*b ≤ (r x y)^2 := by
  rw [h.r2,le_div_iff₀ h.den]
  apply (mul_le_mul_of_nonneg_left h.den_le (mul_nonneg h.a0.le h.b0.le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.dy.le
  have he := one_le_pow₀ (show 1 ≤ 1+x by linarith only [h.x0]) (n:=2)
  nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg h.a0.le h.b0.le),
    mul_nonneg h.a0.le h.b0.le]

theorem Rates.r2_le (h : Rates a b x y) : (r x y)^2 ≤ 16*a*b := by
  rw [h.r2,div_le_iff₀ h.den]
  have hp := h.a0
  have hq := h.b0
  apply mul_le_mul _ h.dy_le h.dy.le (by positivity)
  have he : (1+x)^2 ≤ 4 := by nlinarith only [h.x1,h.x0]
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hp.le hq.le)]

theorem Arc.sp (h : Arc τ s c) : 0 < s := by linarith only [h.t0,h.s0]
theorem Arc.cp (h : Arc τ s c) : 0 < c := by linarith only [h.c0]
theorem Arc.sl (h : Arc τ s c) : s ≤ 1 := (le_abs_self _).trans (RootSelect.unit_bounds h.circle).2
theorem Arc.cl (h : Arc τ s c) : c ≤ 1 := (le_abs_self _).trans (RootSelect.unit_bounds h.circle).1
theorem Arc.sc (h : Arc τ s c) : τ/16 ≤ s*c :=
  (show τ/16 = τ/4*(1/4) by ring).trans_le (mul_le_mul h.s0 h.c0 (by norm_num) h.sp.le)

theorem Scale.pos (h : Scale a τ S) (ha : 0 < a) (ht : 0 < τ) : 0 < S := by
  have hp : 0 < a*τ^2*S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^40) h
  exact pos_of_mul_pos_right hp (by positivity)

end RareRoot
