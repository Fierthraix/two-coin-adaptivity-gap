import Rotation
import Transverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Critical graph geometry in §§4.2 and 4.4 of SharpUpper.
Here x and y denote λ and μ. The argument s is sin T and c is cos T.
The two transverse coordinates are w and τ z. -/
noncomputable section
namespace CriticalGeometry
open scoped Real

structure Arc (τ x y s c : ℝ) : Prop where
  t0 : 0 < τ
  t1 : τ ≤ 1
  s0 : τ/4 ≤ s
  s1 : s ≤ 2*τ
  c0 : 1/4 ≤ c
  circle : c^2+s^2 = 1
  x0 : 0 ≤ x
  x1 : x ≤ 9/10
  y0 : 0 ≤ y
  y1 : y ≤ 9/10
  short : y ≤ τ

def L (x s c : ℝ) := √(c^2+x^2*s^2)
def B (y s c : ℝ) := √(s^2+y^2*c^2)
def q₀ (τ x y : ℝ) := max (x*τ^3) y
def W (τ x s c : ℝ) := 2*τ^2*x*(1-x^2)*s*c/L x s c^4
def Z (τ y s c : ℝ) := -(2*τ^3*y*(1-y^2)*s*c/B y s c^4)
def D (x y : ℝ) := x*(1-y^2)/(1-x^2*y^2)
def E (x y : ℝ) := y*(1-x^2)/(1-x^2*y^2)

variable {τ x y s c : ℝ}

theorem arc_trig {T : ℝ}
    (ht : 0 < τ) (ht' : τ ≤ 1)
    (hs : τ/4 ≤ Real.sin T) (hs' : Real.sin T ≤ 2*τ) (hc : 1/4 ≤ Real.cos T)
    (hx : 0 ≤ x) (hx' : x ≤ 9/10) (hy : 0 ≤ y) (hy' : y ≤ 9/10) (h : y ≤ τ) :
    Arc τ x y (Real.sin T) (Real.cos T) :=
  ⟨ht,ht',hs,hs',hc,Real.cos_sq_add_sin_sq T,hx,hx',hy,hy',h⟩

theorem Lsq (x s c : ℝ) : L x s c ^ 2 = c^2+x^2*s^2 :=
  Real.sq_sqrt (by positivity)

theorem Bsq (y s c : ℝ) : B y s c ^ 2 = s^2+y^2*c^2 :=
  Real.sq_sqrt (by positivity)

namespace Arc
variable (h : Arc τ x y s c)
include h

theorem sp : 0 < s := by linarith only [h.t0,h.s0]
theorem cp : 0 < c := by linarith only [h.c0]
theorem sl : s ≤ 1 := by nlinarith only [h.circle,sq_nonneg c,sq_nonneg (s-1)]
theorem cl : c ≤ 1 := by nlinarith only [h.circle,sq_nonneg s,sq_nonneg (c-1)]
theorem xx : x^2 ≤ 81/100 := by linarith only [pow_le_pow_left₀ h.x0 h.x1 2]
theorem yy : y^2 ≤ 81/100 := by linarith only [pow_le_pow_left₀ h.y0 h.y1 2]
theorem den : 0 < 1-x^2*y^2 := by
  linarith only [mul_le_mul h.xx h.yy (sq_nonneg y) (by norm_num)]

theorem Lbounds : c ≤ L x s c ∧ L x s c ≤ 1 := by
  constructor
  · apply le_of_sq_le_sq _ (show 0 ≤ L x s c from Real.sqrt_nonneg _)
    rw [Lsq]
    exact le_add_of_nonneg_right (by positivity)
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [Lsq]
    linarith only [h.circle,mul_le_of_le_one_left (sq_nonneg s)
      (by linarith only [h.xx] : x^2 ≤ 1)]

theorem Bbounds : s ≤ B y s c ∧ B y s c ^ 2 ≤ 5*τ^2 := by
  constructor
  · apply le_of_sq_le_sq _ (show 0 ≤ B y s c from Real.sqrt_nonneg _)
    rw [Bsq]
    exact le_add_of_nonneg_right (by positivity)
  · rw [Bsq]
    have e := mul_le_of_le_one_right (sq_nonneg y)
      (pow_le_one₀ (n:=2) h.cp.le h.cl)
    linarith only [e,pow_le_pow_left₀ h.sp.le h.s1 2,pow_le_pow_left₀ h.y0 h.short 2]

theorem Lpos : 0 < L x s c := h.cp.trans_le h.Lbounds.1
theorem Bpos : 0 < B y s c := h.sp.trans_le h.Bbounds.1

theorem Drel : D x y = x*(1-E x y*y) := by
  have hh := h.den
  unfold D E
  field_simp [hh.ne',show 1-y^2*x^2 ≠ 0 by rw [mul_comm]; exact hh.ne']
  ring

theorem Erel : E x y = y*(1-D x y*x) := by
  have hh := h.den
  unfold E D
  field_simp [hh.ne',show 1-y^2*x^2 ≠ 0 by rw [mul_comm]; exact hh.ne']
  ring

theorem Dnonneg : 0 ≤ D x y := div_nonneg (mul_nonneg h.x0
  (by linarith only [h.yy])) h.den.le
theorem Enonneg : 0 ≤ E x y := div_nonneg (mul_nonneg h.y0
  (by linarith only [h.xx])) h.den.le
theorem Dle : D x y ≤ x := by
  rw [h.Drel]
  exact mul_le_of_le_one_right h.x0 (sub_le_self _ (mul_nonneg h.Enonneg h.y0))
theorem Ele : E x y ≤ y := by
  rw [h.Erel]
  exact mul_le_of_le_one_right h.y0 (sub_le_self _ (mul_nonneg h.Dnonneg h.x0))

theorem gap : 1/30 ≤ 1-E x y*y-D x y*x := by
  have he : 1-E x y*y-D x y*x = (1-x^2)*(1-y^2)/(1-x^2*y^2) := by
    have hh := h.den
    unfold D E
    field_simp [hh.ne',show 1-y^2*x^2 ≠ 0 by rw [mul_comm]; exact hh.ne']
    ring
  rw [he,le_div_iff₀ h.den]
  have ht := mul_le_mul (by linarith only [h.xx] : 19/100 ≤ 1-x^2)
    (by linarith only [h.yy] : 19/100 ≤ 1-y^2) (by norm_num)
    (by linarith only [h.xx])
  linarith only [ht,show 0 ≤ x^2*y^2 by positivity]

end Arc

namespace Arc
variable (h : Arc τ x y s c)
include h

theorem sc : τ/16 ≤ s*c ∧ s*c ≤ 2*τ := by
  have ht := h.t0
  exact ⟨by linarith only [mul_le_mul h.s0 h.c0 (by norm_num) h.sp.le],
    (mul_le_of_le_one_right h.sp.le h.cl).trans h.s1⟩

private theorem numerator {v : ℝ} (hv : v^2 ≤ 81/100) :
    τ/50 ≤ 2*(1-v^2)*s*c ∧ 2*(1-v^2)*s*c ≤ 4*τ := by
  have ht := h.t0
  have hl : 19/100 ≤ 1-v^2 := by linarith only [hv]
  have hu : 1-v^2 ≤ 1 := sub_le_self _ (sq_nonneg v)
  constructor
  · linarith only [mul_le_mul hl h.sc.1 (by positivity) (by linarith only [hl]),ht]
  · linarith only [mul_le_mul hu h.sc.2 (mul_nonneg h.sp.le h.cp.le) (by norm_num)]

theorem Wbounds :
    x*τ^3/50 ≤ W τ x s c ∧ W τ x s c ≤ 1024*(x*τ^3) := by
  have ht := h.t0
  have hx := h.x0
  have hL := h.Lpos
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (h.c0.trans h.Lbounds.1) 4
  have hu := pow_le_one₀ (n:=4) hL.le h.Lbounds.2
  obtain ⟨ha,hb⟩ := h.numerator h.xx
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ τ^2*x by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ τ^2*x by positivity)
  rw [W,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_left hu (show 0 ≤ x*τ^3 by positivity)]
  · linarith only [h2,mul_le_mul_of_nonneg_left hl (show 0 ≤ x*τ^3 by positivity)]

theorem Zbounds :
    y/1250 ≤ -Z τ y s c ∧ -Z τ y s c ≤ 1024*y := by
  have ht := h.t0
  have hy := h.y0
  have hB := h.Bpos
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ τ/4) (h.s0.trans h.Bbounds.1) 4
  have hu := pow_le_pow_left₀ (sq_nonneg _) h.Bbounds.2 2
  obtain ⟨ha,hb⟩ := h.numerator h.yy
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ τ^3*y by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ τ^3*y by positivity)
  rw [Z,neg_neg,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_left hu hy]
  · linarith only [h2,mul_le_mul_of_nonneg_left hl hy]

theorem curvature :
    q₀ τ x y / 1250 ≤ max |W τ x s c| |Z τ y s c| ∧
    max |W τ x s c| |Z τ y s c| ≤ 1024*q₀ τ x y := by
  have ht := h.t0
  have hx := h.x0
  have hy := h.y0
  have hw : 0 ≤ W τ x s c := (by positivity : 0 ≤ x*τ^3/50).trans h.Wbounds.1
  have hz : Z τ y s c ≤ 0 := by linarith only [h.Zbounds.1,hy]
  rw [abs_of_nonneg hw,abs_of_nonpos hz,q₀]
  constructor
  · rw [div_le_iff₀ (by norm_num),max_le_iff]
    constructor
    · linarith only [h.Wbounds.1,hw,le_max_left (W τ x s c) (-Z τ y s c)]
    · linarith only [h.Zbounds.1,le_max_right (W τ x s c) (-Z τ y s c)]
  · exact max_le (h.Wbounds.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (h.Zbounds.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))

end Arc

def length (u v : ℝ) := √(u^2+v^2)
def ex (u v : ℝ) := if length u v = 0 then 1 else u/length u v
def ey (u v : ℝ) := if length u v = 0 then 0 else v/length u v

theorem length_bounds (u v : ℝ) :
    max |u| |v| ≤ length u v ∧ length u v ≤ 2*max |u| |v| := by
  have he : length u v ^ 2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ length u v := Real.sqrt_nonneg _
  have hl := pow_le_pow_left₀ (abs_nonneg u) (le_max_left |u| |v|) 2
  have hr := pow_le_pow_left₀ (abs_nonneg v) (le_max_right |u| |v|) 2
  rw [sq_abs] at hl hr
  constructor
  · apply max_le <;> apply le_of_sq_le_sq _ hn <;> rw [sq_abs,he] <;>
      linarith only [sq_nonneg u,sq_nonneg v]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [he,hl,hr,sq_nonneg (max |u| |v|)]

theorem direction (u v : ℝ) :
    ex u v ^ 2 + ey u v ^ 2 = 1 ∧
    length u v * ex u v = u ∧ length u v * ey u v = v := by
  have he : length u v ^ 2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  unfold ex ey
  by_cases hz : length u v = 0
  · have hl := (length_bounds u v).1
    rw [hz,max_le_iff] at hl
    simp [abs_nonpos_iff.mp hl.1,abs_nonpos_iff.mp hl.2, length]
  · simp only [ite_eq_right hz]
    refine ⟨?_,mul_div_cancel₀ _ hz,mul_div_cancel₀ _ hz⟩
    rw [div_pow,div_pow,← add_div,← he,div_self (by positivity)]

namespace Arc
variable (h : Arc τ x y s c)
include h

theorem size :
    q₀ τ x y / 1250 ≤ length (W τ x s c) (Z τ y s c) ∧
    length (W τ x s c) (Z τ y s c) ≤ 2048*q₀ τ x y := by
  obtain ⟨hl,hr⟩ := length_bounds (W τ x s c) (Z τ y s c)
  exact ⟨h.curvature.1.trans hl, by linarith only [hr,h.curvature.2]⟩

/-- The direction controlling transverse Fourier cancellation, including
the identically flat case x = y = 0. -/
theorem projection (a b : ℝ) :
    let u := W τ x s c
    let v := Z τ y s c
    q₀ τ x y * |a*ex u v+b*ey u v| ≤ 1250*|a*u+b*v| := by
  let u := W τ x s c
  let v := Z τ y s c
  change q₀ τ x y * |a*ex u v+b*ey u v| ≤ 1250*|a*u+b*v|
  have he : length u v*(a*ex u v+b*ey u v) = a*u+b*v := by
    rw [mul_add,mul_left_comm _ a,mul_left_comm _ b,(direction u v).2.1,(direction u v).2.2]
  have hl : q₀ τ x y / 1250 ≤ length u v := h.size.1
  rw [← he,abs_mul,abs_of_nonneg (show 0 ≤ length u v from Real.sqrt_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (a*ex u v+b*ey u v))]

end Arc

/-- A real matrix acting on transverse coordinates with complex output. -/
structure Block where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ

def Block.det (m : Block) := m.a*m.e-m.b*m.d
def Block.act (m : Block) (u v : ℝ) : ℂ :=
  ((m.a*u+m.b*v:ℝ):ℂ)+((m.d*u+m.e*v:ℝ):ℂ)*Complex.I

def Block.controlled (m : Block) : Prop :=
  1/480 ≤ m.det ∧ |m.a| ≤ 12 ∧ |m.b| ≤ 12 ∧ |m.d| ≤ 12 ∧ |m.e| ≤ 12

/-- The normalized matrix in (8), with the second column divided by τ. -/
def J (τ x y s c : ℝ) : Block :=
  ⟨(1-E x y*y)*L x s c*s/B y s c, (E x y*x*s*B y s c/L x s c)/τ,
   D x y*y*c*L x s c/B y s c, ((1-D x y*x)*c*B y s c/L x s c)/τ⟩

/-- Actual derivative columns computed with the tangent vectors at (7). -/
def rootJacobian (τ x y s c : ℝ) : Block :=
  let l := L x s c
  let b := B y s c
  let R := Chart.R (D x y) (E x y) c s
  let I := Chart.I (D x y) (E x y) c s
  ⟨R (-(x*s)/l) (c/l) (s/b) (-(y*c)/b),
   R (c/l) (x*s/l) (y*c/b) (s/b) / τ,
   I (-(x*s)/l) (c/l) (s/b) (-(y*c)/b),
   I (c/l) (x*s/l) (y*c/b) (s/b) / τ⟩

namespace Arc
variable (h : Arc τ x y s c)
include h

theorem jacobian_eq : rootJacobian τ x y s c = J τ x y s c := by
  obtain ⟨h1,h2,h3,h4⟩ := Rotation.entries _ _ _ _ _ _ _ _ h.Lpos.ne' h.Bpos.ne'
    (Lsq _ _ _) (Bsq _ _ _) h.Drel h.Erel
  simp only [rootJacobian,J,h1,h2,h3,h4]

theorem det_eq : (J τ x y s c).det = s*c*(1-E x y*y-D x y*x)/τ := by
  rw [← Chart.jacobian _ _ _ _ _ _ _ _ h.Lpos.ne' h.Bpos.ne']
  unfold Block.det J
  dsimp only
  ring

theorem det_bounds : 1/480 ≤ (J τ x y s c).det ∧ (J τ x y s c).det ≤ 2 := by
  have ht := h.t0
  have hp := h.gap
  have hu : 1-E x y*y-D x y*x ≤ 1 := by
    linarith only [mul_nonneg h.Enonneg h.y0,mul_nonneg h.Dnonneg h.x0]
  rw [h.det_eq,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor
  · exact le_trans (by right; ring) (mul_le_mul h.sc.1 h.gap
      (by norm_num) (mul_nonneg h.sp.le h.cp.le))
  · exact (mul_le_of_le_one_right (mul_nonneg h.sp.le h.cp.le) hu).trans h.sc.2

theorem control : (J τ x y s c).controlled := by
  have ht := h.t0
  have hL := h.Lpos
  have hB := h.Bpos
  have hs := h.sp
  have hc := h.cp
  have hx := h.x0
  have hy := h.y0
  have hd := h.Dnonneg
  have he := h.Enonneg
  have hd' : D x y ≤ 1 := h.Dle.trans (by linarith only [h.x1])
  have he' : E x y ≤ 1 := h.Ele.trans (by linarith only [h.y1])
  have ha : 0 ≤ 1-E x y*y := sub_nonneg.mpr
    ((mul_le_of_le_one_left hy he').trans (by linarith only [h.y1]))
  have hb : 0 ≤ 1-D x y*x := sub_nonneg.mpr
    ((mul_le_of_le_one_left hx hd').trans (by linarith only [h.x1]))
  have h₁ : (1-E x y*y)*L x s c ≤ 1 :=
    (mul_le_of_le_one_left hL.le (sub_le_self _ (mul_nonneg he hy))).trans h.Lbounds.2
  have h₂ : E x y*x*s ≤ 1 :=
    (mul_le_of_le_one_left hs.le ((mul_le_of_le_one_left hx he').trans
      (by linarith only [h.x1]))).trans h.sl
  have h₃ : D x y*y*c*L x s c ≤ τ :=
    (mul_le_of_le_one_right (by positivity) h.Lbounds.2).trans
      ((mul_le_of_le_one_right (by positivity) h.cl).trans
        ((mul_le_of_le_one_left hy hd').trans h.short))
  have h₄ : (1-D x y*x)*c ≤ 1 :=
    (mul_le_of_le_one_left hc.le (sub_le_self _ (mul_nonneg hd hx))).trans h.cl
  have h₅ : B y s c ≤ 3*τ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h.Bbounds.2,sq_nonneg τ]
  have h₆ : 1/4 ≤ L x s c := h.c0.trans h.Lbounds.1
  have right (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : |(u*B y s c/L x s c)/τ| ≤ 12 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ ht,div_le_iff₀ hL]
    linarith only [mul_le_of_le_one_left hB.le hu',h₅,mul_le_mul_of_nonneg_left h₆ ht.le]
  refine ⟨h.det_bounds.1,?_,?_,?_,?_⟩ <;> simp only [J]
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ hB]
    linarith only [mul_le_of_le_one_left hs.le h₁,h.Bbounds.1,hB]
  · exact right _ (by positivity) h₂
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ hB]
    linarith only [h₃,h.s0,h.Bbounds.1,hB]
  · exact right _ (by positivity) h₄

end Arc

private theorem block_row {a b X Y r : ℝ} (ha : |a| ≤ 12) (hb : |b| ≤ 12)
    (hx : |X| ≤ r) (hy : |Y| ≤ r) : |a*X+b*Y| ≤ 24*r := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ha hx (abs_nonneg _) (by norm_num))
    (mul_le_mul hb hy (abs_nonneg _) (by norm_num))).trans ?_
  right; ring

theorem Block.bounds {m : Block} (hm : m.controlled) (u v : ℝ) :
    max |u| |v| ≤ 11520 * ‖m.act u v‖ ∧ ‖m.act u v‖ ≤ 48*max |u| |v| := by
  obtain ⟨hδ,ha,hb,hd,he⟩ := hm
  have h1 : |m.a*u+m.b*v| ≤ ‖m.act u v‖ := by
    simpa [Block.act] using Complex.abs_re_le_norm (m.act u v)
  have h2 : |m.d*u+m.e*v| ≤ ‖m.act u v‖ := by
    simpa [Block.act] using Complex.abs_im_le_norm (m.act u v)
  constructor
  · have bound (w : ℝ) (hw : |m.det*w| ≤ 24*‖m.act u v‖) :
        |w| ≤ 11520*‖m.act u v‖ := by
      rw [abs_mul,abs_of_nonneg (by linarith only [hδ] : 0 ≤ m.det)] at hw
      linarith only [hw,mul_le_mul_of_nonneg_right hδ (abs_nonneg w)]
    refine max_le (bound u ?_) (bound v ?_)
    · rw [show m.det*u = m.e*(m.a*u+m.b*v)+(-m.b)*(m.d*u+m.e*v) by unfold det; ring]
      exact block_row he (by rwa [abs_neg]) h1 h2
    · rw [show m.det*v = (-m.d)*(m.a*u+m.b*v)+m.a*(m.d*u+m.e*v) by unfold det; ring]
      exact block_row (by rwa [abs_neg]) ha h1 h2
  · have l := le_max_left |u| |v|
    have r := le_max_right |u| |v|
    unfold act
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [block_row ha hb l r, block_row hd he l r]

/-- Uniform bounds in the Euclidean norm on the input plane. -/
theorem Arc.jacobian (h : Arc τ x y s c) (u v : ℝ) :
    length u v / 23040 ≤ ‖(rootJacobian τ x y s c).act u v‖ ∧
    ‖(rootJacobian τ x y s c).act u v‖ ≤ 48 * length u v := by
  rw [h.jacobian_eq]
  obtain ⟨hl,hr⟩ := Block.bounds h.control u v
  obtain ⟨h₁,h₂⟩ := length_bounds u v
  constructor <;> linarith only [hl,hr,h₁,h₂]

/-- Uniform lower bound after rotation by the symbol prefactor of modulus two. -/
theorem Arc.transverse (h : Arc τ x y s c) {a : ℂ} (ha : ‖a‖ = 2)
    {u v : ℝ} (he : u^2+v^2 = 1) :
    1/11520 ≤ ‖a*(rootJacobian τ x y s c).act u v‖ ∧
    ‖a*(rootJacobian τ x y s c).act u v‖ ≤ 96 := by
  obtain ⟨hl,hr⟩ := h.jacobian u v
  rw [norm_mul,ha]
  rw [length,he,Real.sqrt_one] at hl hr
  constructor <;> linarith only [hl,hr]

/-- Directly in the coordinates of the graph acceleration. -/
theorem Arc.accel_projection (h : Arc τ x y s c) (X Y : ℝ) :
    let u := W τ x s c
    let v := Z τ y s c
    q₀ τ x y * |X*ex u v + Y/τ*ey u v| ≤
      1250*|2*τ^2*s*c * (X*x*(1-x^2)/(c^2+x^2*s^2)^2 -
        Y*y*(1-y^2)/(s^2+y^2*c^2)^2)| := by
  have ht := h.t0
  have eq : X * W τ x s c + Y/τ * Z τ y s c =
      2*τ^2*s*c * (X*x*(1-x^2)/(c^2+x^2*s^2)^2 -
        Y*y*(1-y^2)/(s^2+y^2*c^2)^2) := by
    rw [← Lsq,← Bsq,W,Z,← pow_mul,← pow_mul]
    have hl := h.Lpos
    have hb := h.Bpos
    field_simp
    ring
  rw [← eq]
  exact h.projection X (Y/τ)

open Real

def w₀ (x s c : ℝ) := arctan (x*s/c)
def z₀ (y s c : ℝ) := -arctan (y*c/s)

private theorem polar {a : ℝ} (b : ℝ) (ha : 0 < a) :
    cos (arctan (b/a)) = a/√(a^2+b^2) ∧ sin (arctan (b/a)) = b/√(a^2+b^2) := by
  rw [cos_arctan,sin_arctan,show 1+(b/a)^2 = (a^2+b^2)/a^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq ha.le]
  constructor <;> field_simp

theorem Arc.trig (h : Arc τ x y s c) :
    cos (w₀ x s c) = c/L x s c ∧ sin (w₀ x s c) = x*s/L x s c ∧
    cos (z₀ y s c) = s/B y s c ∧ sin (z₀ y s c) = -(y*c)/B y s c := by
  have hw := polar (x*s) h.cp
  have hz := polar (y*c) h.sp
  rw [mul_pow] at hw hz
  rw [w₀,z₀,cos_neg,sin_neg,neg_div]
  exact ⟨hw.1,hw.2,hz.1,congrArg Neg.neg hz.2⟩

/-- The rotated real equations in (7). -/
def reduced (d e s c w z : ℝ) : ℂ :=
  ((Chart.R d e c s (cos w) (sin w) (cos z) (sin z):ℝ):ℂ) +
  ((Chart.I d e c s (cos w) (sin w) (cos z) (sin z):ℝ):ℂ)*Complex.I

theorem Arc.root (h : Arc τ x y s c) :
    reduced (D x y) (E x y) s c (w₀ x s c) (z₀ y s c) = 0 := by
  obtain ⟨hc,hs,hd,he⟩ := h.trig
  have hl := h.Lpos
  have hb := h.Bpos
  rw [reduced,hc,hs,hd,he]
  have r : Chart.R (D x y) (E x y) c s (c/L x s c) (x*s/L x s c)
      (s/B y s c) (-(y*c)/B y s c) = 0 := by
    unfold Chart.R
    rw [h.Drel]
    field_simp
    ring
  have i : Chart.I (D x y) (E x y) c s (c/L x s c) (x*s/L x s c)
      (s/B y s c) (-(y*c)/B y s c) = 0 := by
    unfold Chart.I
    rw [h.Erel]
    field_simp
    ring
  simp [r,i]

private def tangent (d e s c τ w z : ℝ) : Block :=
  let r := Chart.R d e c s
  let i := Chart.I d e c s
  ⟨r (-sin w) (cos w) (cos z) (sin z), r (cos w) (sin w) (-sin z) (cos z)/τ,
   i (-sin w) (cos w) (cos z) (sin z), i (cos w) (sin w) (-sin z) (cos z)/τ⟩

private theorem reduced_derivative (d e s c τ w z u v : ℝ) :
    HasDerivAt (fun t : ℝ => reduced d e s c (w+t*u) (z+t*(v/τ)))
      ((tangent d e s c τ w z).act u v) 0 := by
  have hu := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add w
  have hv := ((hasDerivAt_id' (0:ℝ)).mul_const (v/τ)).const_add z
  have hr := ((((hv.cos.const_mul c).mul hu.sin).sub
    ((hv.cos.const_mul (d*s)).mul hu.cos)).add
    ((hv.sin.const_mul (e*s)).mul hu.sin))
  have hi := ((((hv.sin.const_mul s).mul hu.cos).add
    ((hv.cos.const_mul (e*c)).mul hu.cos)).sub
    ((hv.sin.const_mul (d*c)).mul hu.sin))
  have hh := hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)
  convert hh using 1
  · rfl
  · simp only [Block.act,tangent,Chart.R,Chart.I,zero_mul,add_zero,
      one_mul]
    congr 2 <;> push_cast <;> ring

/-- The actual directional derivative along the two normalized transverse axes. -/
theorem Arc.derivative (h : Arc τ x y s c) (u v : ℝ) :
    HasDerivAt (fun t : ℝ => reduced (D x y) (E x y) s c
      (w₀ x s c+t*u) (z₀ y s c+t*(v/τ))) ((J τ x y s c).act u v) 0 := by
  have ht : tangent (D x y) (E x y) s c τ (w₀ x s c) (z₀ y s c) =
      rootJacobian τ x y s c := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.trig
    simp only [tangent,rootJacobian,h₁,h₂,h₃,h₄,neg_div,neg_neg]
  rw [← h.jacobian_eq,← ht]
  exact reduced_derivative _ _ _ _ _ _ _ u v

def multiplier (T w z : ℝ) := -2 * Rotation.expi (z+w+π/2-T)

def pulled (a b T w z : ℝ) :=
  let ξ := z+w+π/2
  let η := z-w+π/2
  Rotation.symbol a b (2*T-ξ+η) (2*ξ) (2*η)

theorem pulled_eq (a b T w z : ℝ) :
    pulled a b T w z =
      multiplier T w z * reduced (1-a-b) (b-a) (sin T) (cos T) w z :=
  Rotation.cover a b T w z

theorem multiplier_norm (T w z : ℝ) : ‖multiplier T w z‖ = 2 := by
  rw [multiplier,norm_mul,norm_neg,Rotation.expi,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact Complex.norm_ofNat _

/-- The original complex symbol pulled back to a transverse line through (7). -/
def line (a b T τ x y u v : ℝ) (t : ℝ) :=
  pulled a b T (w₀ x (sin T) (cos T)+t*u) (z₀ y (sin T) (cos T)+t*(v/τ))

def linear (T τ x y u v : ℝ) :=
  multiplier T (w₀ x (sin T) (cos T)) (z₀ y (sin T) (cos T)) *
    (J τ x y (sin T) (cos T)).act u v

variable {T a b u v : ℝ}

theorem line_zero (h : Arc τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y) (u v : ℝ) :
    line a b T τ x y u v 0 = 0 := by
  rw [line,pulled_eq,hd,he,zero_mul,zero_mul,add_zero,add_zero,h.root,mul_zero]

theorem line_derivative (h : Arc τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y) (u v : ℝ) :
    HasDerivAt (line a b T τ x y u v) (linear T τ x y u v) 0 := by
  let m (t : ℝ) := multiplier T (w₀ x (sin T) (cos T)+t*u)
      (z₀ y (sin T) (cos T)+t*(v/τ))
  have hm : DifferentiableAt ℝ m 0 := by
    unfold m multiplier Rotation.expi
    fun_prop
  have d := hm.hasDerivAt.mul (h.derivative u v)
  simp only [zero_mul,add_zero,h.root,mul_zero,zero_add] at d
  unfold line
  simp_rw [pulled_eq,hd,he]
  simp only [m,zero_mul,add_zero] at d
  exact d

theorem linear_bounds (h : Arc τ x y (sin T) (cos T)) (hu : u^2+v^2 = 1) :
    1/11520 ≤ ‖linear T τ x y u v‖ ∧ ‖linear T τ x y u v‖ ≤ 96 := by
  have hm := multiplier_norm T (w₀ x (sin T) (cos T)) (z₀ y (sin T) (cos T))
  unfold linear
  rw [← h.jacobian_eq]
  exact h.transverse hm hu

/-! A nonlinear bound for the entire transverse support. Rewrite the symbol
as three harmonics and a constant to control the variation of its derivative. -/
open Rotation

private theorem expi_deriv (x : ℝ) :
    HasDerivAt expi (expi x * Complex.I) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp)
  rw [Complex.ofReal_one,one_mul] at h
  exact h

private theorem expi_lip (x y : ℝ) : ‖expi x-expi y‖ ≤ |x-y| := by
  have hd (t : ℝ) (_ : t ∈ Set.univ) := (expi_deriv t).differentiableAt
  have hu (t : ℝ) (_ : t ∈ Set.univ) : ‖deriv expi t‖ ≤ 1 := by
    rw [(expi_deriv t).deriv,norm_mul,Complex.norm_I,mul_one,expi,
      Complex.norm_exp_ofReal_mul_I]
  simpa only [one_mul,Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hd hu convex_univ
      (Set.mem_univ y) (Set.mem_univ x)

private theorem threeTerms (a b T w z : ℝ) :
    pulled a b T w z = 1-(a:ℂ) +
      a*expi (2*(z+w+π/2)) - ((1-b:ℝ):ℂ)*expi (-2*T+2*w) -
      b*expi (-2*T+2*(z+π/2)) := by
  unfold pulled symbol step
  dsimp only
  rw [show -(2*T-(z+w+π/2)+(z-w+π/2)) = -2*T+2*w by ring,
    show -2*T+2*(z+π/2) = (-2*T+2*w) + 2*(z-w+π/2) by ring,
    ← expi_add (-2*T+2*w) (2*(z-w+π/2))]
  push_cast
  ring

private def harmonic (a θ m : ℝ) : ℂ :=
  (a:ℂ)*(expi θ * ((m:ℂ)*Complex.I))

private theorem harmonic_deriv (f : ℝ → ℝ) (a m k t : ℝ)
    (hf : HasDerivAt f (k*m) t) :
    HasDerivAt (fun r : ℝ => (a:ℂ)*expi (f r)) ((k:ℂ)*harmonic a (f t) m) t := by
  have h := ((expi_deriv (f t)).scomp t hf).const_mul (a:ℂ)
  rw [Complex.real_smul] at h
  convert h using 1
  · rfl
  unfold harmonic
  push_cast
  ring

/-- The unscaled directional derivative at any point. -/
def tangentValue (a b T w z τ u v : ℝ) : ℂ :=
  harmonic a (2*(z+w+π/2)) (2*(v/τ+u)) -
  harmonic (1-b) (-2*T+2*w) (2*u) -
  harmonic b (-2*T+2*(z+π/2)) (2*(v/τ))

private theorem pulled_deriv {w z : ℝ → ℝ} {k t : ℝ}
    (hw : HasDerivAt w (k*u) t) (hz : HasDerivAt z (k*(v/τ)) t) :
    HasDerivAt (fun r => pulled a b T (w r) (z r))
      ((k:ℂ)*tangentValue a b T (w t) (z t) τ u v) t := by
  have h₁ := (((hz.add hw).add_const (π/2)).const_mul 2)
  have h₂ := (hw.const_mul 2).const_add (-2*T)
  have h₃ := ((hz.add_const (π/2)).const_mul 2).const_add (-2*T)
  rw [show 2*(k*(v/τ)+k*u) = k*(2*(v/τ+u)) by ring] at h₁
  rw [show 2*(k*u) = k*(2*u) by ring] at h₂
  rw [show 2*(k*(v/τ)) = k*(2*(v/τ)) by ring] at h₃
  have h := ((((harmonic_deriv _ a _ _ t h₁).const_add (1-(a:ℂ))).sub
    (harmonic_deriv _ (1-b) _ _ t h₂)).sub (harmonic_deriv _ b _ _ t h₃))
  simp_rw [threeTerms,tangentValue,mul_sub]
  exact h

theorem tangent_at_root (h : Arc τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y) (u v : ℝ) :
    tangentValue a b T (w₀ x (sin T) (cos T)) (z₀ y (sin T) (cos T)) τ u v =
      linear T τ x y u v := by
  let w := w₀ x (sin T) (cos T)
  let z := z₀ y (sin T) (cos T)
  have hw := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add w
  have hz := ((hasDerivAt_id' (0:ℝ)).mul_const (v/τ)).const_add z
  have d := pulled_deriv (a:=a) (b:=b) (T:=T) hw hz
  simp only [zero_mul,add_zero,Complex.ofReal_one,one_mul] at d
  exact d.unique (line_derivative h hd he u v)

/-- The transverse symbol Z on an arbitrary translated line. Here k = r/H. -/
def scaled (a b T τ x y k X Y u v : ℝ) (t : ℝ) :=
  pulled a b T (w₀ x (sin T) (cos T)+k*(X+t*u))
    (z₀ y (sin T) (cos T)+k*((Y+t*v)/τ)) / (k:ℂ)

def slope (a b T τ x y k X Y u v : ℝ) (t : ℝ) :=
  tangentValue a b T (w₀ x (sin T) (cos T)+k*(X+t*u))
    (z₀ y (sin T) (cos T)+k*((Y+t*v)/τ)) τ u v

variable {k X Y A F : ℝ}

theorem scaled_derivative (hk : 0 < k) (a b T τ x y X Y u v t : ℝ) :
    HasDerivAt (scaled a b T τ x y k X Y u v) (slope a b T τ x y k X Y u v t) t := by
  have hw := ((((hasDerivAt_id' t).mul_const u).const_add X).const_mul k).const_add
    (w₀ x (sin T) (cos T))
  have hz := (((((hasDerivAt_id' t).mul_const v).const_add Y).div_const τ).const_mul k).const_add
    (z₀ y (sin T) (cos T))
  simp only [one_mul] at hw hz
  have d := (pulled_deriv (a:=a) (b:=b) (T:=T) hw hz).div_const (k:ℂ)
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)] at d
  exact d

private theorem harmonic_lip {α β m r R : ℝ} (ha : |a| ≤ 1)
    (hd : |α-β| ≤ r) (hm : |m| ≤ R) :
    ‖harmonic a α m-harmonic a β m‖ ≤ r*R := by
  unfold harmonic
  rw [← mul_sub, ← sub_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (by positivity) ha).trans
  exact mul_le_mul ((expi_lip α β).trans hd) hm (abs_nonneg _) ((abs_nonneg _).trans hd)

private theorem tangent_lip {w z i j : ℝ}
    (ha : |a| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hi : |i| ≤ A) (hj : |j| ≤ A) (hu : |u| ≤ F) (hv : |v/τ| ≤ F) :
    ‖tangentValue a b T w z τ u v-tangentValue a b T (w+i) (z+j) τ u v‖ ≤
      48*A*F := by
  have h₁ := harmonic_lip (α:=2*(z+w+π/2)) (β:=2*(z+j+(w+i)+π/2))
    (m:=2*(v/τ+u)) ha
    (show |2*(z+w+π/2)-2*(z+j+(w+i)+π/2)| ≤ 4*A from
      abs_le.mpr ⟨by linarith only [abs_le.mp hi,abs_le.mp hj],
        by linarith only [abs_le.mp hi,abs_le.mp hj]⟩)
    (show |2*(v/τ+u)| ≤ 4*F from abs_le.mpr
      ⟨by linarith only [abs_le.mp hu,abs_le.mp hv],by linarith only [abs_le.mp hu,abs_le.mp hv]⟩)
  have h₂ := harmonic_lip (α:=-2*T+2*w) (β:=-2*T+2*(w+i)) (m:=2*u)
    (show |1-b| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩)
    (show |(-2*T+2*w)-(-2*T+2*(w+i))| ≤ 4*A from
      abs_le.mpr ⟨by linarith only [abs_le.mp hi],by linarith only [abs_le.mp hi]⟩)
    (show |2*u| ≤ 4*F from abs_le.mpr
      ⟨by linarith only [abs_le.mp hu],by linarith only [abs_le.mp hu]⟩)
  have h₃ := harmonic_lip (α:=-2*T+2*(z+π/2)) (β:=-2*T+2*(z+j+π/2)) (m:=2*(v/τ))
    (show |b| ≤ 1 by rwa [abs_of_nonneg hb])
    (show |(-2*T+2*(z+π/2))-(-2*T+2*(z+j+π/2))| ≤ 4*A from
      abs_le.mpr ⟨by linarith only [abs_le.mp hj],by linarith only [abs_le.mp hj]⟩)
    (show |2*(v/τ)| ≤ 4*F from abs_le.mpr
      ⟨by linarith only [abs_le.mp hv],by linarith only [abs_le.mp hv]⟩)
  unfold tangentValue
  rw [sub_sub_sub_comm]
  conv_lhs => arg 1; lhs; rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans (by right; ring)

/-- Quantitative first-derivative variation on the scaled disk, expressed
using the enclosing square and an arbitrary bound F on the direction. -/
theorem slope_near (h : Arc τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y)
    (ha : |a| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < k)
    (hu : |u| ≤ F) (hv : |v| ≤ F) (t : ℝ)
    (hx : |X+t*u| ≤ A) (hy : |Y+t*v| ≤ A) :
    ‖linear T τ x y u v - slope a b T τ x y k X Y u v t‖ ≤ 48*k*A*F/τ^2 := by
  have ht := h.t0
  have h₁ : |k*(X+t*u)| ≤ k*A/τ := by
    rw [abs_mul,abs_of_pos hk,le_div_iff₀ ht]
    exact (mul_le_of_le_one_right (by positivity) h.t1).trans
      (mul_le_mul_of_nonneg_left hx hk.le)
  have h₂ : |k*((Y+t*v)/τ)| ≤ k*A/τ := by
    rw [abs_mul,abs_of_pos hk,abs_div,abs_of_pos ht,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy ht.le) hk.le
  have h₃ : |u| ≤ F/τ := (le_div_iff₀ ht).mpr
    ((mul_le_of_le_one_right (abs_nonneg _) h.t1).trans hu)
  have h₄ : |v/τ| ≤ F/τ := by
    rw [abs_div,abs_of_pos ht]
    exact div_le_div_of_nonneg_right hv ht.le
  rw [← tangent_at_root h hd he,slope]
  apply (tangent_lip ha hb hb' h₁ h₂ h₃ h₄).trans
  right; field_simp

open MeasureTheory

/-- Nonvanishing of the actual transverse denominator in (9) for normalized
directions. Only integrability and support facts about the bump are required. -/
theorem denominator (h : Arc τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y)
    (ha : |a| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < k)
    (hu : u^2+v^2 = 1) (hsmall : 48*k*A/τ^2 ≤ 1/23040)
    {φ φ' : ℝ → ℂ} (hp : ∀ s, HasDerivAt φ (φ' s) s)
    (hi : Integrable φ) (hn : (∫ s, φ s) = 1) (hm : (∫ s, ‖φ s‖) = 1)
    (hzp : Integrable (scaled a b T τ x y k X Y u v * φ))
    (hzd : Integrable (scaled a b T τ x y k X Y u v * φ'))
    (hdp : Integrable (slope a b T τ x y k X Y u v * φ))
    (hs : ∀ t, φ t ≠ 0 → |X+t*u| ≤ A ∧ |Y+t*v| ≤ A) :
    1/23040 ≤ ‖∫ t, scaled a b T τ x y k X Y u v t * φ' t‖ := by
  have h1 : |u| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]; linarith only [hu,sq_nonneg v]
  have h2 : |v| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]; linarith only [hu,sq_nonneg u]
  have hh := (linear_bounds h hu).1
  have hpos : 48*k*A/τ^2 < ‖linear T τ x y u v‖ := by linarith only [hsmall,hh]
  have hbump := Transverse.denominator _ _ hpos hp
    (scaled_derivative hk a b T τ x y X Y u v) hi hn hm hzp hzd hdp
    (fun t ht => by
      simpa only [mul_one] using slope_near h hd he ha hb hb' hk h1 h2 t (hs t ht).1 (hs t ht).2)
  exact le_trans (by linarith only [hh,hsmall]) hbump.2

/-- On the same support, radial integration gives the symbol a uniform
linear lower bound away from zero. Here (u,v) is the point, not a unit vector. -/
theorem scaled_lower (h : Arc τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y)
    (ha : |a| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hk : 0 < k)
    (hu : |u| ≤ A) (hv : |v| ≤ A) (hsmall : 48*k*A/τ^2 ≤ 1/23040) :
    length u v / 23040 ≤ ‖scaled a b T τ x y k 0 0 u v 1‖ := by
  let P := scaled a b T τ x y k 0 0 u v
  let dP := slope a b T τ x y k 0 0 u v
  let m := linear T τ x y u v
  have h0 : P 0 = 0 := by
    unfold P scaled
    simp only [zero_mul,add_zero,zero_div,mul_zero,pulled_eq,hd,he,h.root]
  have hml : length u v / 11520 ≤ ‖m‖ := by
    change _ ≤ ‖multiplier _ _ _ * (J _ _ _ _ _).act _ _‖
    rw [norm_mul,multiplier_norm,← h.jacobian_eq]
    linarith only [(h.jacobian u v).1]
  let g (t : ℝ) := P t - (t:ℂ)*m
  have hg (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt g (dP t - m) (Set.Icc (0:ℝ) 1) t := by
    have h₁ := ((hasDerivAt_id' t).ofReal_comp.mul_const m)
    rw [Complex.ofReal_one,one_mul] at h₁
    exact ((scaled_derivative hk a b T τ x y 0 0 u v t).sub h₁).hasDerivWithinAt
  have bd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖dP t - m‖ ≤ length u v / 23040 := by
    have bound {z : ℝ} (hz : |z| ≤ A) : |0+t*z| ≤ A := by
      rw [zero_add,abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hz
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (length_bounds u v).1
    rw [norm_sub_rev]
    refine (slope_near h hd he ha hb hb' hk h₁ h₂ t (bound hu) (bound hv)).trans ?_
    have hw : 0 ≤ length u v := Real.sqrt_nonneg _
    rw [show 48*k*A*length u v/τ^2 = 48*k*A/τ^2 * length u v by ring]
    linarith only [mul_le_mul_of_nonneg_right hsmall hw]
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg bd (convex_Icc _ _)
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
  simp only [g,h0,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,sub_zero,
    norm_one,mul_one] at hh
  rw [norm_sub_rev] at hh
  change length u v / 23040 ≤ ‖P 1‖
  linarith only [hml,hh,norm_sub_norm_le m (P 1)]


/-- Exact projection at the original Fourier scales. With Q = H*q₀/r,
the lower bound on the multiplier is Q/1250. Equivalently use 1250 times
the phase acceleration in the cancellation hypothesis. -/
theorem Arc.fourier (h : Arc τ x y s c) {H r : ℝ} (hH : 0 < H) (hr : 0 < r)
    (X Y : ℝ) :
    let u := W τ x s c
    let v := Z τ y s c
    let ω := (r/H)*(X*ex u v+Y/τ*ey u v)
    let η := (r/H)*(Y/τ*ex u v-X*ey u v)
    let z := 2*τ^2*s*c*(X*x*(1-x^2)/(c^2+x^2*s^2)^2 -
      Y*y*(1-y^2)/(s^2+y^2*c^2)^2)
    ω^2+η^2 = r^2*((X/H)^2+(Y/(H*τ))^2) ∧
    ∃ d : ℝ, H*q₀ τ x y/r ≤ |d| ∧ d*ω = 1250*z := by
  have ht := h.t0
  let u := W τ x s c
  let v := Z τ y s c
  obtain ⟨hd,hx,hy⟩ := direction u v
  have hu : 0 ≤ length u v := Real.sqrt_nonneg _
  have he : X*u+Y/τ*v =
      2*τ^2*s*c * (X*x*(1-x^2)/(c^2+x^2*s^2)^2 -
        Y*y*(1-y^2)/(s^2+y^2*c^2)^2) := by
    unfold u v
    rw [← Lsq,← Bsq,W,Z,← pow_mul,← pow_mul]
    have hl := h.Lpos
    have hb := h.Bpos
    field_simp
    ring
  dsimp only
  constructor
  · change (r/H*(X*ex u v+Y/τ*ey u v))^2+(r/H*(Y/τ*ex u v-X*ey u v))^2 = _
    field_simp
    linear_combination (X^2*τ^2 + Y^2)*hd
  · refine ⟨1250*length u v*H/r,?_,?_⟩
    · have hl : q₀ τ x y/1250 ≤ length u v := h.size.1
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hl hH.le]) hr.le
    · rw [← he]
      change 1250*length u v*H/r * (r/H*(X*ex u v+Y/τ*ey u v)) = _
      field_simp
      linear_combination X*τ*hx + Y*hy

end CriticalGeometry

