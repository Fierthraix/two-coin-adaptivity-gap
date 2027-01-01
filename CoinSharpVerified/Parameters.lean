import Primitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open CriticalGeometry Real Set

namespace Parameters

abbrev Param := ℝ × ℝ × ℝ × ℝ × ℝ

def τ (p : Param) := p.1
def l (p : Param) := p.2.1
def u (p : Param) := p.2.2.1
def v (p : Param) := p.2.2.2.1
def w (p : Param) := p.2.2.2.2
def μ (p : Param) := τ p * u p
def k (p : Param) := τ p ^ 2 * v p

def window := Icc (1/2 : ℝ) (6/5)
def compactBox : Set Param :=
  (Icc 0 1 ×ˢ Icc 0 (9/10) ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) ∩
  {p | μ p ≤ 9/10}

theorem compact : IsCompact compactBox := by
  apply IsCompact.inter_right (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  exact isClosed_le (by unfold μ τ u; fun_prop) continuous_const

variable {p : Param} {θ : ℝ}

theorem rates (hp : p ∈ compactBox) :
    τ p ∈ Icc 0 1 ∧ l p ∈ Icc 0 (9/10) ∧ μ p ∈ Icc 0 (9/10) ∧
    μ p ≤ τ p ∧ w p ∈ Icc 0 1 := by
  have ht : τ p ∈ Icc 0 1 := hp.1.1
  have hu : u p ∈ Icc 0 1 := hp.1.2.2.1
  exact ⟨ht, hp.1.2.1, ⟨mul_nonneg ht.1 hu.1,hp.2⟩,
    mul_le_of_le_one_right ht.1 hu.2, hp.1.2.2.2.2⟩

theorem trig {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hθ : θ ∈ window) :
    t/4 ≤ sin (t*θ) ∧ sin (t*θ) ≤ 2*t ∧ 1/4 ≤ cos (t*θ) := by
  obtain ⟨ht0,ht1⟩ := ht
  obtain ⟨hθ0,hθ1⟩ := hθ
  have h₀ : 0 ≤ t*θ := mul_nonneg ht0 (by linarith)
  have h₁ : t*θ ≤ 6/5 := (mul_le_of_le_one_left (by linarith) ht1).trans hθ1
  have h₂ := pow_le_pow_left₀ h₀ h₁ 2
  refine ⟨?_,(sin_le h₀).trans (by nlinarith),by linarith [one_sub_sq_div_two_le_cos (x := t*θ)]⟩
  have h := (le_abs_self _).trans (abs_sub_sin_le (t*θ))
  rw [abs_of_nonneg h₀] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ h₀]

theorem arc (hp : p ∈ compactBox) (ht : 0 < τ p) (hθ : θ ∈ window) :
    Arc (τ p) (l p) (μ p) (sin (τ p*θ)) (cos (τ p*θ)) := by
  obtain ⟨h,r,s,c,_⟩ := rates hp
  obtain ⟨a,b,d⟩ := trig h hθ
  exact arc_trig ht h.2 a b d r.1 r.2 s.1 s.2 c

def ratio (t x y : ℝ) := if x*t^3 + y = 0 then 1 else x*t^3/(x*t^3+y)

def param (t x y r : ℝ) : Param := (t, x, y/t, r/t^2, ratio t x y)

theorem of_rates {t x y r : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hx : x ∈ Icc 0 (9/10))
    (hy : y ∈ Icc 0 (9/10)) (hy' : y ≤ t) (hr : 0 < r) (hr' : 48*r*2/t^2 ≤ 1/23040) :
    param t x y r ∈ compactBox ∧ μ (param t x y r) = y ∧ k (param t x y r) = r := by
  have hm : μ (param t x y r) = y := mul_div_cancel₀ _ ht.ne'
  have hk : k (param t x y r) = r := mul_div_cancel₀ _ (pow_ne_zero _ ht.ne')
  have hr₁ : r/t^2 ≤ 1 := by
    rw [show 48*r*2/t^2 = 96*(r/t^2) by ring] at hr'
    linarith
  have hw : ratio t x y ∈ Icc 0 1 := by
    have hx₀ := hx.1
    have hy₀ := hy.1
    unfold ratio
    split
    · exact ⟨zero_le_one,le_rfl⟩
    next h =>
      exact ⟨by positivity,(div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
        (le_add_of_nonneg_right hy₀)⟩
  exact ⟨⟨⟨⟨ht.le,ht'⟩,hx,⟨div_nonneg hy.1 ht.le,(div_le_one ht).mpr hy'⟩,
    ⟨div_nonneg hr.le (sq_nonneg _),hr₁⟩,hw⟩,hm.le.trans hy.2⟩,hm,hk⟩

end Parameters
