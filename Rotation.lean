import Chart

/-! Frequency cover, signs and differential identities from SharpUpper §4. -/
noncomputable section
namespace Rotation
open Chart

def expi (t : ℝ) : ℂ := Complex.exp (↑t * Complex.I)
def step (a x : ℝ) : ℂ := 1 - a + a * expi x
def symbol (a b t x y : ℝ) : ℂ := step a x - expi (-t) * step b y
def centered (a x : ℝ) : ℂ := ↑(Real.cos x) - ↑((1-2*a)*Real.sin x) * Complex.I

theorem expi_add (x y : ℝ) : expi x * expi y = expi (x+y) := by
  simp [expi, add_mul, Complex.exp_add]

theorem trig (x : ℝ) :
    expi x = ↑(Real.cos x) + ↑(Real.sin x) * Complex.I := by
  simp [expi, Complex.exp_mul_I]

theorem center (a x : ℝ) : step a (2*x) = expi x * centered a x := by
  have h : centered a x = (1 - a) * expi (-x) + a * expi x := by
    rw [trig, trig, Real.cos_neg, Real.sin_neg, centered]
    push_cast
    ring
  have z : expi (x + -x) = 1 := by simp [expi]
  rw [step, h, mul_add, mul_left_comm (expi x) (1 - (a:ℂ)), expi_add, z,
    mul_left_comm (expi x) (a:ℂ), expi_add, two_mul]
  ring

theorem rotate (a b T x y : ℝ) :
    symbol a b (2*T-x+y) (2*x) (2*y) =
      expi (x-T) * (expi T * centered a x - expi (-T) * centered b y) := by
  rw [symbol, center, center, mul_sub, ← mul_assoc (expi (x-T)), expi_add, sub_add_cancel,
    ← mul_assoc (expi (x-T)), expi_add, ← mul_assoc, expi_add]
  rw [show -(2*T-x+y)+y = x-T + -T by ring]

theorem cover (a b T w z : ℝ) :
    let x := z+w+Real.pi/2
    let y := z-w+Real.pi/2
    let D := 1-a-b
    let E := b-a
    symbol a b (2*T-x+y) (2*x) (2*y) =
      -2 * expi (x-T) *
      (↑(R D E (Real.cos T) (Real.sin T) (Real.cos w) (Real.sin w)
        (Real.cos z) (Real.sin z)) +
      ↑(I D E (Real.cos T) (Real.sin T) (Real.cos w) (Real.sin w)
        (Real.cos z) (Real.sin z)) * Complex.I) := by
  dsimp only
  rw [rotate, mul_comm (-2:ℂ), mul_assoc]
  congr 1
  rw [trig, trig, centered, centered, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.sin_add, Real.cos_add, Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg]
  unfold R I
  apply Complex.ext <;> simp <;> ring

theorem shift (D E c s u v a b : ℝ) :
    R D E s (-c) v (-u) b (-a) = -I D E c s u v a b ∧
    I D E s (-c) v (-u) b (-a) = R D E c s u v a b := by
  unfold R I
  constructor <;> ring

theorem swap (D E c s u v a b : ℝ) :
    R E D s c a (-b) u (-v) = -I D E c s u v a b ∧
    I E D s c a (-b) u (-v) = -R D E c s u v a b := by
  unfold R I
  constructor <;> ring

/-- The two derivative columns at the first root. A unit-vector derivative
    replaces (u,v) by (-v,u). The L and B factors are the normalizers. -/
theorem entries (D E c s x y L B : ℝ) (hl : L ≠ 0) (hb : B ≠ 0)
    (hL : L^2 = c^2+x^2*s^2) (hB : B^2 = s^2+y^2*c^2)
    (hx : D = x*(1-E*y)) (hy : E = y*(1-D*x)) :
    R D E c s (-(x*s)/L) (c/L) (s/B) (-(y*c)/B) = (1-E*y)*L*s/B ∧
    R D E c s (c/L) (x*s/L) (y*c/B) (s/B) = E*x*s*B/L ∧
    I D E c s (-(x*s)/L) (c/L) (s/B) (-(y*c)/B) = D*y*c*L/B ∧
    I D E c s (c/L) (x*s/L) (y*c/B) (s/B) = (1-D*x)*c*B/L := by
  unfold R I
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    rw [hx, hL]
    ring
  · field_simp
    rw [hx, hB]
    ring
  · field_simp
    rw [hy, hL]
    ring
  · field_simp
    rw [hy, hB]
    ring

end Rotation
