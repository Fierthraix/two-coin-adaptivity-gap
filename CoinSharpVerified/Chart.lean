import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp

namespace Chart

/-- Bilinear representation of the centered, rotated characteristic symbol. -/
def R (D E c s u v a b : ℝ) := c*a*v-D*s*a*u+E*s*b*v
def I (D E c s u v a b : ℝ) := s*b*u+E*c*a*u-D*c*b*v

theorem branch (D E c s x y : ℝ) (hx : D = x*(1-E*y)) (hy : E = y*(1-D*x)) :
    R D E c s c (x*s) s (-y*c) = 0 ∧ I D E c s c (x*s) s (-y*c) = 0 ∧
    R D E c s (x*c) s (y*s) (-c) = 0 ∧ I D E c s (x*c) s (y*s) (-c) = 0 := by
  unfold R I
  constructor
  · rw [hx]; ring
  constructor
  · rw [hy]; ring
  constructor
  · rw [hy]; ring
  · rw [hx]; ring

theorem determinant (D E c s x y u v : ℝ) (hx : D = x*(1-E*y))
    (hy : E = y*(1-D*x)) :
    R D E c s u v 1 0 * I D E c s u v 0 1 -
      R D E c s u v 0 1 * I D E c s u v 1 0 =
      -(1-E*y)*(c*v-x*s*u)*(x*c*v-s*u) := by
  unfold R I
  linear_combination ((D+x)*c*s*u*v - (c*v)^2-(s*u)^2) * hx - E*c*s*u*v * hy

theorem jacobian (D E c s x y L B : ℝ) (hl : L ≠ 0) (hb : B ≠ 0) :
    ((1-E*y)*L*s/B)*((1-D*x)*c*B/L) - (E*x*s*B/L)*(D*y*c*L/B)
      = s*c*(1-E*y-D*x) := by
  field_simp
  ring

theorem curvature_gap (c s x y : ℝ) :
    (c^2+x^2*s^2) - x^2*(s^2+y^2*c^2) = c^2*(1-x^2*y^2) := by ring

theorem interpolate {m n M C : ℝ} (hm : 0 < m) (hM : 0 < M) (hC : 0 ≤ C)
    (localBound : C^2 * M ≤ m^2) (globalBound : C*m ≤ n*M^3) :
    C^7 ≤ n*m^5 := by
  have h := pow_le_pow_left₀ (show 0 ≤ C^2*M by positivity) localBound 3
  have hh := mul_le_mul h globalBound (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < m*M^3 by positivity)
  linarith

end Chart
