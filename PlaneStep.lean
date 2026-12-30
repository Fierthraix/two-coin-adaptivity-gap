import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One conditional fourth moment in the end-region policy plane estimate.
The two reverse weights sum to 1 + 1/(k+1).  Keeping their linear Taylor
terms together turns the first-order error into exactly 4/(k+1).
-/
noncomputable section
namespace PlaneStep

def C : ℝ := 96000

theorem C_pos : 0 < C := by norm_num [C]

theorem expansion (r q : ℝ) (hq : 0 < q) :
    r^4 / q^3 = q + 4*(r-q) + (r-q)^2 * ((r^2 + 2*r*q + 3*q^2)/q^3) := by
  field_simp
  ring

theorem branch {r q E : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 1/20 ≤ q) (hq' : q ≤ 1) (he : |r-q| ≤ E) :
    r^4 / q^3 ≤ q + 4*(r-q) + 48000*E^2 := by
  have hq0 : 0 < q := by linarith
  have hcoeff : (r^2 + 2*r*q + 3*q^2)/q^3 ≤ 48000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hr hr' 2, pow_le_pow_left₀ hq0.le hq' 2,
      mul_le_mul hr' hq' hq0.le zero_le_one,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hq 3]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  rw [expansion r q hq0]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (by norm_num))) _

theorem deviation {x t q E : ℝ} (ht : 0 < t) (he : |x - t*q| ≤ E*t) :
    |x/t-q| ≤ E := by
  rw [show x/t - q = (x - t*q)/t by field_simp, abs_div, abs_of_pos ht]
  exact (div_le_iff₀ ht).mpr he

/-- Uniform bound for the conditional fourth moment of the two branch weights.
    The proof also works without the restriction d ≤ K. -/
theorem fourth {K d k i : ℕ} {p δ : ℝ} (hp : 1/20 ≤ p) (hp' : p ≤ 19/20)
    (hk : K ≤ k) (hK : 1 ≤ K) (hi : i ≤ k) (hd : d ≤ K) (hδ : 0 ≤ δ)
    (he : |(i:ℝ)-(k:ℝ)*p| ≤ δ*K + 2*d+1) :
    ((k+1-i:ℝ)/(k+1))^4/(1-p)^3 + ((i+1:ℝ)/(k+1))^4/p^3 ≤
      1 + C*((δ + (2*d+2)/(K:ℝ))^2 + 1/(K:ℝ)) := by
  have _ := hd
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast hK
  have hk' : (K:ℝ) ≤ k+1 := by linarith [show (K:ℝ) ≤ k by exact_mod_cast hk]
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  let E : ℝ := δ + (2*d+2)/(K:ℝ)
  have hE : δ*(K:ℝ) + 2*d + 2 ≤ E*(k+1) := by
    calc
      _ = E*K := by unfold E; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk' (by unfold E; positivity)
  obtain ⟨hm,hp1⟩ := abs_le.mp he
  have hpos : 0 < (k+1:ℝ) := by positivity
  have ha : |(k+1-i:ℝ)/(k+1) - (1-p)| ≤ E := by
    apply deviation hpos
    rw [abs_le]
    constructor <;> linarith
  have hb : |(i+1:ℝ)/(k+1) - p| ≤ E := by
    apply deviation hpos
    rw [abs_le]
    constructor <;> linarith
  have hleft := branch (div_nonneg (by linarith) hpos.le)
    ((div_le_iff₀ hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (by linarith) (by linarith) ha
  have hright := branch (by positivity) ((div_le_iff₀ hpos).mpr (by linarith))
    hp (by linarith) hb
  have hadd : (k+1-i:ℝ)/(k+1) + (i+1:ℝ)/(k+1) = 1 + 1/(k+1:ℝ) := by
    field_simp
    ring
  have hfinal : 1/(k+1:ℝ) ≤ 1/(K:ℝ) := one_div_le_one_div_of_le hK0 hk'
  change _ ≤ 1 + 96000*(E^2 + 1/(K:ℝ))
  linarith only [hleft, hright, hadd, hfinal, show 0 ≤ 1/(K:ℝ) by positivity]

end PlaneStep
