import CriticalGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Directional primitives in fixed transverse coordinates. -/

noncomputable section
open scoped ContDiff
open CriticalGeometry Real

namespace Primitive

private def cut : ContDiffBump (0 : ℂ) :=
  ⟨1 / 200000, 1 / 100000, by norm_num, by norm_num⟩

def safe (z : ℂ) : ℂ := 1 - (cut z : ℂ)
def recip (z : ℂ) := safe z * z⁻¹

theorem recip_eq {z : ℂ} (h : 1/100000 ≤ ‖z‖) : z * recip z = 1 := by
  have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh : cut z = 0 := cut.zero_of_le_dist (by rw [dist_zero_right]; exact h)
  simp [recip, safe, hh, hz]

theorem recip_smooth (z : ℂ) : ContDiffAt ℝ ∞ recip z := by
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [cut.eventuallyEq_one] with w hw
    change cut w = 1 at hw
    simp [recip, safe, hw]
  have hc : ContDiffAt ℝ ∞ (fun w => (cut w : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.comp cut.contDiff).contDiffAt
  exact (contDiffAt_const.sub hc).mul (contDiffAt_id.inv hz)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def Dv (z : G → ℂ) (e : G → G) (g : G) := fderiv ℝ z g (e g)

def Q (p : ℕ) (f z : G → ℂ) (e : G → G) (g : G) :=
  f g * recip (z g) ^ p * recip (Dv z e g)

def P (p : ℕ) (f z : G → ℂ) (e : G → G) (g : G) :=
  z g * Q p f z e g

variable {z f : G → ℂ} {e : G → G} {g : G}

theorem smooth (p : ℕ) (hf : ContDiffAt ℝ ∞ f g)
    (hz : ContDiffAt ℝ ∞ z g) (he : ContDiffAt ℝ ∞ e g) :
    ContDiffAt ℝ ∞ (P p f z e) g ∧ ContDiffAt ℝ ∞ (Q p f z e) g := by
  have hd : ContDiffAt ℝ ∞ (Dv z e) g :=
    (hz.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply he
  have hq : ContDiffAt ℝ ∞ (Q p f z e) g :=
    (hf.mul (((recip_smooth _).comp g hz).pow p)).mul ((recip_smooth _).comp g hd)
  exact ⟨hz.mul hq,hq⟩

theorem vanish (p : ℕ) (hf : f g = 0) (z : G → ℂ) (e : G → G) :
    P p f z e g = 0 ∧ Q p f z e g = 0 := by simp [P,Q,hf]

theorem resolve (p : ℕ) (hf : ContDiffAt ℝ ∞ f g)
    (hz : ContDiffAt ℝ ∞ z g) (he : ContDiffAt ℝ ∞ e g)
    (hb : f g ≠ 0 → 1/100000 ≤ ‖Dv z e g‖ ∧ (p ≠ 0 → 1/100000 ≤ ‖z g‖)) :
    z g ^ p * Dv (P p f z e) e g - z g ^ (p+1) * Dv (Q p f z e) e g = f g := by
  have hq := (smooth p hf hz he).2.differentiableAt (by simp)
  have hd : Dv (P p f z e) e g = z g * Dv (Q p f z e) e g + Q p f z e g * Dv z e g := by
    unfold Dv P
    rw [fderiv_fun_mul (hz.differentiableAt (by simp)) hq]
    rfl
  rw [hd]
  calc
    _ = f g * (z g * recip (z g))^p * (Dv z e g * recip (Dv z e g)) := by unfold Q; ring
    _ = f g := by
      by_cases ht : f g = 0
      · rw [ht,zero_mul,zero_mul]
      rw [recip_eq (hb ht).1,mul_one]
      by_cases hp : p = 0
      · simp [hp]
      rw [recip_eq ((hb ht).2 hp),one_pow,mul_one]

end Primitive
