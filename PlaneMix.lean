import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace PlaneMix
open Finset

def mix (a b : ℝ) := Real.sqrt (a * Real.sqrt (a*b))

theorem mix_nn (a b : ℝ) : 0 ≤ mix a b := Real.sqrt_nonneg _

theorem mix_one : mix 1 1 = 1 := by simp [mix]

theorem mono {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    mix a b ≤ mix c d := by
  unfold mix
  apply Real.sqrt_le_sqrt
  apply mul_le_mul hac _ (Real.sqrt_nonneg _) (ha.trans hac)
  apply Real.sqrt_le_sqrt
  exact (mul_le_mul_of_nonneg_left hbd ha).trans (mul_le_mul_of_nonneg_right hac hd)

private theorem sqrtPair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a*b) + Real.sqrt (c*d) ≤ Real.sqrt ((a+c)*(b+d)) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.sqrt_mul ha, Real.sqrt_mul hc]
  have e : (Real.sqrt a * Real.sqrt b + Real.sqrt c * Real.sqrt d)^2 +
        (Real.sqrt a * Real.sqrt d - Real.sqrt c * Real.sqrt b)^2 =
      (a+c)*(b+d) := by
    calc
      _ = ((Real.sqrt a)^2 + (Real.sqrt c)^2) *
          ((Real.sqrt b)^2 + (Real.sqrt d)^2) := by ring
      _ = _ := by rw [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans e.le

theorem pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mix a b + mix c d ≤ mix (a+c) (b+d) := by
  unfold mix
  apply (sqrtPair ha (Real.sqrt_nonneg _) hc (Real.sqrt_nonneg _)).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sqrtPair ha hb hc hd) (add_nonneg ha hc))

theorem rescale {r w u B : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    mix (w*u) ((r^4/w^3)*B) = r * mix u B := by
  have e : w*u*(r^4/w^3*B) = (r^2/w)^2*(u*B) := by
    field_simp
  unfold mix
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    show w*u*(r^2/w*Real.sqrt (u*B)) = r^2*(u*Real.sqrt (u*B)) by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem step {p r s u v A B : ℝ} (hp : 0 < p) (hq : p < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : r^4/(1-p)^3 + s^4/p^3 ≤ A) :
    r * mix u B + s * mix v B ≤ mix ((1-p)*u+p*v) (A*B) := by
  have hw := sub_pos.mpr hq
  rw [← rescale hr hw,← rescale hs hp]
  apply (pair (by positivity) (by positivity) (by positivity) (by positivity)).trans
  exact mono (by positivity) (mul_nonneg ha hb) le_rfl
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h hb)

private theorem sqrtSum (E : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i ∈ E, 0 ≤ f i) (hg : ∀ i ∈ E, 0 ≤ g i) :
    (∑ i ∈ E, Real.sqrt (f i*g i)) ≤ Real.sqrt ((∑ i ∈ E, f i) * ∑ i ∈ E, g i) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun i => Real.sqrt (f i))
    (fun i => Real.sqrt (g i))
  rw [Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hf i hi)),
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hg i hi))] at h
  rw [Finset.sum_congr rfl (fun i hi => Real.sqrt_mul (hf i hi) (g i))]
  exact h

theorem summed (E : Finset ℕ) (f : ℕ → ℝ) {B : ℝ}
    (hf : ∀ i ∈ E, 0 ≤ f i) (hb : 0 ≤ B) (hs : ∑ i ∈ E, f i ≤ 1) :
    ∑ i ∈ E, mix (f i) B ≤ mix 1 (E.card*B) := by
  have h := sqrtSum E f (fun _ => B) hf (fun _ _ => hb)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  apply le_trans _ (mono (Finset.sum_nonneg hf) (by positivity) hs
    (le_refl ((E.card:ℝ)*B)))
  unfold mix
  apply (sqrtSum E f (fun i => Real.sqrt (f i*B)) hf
    (fun _ _ => Real.sqrt_nonneg _)).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (Finset.sum_nonneg hf))

end PlaneMix
