import PlaneMix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace RarePlaneMix
open Finset

def mix (a b : ℝ) := Real.sqrt (a * PlaneMix.mix a b)

theorem mix_nn (a b : ℝ) : 0 ≤ mix a b := Real.sqrt_nonneg _

theorem mix_one : mix 1 1 = 1 := by simp [mix,PlaneMix.mix_one]

theorem mono {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    mix a b ≤ mix c d := by
  unfold mix
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hac (PlaneMix.mono ha hd hac hbd) (PlaneMix.mix_nn _ _) (ha.trans hac)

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
  apply (sqrtPair ha (PlaneMix.mix_nn _ _) hc (PlaneMix.mix_nn _ _)).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (PlaneMix.pair ha hb hc hd) (add_nonneg ha hc))

theorem rescale {r w u B : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    mix (w*u) ((r^8/w^7)*B) = r * mix u B := by
  unfold mix
  rw [show r^8/w^7 = (r^2/w)^4/w^3 by field_simp,
    PlaneMix.rescale (r:=r^2/w) (by positivity) hw,
    show w*u*(r^2/w*PlaneMix.mix u B) = r^2*(u*PlaneMix.mix u B) by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem step {p r s u v A B : ℝ} (hp : 0 < p) (hq : p < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : r^8/(1-p)^7 + s^8/p^7 ≤ A) :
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
  have h := PlaneMix.summed E f hf hb hs
  unfold mix
  apply (sqrtSum E f (fun i => PlaneMix.mix (f i) B) hf
    (fun _ _ => PlaneMix.mix_nn _ _)).trans
  exact Real.sqrt_le_sqrt (mul_le_mul hs h (sum_nonneg (fun _ _ => PlaneMix.mix_nn _ _))
    zero_le_one)

theorem eighth {b : ℝ} (hb : 0 ≤ b) : mix 1 b ^ 8 = b := by
  rw [show 8=2*4 by rfl,pow_mul,mix,one_mul,Real.sq_sqrt (PlaneMix.mix_nn _ _),
    PlaneMix.mix,one_mul,one_mul,show 4=2*2 by rfl,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hb]

end RarePlaneMix
