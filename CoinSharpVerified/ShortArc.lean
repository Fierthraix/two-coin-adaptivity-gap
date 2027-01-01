import ShearMass
import Noncritical
import RateBand

/-! Physical cost of a regular arc with τ ≤ μ, in either orientation. -/
noncomputable section
namespace ShortArc
open Noncritical Real Oscillatory ShearMass RateBand CriticalGeometry Finset

structure Frame (p : Param) (S H a b : ℝ) (sw : Bool) : Prop where
  good : p ∈ box
  hτ : 0 < τ p
  hS : 0 < S
  hH : S ≤ H
  regular : 4 ≤ S * τ p ^ 2
  ha : a ∈ Set.Icc 0 1
  hb : b ∈ Set.Icc 0 1
  hd : 1-a-bias sw b = D (x p) (y p)
  he : bias sw b-a = E (x p) (y p)

variable {p : Param} {S H a b : ℝ} {sw : Bool} {N K F : ℕ}
  {G : Finset Cell} {u v : ℝ}

namespace Frame
variable (h : Frame p S H a b sw)
include h

theorem cancellation :
    driftX a b (sign sw) = shear p / y p * driftY a b (sign sw) ∧
    |driftY a b (sign sw)| ≤ y p := by
  have hy := (rates h.good).2.1
  have hm := (paramPos h.good h.hτ).1
  obtain ⟨hx',_,hg⟩ := gaps h.good
  have ht : 0 < 1-x p^2*y p^2 := by rw [mul_comm]; linarith
  have he : 0 < E (x p) (y p) := div_pos (mul_pos hm hx') ht
  have hd : E (x p) (y p) ≤ y p := by
    rw [E,div_le_iff₀ ht]
    apply mul_le_mul_of_nonneg_left _ hm.le
    apply sub_le_sub_left
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hy.1 (by linarith [hy.2]))
  have hdx : driftX a b (sign sw) = D (x p) (y p) := by
    rw [← h.hd]; cases sw <;> norm_num [sign,bias,driftX]; ring
  have hdy : driftY a b (sign sw) = E (x p) (y p) := by
    rw [← h.he]; cases sw <;> norm_num [sign,bias,driftY] <;> ring
  rw [hdx,hdy,abs_of_pos he,shear_eq h.good h.hτ]
  exact ⟨(div_mul_cancel₀ _ he.ne').symm,hd⟩

theorem noise : 2 ≤ H * τ p ∧ √H ≤ H * τ p := by
  have ht := h.hτ
  have ht' := (rates h.good).2.2.2.2
  have hh := h.hS.trans_le h.hH
  have hs := h.regular.trans (mul_le_mul_of_nonneg_right h.hH (sq_nonneg _))
  constructor
  · nlinarith [mul_le_of_le_one_right (mul_pos hh ht).le ht']
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left hs hh.le]⟩

theorem local_cost (hc : LocalMass.Cube N K F 2 H a b G) (tree : Tape.Tree)
    {A : ℝ} (ha : 1 ≤ A)
    (hs : ∀ z ∈ G, width p S (LocalMass.wide (sign sw) z-u)
      (LocalMass.narrow (sign sw) z-v) ≤ A) :
    (∑ z ∈ G, fraction tree N z) ≤ (279936 * H^2 * τ p)*A^2 := by
  have ht := h.hτ
  have hh := h.hS.trans_le h.hH
  have hp := h.hS
  obtain ⟨hy,hr⟩ := paramPos h.good ht
  have ha' := zero_lt_one.trans_le ha
  have hδ : H*τ p ≤ A*H*τ p := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) ha
  have h₀ : Assumptions H (A*H*τ p) a b (sign sw) :=
    ⟨h.noise.1.trans hδ,h.noise.2.trans hδ,hh.le,h.ha,h.hb,sign_abs _⟩
  have he := h.cancellation
  have hW : τ p ≤ ξ p := mul_le_of_le_one_left hr.le (by linarith [(rates h.good).2.1.2])
  apply le_trans (b:=279936*(A*H*ξ p)*(A*H*y p))
  swap
  · exact le_of_eq (by unfold τ; ring)
  apply local_box (u:=u) (v:=v) h₀ hc tree
    (mul_le_mul_of_nonneg_left hW (by positivity))
    (mul_le_mul_of_nonneg_left (short h.good) (by positivity)) _ he.1
  · exact (mul_le_mul_of_nonneg_left he.2 hh.le).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh.le ha) hy.le)
  · intro z hz
    have h₁ := (max_le_iff.mp (max_le_iff.mp (hs z hz)).2).1
    rw [freqW,abs_div,abs_of_pos (mul_pos hp hr),div_le_iff₀ (by positivity)] at h₁
    rw [mul_assoc]
    exact h₁.trans (by gcongr; exact h.hH)
  · intro z hz
    have h₁ := (max_le_iff.mp (max_le_iff.mp (hs z hz)).2).2
    rw [freqZ,abs_div,abs_of_pos (mul_pos hp hy),div_le_iff₀ (by positivity)] at h₁
    rw [mul_assoc]
    exact h₁.trans (by gcongr; exact h.hH)
  · rw [abs_div,abs_of_pos hy,τ,show |shear p| / y p * (A*H*(y p*ξ p)) =
      |shear p| * (A*H*ξ p) by field_simp]
    exact mul_le_mul_of_nonneg_right (shear_bound h.good) (by positivity)


def radius (p : Param) (S : ℝ) (sw : Bool) (u v : ℝ) (z : Cell) :=
  width p S (LocalMass.wide (sign sw) z-u) (LocalMass.narrow (sign sw) z-v)

theorem tail (hc : LocalMass.Cube N K F 2 H a b G) (tree : Tape.Tree) (u v : ℝ) :
    (∑ z ∈ G, fraction tree N z / (radius p S sw u v z)^7) ≤ 2239488 * H^2 * τ p := by
  let r := fun z => radius p S sw u v z - 1
  have hw (z) : 1 ≤ radius p S sw u v z := widthOne _ _ _ _
  have ht := h.hτ
  have hh : 0 ≤ 4 * (279936 * H^2 * τ p) := by positivity
  have hb (B : Finset Cell) (A : ℝ) (hB : B ⊆ G) (ha : 1 ≤ A)
      (hs : ∀ z ∈ B, r z ≤ A) : ∑ z ∈ B, fraction tree N z ≤
      4 * (279936 * H^2 * τ p) * A^2 := by
    have ht : ∀ z ∈ B, radius p S sw u v z ≤ 2*A := by
      intro z hz
      have he := hs z hz
      unfold r at he
      linarith
    exact (h.local_cost (fun k i j hz => hc k i j (hB hz)) tree (by linarith : 1 ≤ 2*A) ht).trans
      (le_of_eq (by ring))
  apply le_trans _ ((LocalMass.shellSum G (fraction tree N) r _
    (fun z _ => fractionNonneg _ _ z) (fun z _ => sub_nonneg.mpr (hw z))
    hh hb).trans (le_of_eq (by ring)))
  apply sum_le_sum
  intro z _
  rw [show 1+r z = radius p S sw u v z by unfold r; ring]
  exact div_le_div_of_nonneg_left (fractionNonneg _ _ _)
    (pow_pos (zero_lt_one.trans_le (hw z)) _) (pow_le_pow_right₀ (hw z) (by decide))

theorem gain : τ p / √(1+Q p S) ≤ 1 / S^((1:ℝ)/3) := by
  have ht := h.hτ
  have hs := h.hS
  have hy := (paramPos h.good ht).1
  have hy' : y p ^ 2 ≤ 1 := pow_le_one₀ hy.le (by linarith [(rates h.good).2.1.2])
  have hq : S*τ p^3 ≤ Q p S := le_div_self (by positivity) (by positivity) hy'
  have hq0 : 0 ≤ Q p S := (by positivity : 0 ≤ S * τ p ^3).trans hq
  have hr : 1 ≤ √(1+Q p S) := Real.one_le_sqrt.mpr (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,←Real.rpow_mul_natCast hs.le]
  norm_num
  have hh : 1+Q p S ≤ √(1+Q p S)^3 := by
    rw [pow_succ,sq_sqrt (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hr
  linarith

end Frame
end ShortArc
