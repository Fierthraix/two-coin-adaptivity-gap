import TapeBox
noncomputable section
/-! Prefix accounting for the pooled plane argument. -/
namespace PlaneParts
open Tape Finset

def pool (u v : ℝ) (m : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = m then 1 else 0
  | d+1, i => v * pool u v m d i + u * pool u v m d (i+1)

variable {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
section
include hu hv

theorem pool_nn (m d i : ℕ) : 0 ≤ pool u v m d i := by
  induction d generalizing i with
  | zero => simp only [pool]; split <;> norm_num
  | succ d ih =>
    rw [pool]
    exact add_nonneg (mul_nonneg hv (ih _)) (mul_nonneg hu (ih _))

theorem pool_sum (m d i L : ℕ) :
    ∑ j ∈ range (L+1), pool u v m d (i+j) ≤ (u+v)^d := by
  induction d generalizing i with
  | zero =>
    rw [pow_zero]
    by_cases h : i ≤ m
    · simp only [pool,show ∀ j, i+j=m ↔ j=m-i by intro j; omega]
      rw [sum_ite_eq']
      split <;> norm_num
    · simp [pool,show ∀ j, i+j ≠ m by intro j; omega]
  | succ d ih =>
    simp only [pool,sum_add_distrib,← mul_sum]
    rw [pow_succ, mul_add, add_comm (_ * u)]
    have e (j : ℕ) : i+j+1=i+1+j := by omega
    simp_rw [e]
    linarith [mul_le_mul_of_nonneg_left (ih i) hv,
      mul_le_mul_of_nonneg_left (ih (i+1)) hu]

end

variable {p δ : ℝ} {K a d k i : ℕ}

def valid (p δ : ℝ) (K a d k i : ℕ) :=
  (i:ℝ) ≤ p*K + δ*K + d ∧ (k:ℝ)-i ≤ (1-p)*K + δ*K + d ∧
  i ≤ a+d ∧ k+a ≤ K+d+i

open Classical in
def mass (p δ : ℝ) (K a d k i : ℕ) :=
  if valid p δ K a d k i then inv k i else 0

theorem mass_nn (p δ : ℝ) (K a d k i : ℕ) : 0 ≤ mass p δ K a d k i := by
  unfold mass
  split
  · exact inv_nn _ _
  · exact le_rfl

theorem step (p δ : ℝ) (K a d k i : ℕ) (hi : i ≤ k) :
    mass p δ K a d (k+1) i ≤ ((k:ℝ)+1-i)/(k+1) * mass p δ K a d k i ∧
    mass p δ K a d (k+1) (i+1) ≤ ((i:ℝ)+1)/(k+1) * mass p δ K a d k i := by
  have he : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hu : 0 ≤ ((k:ℝ)+1-i)/(k+1) := div_nonneg (by linarith) (by positivity)
  constructor
  · unfold mass
    split
    next h =>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      push_cast at h₂
      rw [ite_eq_left (show valid p δ K a d k i from
        ⟨h₁,by linarith,h₃,by omega⟩),(inv_next k i hi).1]
    next => exact mul_nonneg hu (mass_nn _ _ _ _ _ _ _)
  · unfold mass
    split
    next h =>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      push_cast at h₁ h₂
      rw [ite_eq_left (show valid p δ K a d k i from
        ⟨by linarith,by linarith,by omega,by omega⟩),(inv_next k i hi).2]
    next => exact mul_nonneg (by positivity) (mass_nn _ _ _ _ _ _ _)

theorem weighted (p δ : ℝ) (K a d i : ℕ) :
    (K.choose i : ℝ) * mass p δ K a d K i ≤
      if i ∈ Icc (a-d) (a+d) then (1:ℝ) else 0 := by
  unfold mass
  split
  next h =>
    obtain ⟨_,_,_,_⟩ := h
    rw [ite_eq_left (mem_Icc.mpr (by omega)),inv]
    by_cases e : (K.choose i : ℝ) = 0
    · simp [e]
    rw [mul_one_div_cancel e]
  next =>
    rw [mul_zero]
    split <;> norm_num

theorem drift (hp : 0 ≤ p) (hq : p ≤ 1) (hk : K ≤ k)
    (h : valid p δ K a d k i) :
    |(i:ℝ)-(k:ℝ)*p| ≤ δ*K + 2*d+1 := by
  have h' : (K:ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_le]
  constructor <;> linarith [h.1,h.2.1,mul_le_mul_of_nonneg_left h' hp,
    mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hq), Nat.cast_nonneg (α:=ℝ) d]

theorem terminal (hp : 0 ≤ p) (hq : p ≤ 1) (hk : k ≤ K+d)
    (h1 : a ≤ i) (h2 : i ≤ a+d) (he : |(i:ℝ)-k*p| ≤ δ*K) :
    valid p δ K a d k i := by
  have h' : (k:ℝ) ≤ (K:ℝ)+d := by exact_mod_cast hk
  have hd := Nat.cast_nonneg (α:=ℝ) d
  refine ⟨?_,?_,h2,by omega⟩
  · linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left h' hp,
      mul_le_mul_of_nonneg_right hq hd]
  · linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hq),mul_nonneg hp hd]

end PlaneParts
