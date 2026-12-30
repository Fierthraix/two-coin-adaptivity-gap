import TapeDelete
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt

/-!
Uniform binomial atom bound.  A block starting below the mean and containing
one more than ⌊√m/32⌋ successive counts carries at least half the initial
atom at every count. Reflection covers initial counts above the mean.
-/
noncomputable section
namespace BinomialAtom
open Tape Finset

variable {m i r t : ℕ} {p : ℝ}

theorem nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (m i : ℕ) : 0 ≤ bino p m i := by
  have h := sub_nonneg.mpr hq
  unfold bino
  positivity

theorem total (m : ℕ) (p : ℝ) : ∑ i ∈ range (m+1), bino p m i = 1 := by
  calc
    _ = (p+(1-p))^m := by
      rw [add_pow]
      apply sum_congr rfl
      intro i _
      unfold bino
      ring
    _ = 1 := by rw [show p+(1-p) = 1 by ring, one_pow]

theorem adjacent (hi : i < m) (p : ℝ) :
    ((i:ℝ)+1) * (1-p) * bino p m (i+1) = ((m:ℝ)-i) * p * bino p m i := by
  have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq m i)
  push_cast [Nat.cast_sub hi.le] at e
  unfold bino
  rw [show m-i = m-(i+1)+1 by omega, pow_succ, pow_succ]
  linear_combination p^(i+1) * (1-p)^(m-(i+1)+1) * e

/-- The favorable direction extends at least r places. -/
theorem room (hi : (i:ℝ) ≤ m*p) (hq : p ≤ 7/8) (hr : 32*(r:ℝ) ≤ m) :
    i+r ≤ m := by
  have h := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m)
  have he : (i:ℝ) + r ≤ m := by linarith
  exact_mod_cast he

/-- Loss over a single step is at most 1/(2r+2) of the current atom. -/
theorem step (hi : (i:ℝ) ≤ m*p) (hp : 1/8 ≤ p) (hq : p ≤ 7/8)
    (hr : 32*(r:ℝ) ≤ m) (hs : 1024*(r:ℝ)^2 ≤ m) (ht : t < r) :
    (2*(r:ℝ)+1) * bino p m (i+t) ≤ (2*(r:ℝ)+2) * bino p m (i+t+1) := by
  have htr : (t:ℝ) + 1 ≤ r := by exact_mod_cast ht
  have h1 : 1 ≤ (r:ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hq' := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m)
  have hgap : (m:ℝ)/16 ≤ (m:ℝ)-((i+t:ℕ):ℝ) := by push_cast; linarith
  have hL : (m:ℝ)/128 ≤ ((m:ℝ)-((i+t:ℕ):ℝ))*p := by
    have := mul_le_mul hgap hp (by norm_num) (by linarith : 0 ≤ (m:ℝ)-((i+t:ℕ):ℝ))
    linarith
  have ht' : (((i+t:ℕ):ℝ)+1) * (1-p) ≤ ((m:ℝ)-((i+t:ℕ):ℝ))*p + r := by
    push_cast
    linarith
  have hsmall : (2*(r:ℝ)+1)*r ≤ (m:ℝ)/128 := by nlinarith
  have hb : (2*(r:ℝ)+1) * ((((i+t:ℕ):ℝ)+1) * (1-p)) ≤
      (2*(r:ℝ)+2) * (((m:ℝ)-((i+t:ℕ):ℝ))*p) := by
    have := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*(r:ℝ)+1)
    linarith
  have him : i+t < m := by have := room hi hq hr; omega
  have hpos : 0 < (((i+t:ℕ):ℝ)+1) * (1-p) := by
    have : 0 < 1-p := by linarith
    positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  have hbn := nonneg (by linarith : 0 ≤ p) (by linarith) m (i+t)
  calc
    _ = (2*(r:ℝ)+1) * ((((i+t:ℕ):ℝ)+1) * (1-p)) * bino p m (i+t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hbn
    _ = _ := by rw [mul_assoc, ← adjacent him p]; ring

theorem persistence (hi : (i:ℝ) ≤ m*p) (hp : 1/8 ≤ p) (hq : p ≤ 7/8)
    (hr : 32*(r:ℝ) ≤ m) (hs : 1024*(r:ℝ)^2 ≤ m) (ht : t ≤ r) :
    (2*(r:ℝ)+2-t) * bino p m i ≤ (2*(r:ℝ)+2) * bino p m (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h0 := nonneg (by linarith : 0 ≤ p) (by linarith) m i
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega))
      (by positivity : 0 ≤ 2*(r:ℝ)+1)
    have h2 := mul_le_mul_of_nonneg_left (step hi hp hq hr hs ht)
      (by positivity : 0 ≤ 2*(r:ℝ)+2)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(r:ℝ)+2)).mp
    rw [Nat.cast_succ, ← Nat.add_assoc]
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) h0
    linarith

theorem half_mass (hi : (i:ℝ) ≤ m*p) (hp : 1/8 ≤ p) (hq : p ≤ 7/8)
    (hr : 32*(r:ℝ) ≤ m) (hs : 1024*(r:ℝ)^2 ≤ m) (ht : t ≤ r) :
    bino p m i / 2 ≤ bino p m (i+t) := by
  have h0 := nonneg (by linarith : 0 ≤ p) (by linarith) m i
  have h1 : (t:ℝ) ≤ r := by exact_mod_cast ht
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(r:ℝ)+2)).mp
  have h2 := persistence hi hp hq hr hs ht
  have h3 := mul_nonneg (by linarith : 0 ≤ (r:ℝ)+1-t) h0
  linarith

theorem block (hi : (i:ℝ) ≤ m*p) (hp : 1/8 ≤ p) (hq : p ≤ 7/8)
    (hr : 32*(r:ℝ) ≤ m) (hs : 1024*(r:ℝ)^2 ≤ m) :
    ((r:ℝ)+1) * bino p m i ≤ 2 := by
  have hn := nonneg (by linarith : 0 ≤ p) (by linarith) m
  have hsi : i + (r+1) ≤ m+1 := by have := room hi hq hr; omega
  have h1 : ∑ j ∈ range (i + (r+1)), bino p m j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hsi) (fun j _ _ => hn j)).trans
      (total m p).le
  rw [sum_range_add] at h1
  have hfirst : 0 ≤ ∑ j ∈ range i, bino p m j :=
    sum_nonneg fun j _ => hn j
  have h2 : ∑ _t ∈ range (r+1), bino p m i / 2 ≤ ∑ t ∈ range (r+1), bino p m (i+t) :=
    sum_le_sum fun _ ht => half_mass hi hp hq hr hs (Nat.le_of_lt_succ (mem_range.mp ht))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at h2
  linarith

theorem window (m : ℕ) :
    ∃ r : ℕ, 32*(r:ℝ) ≤ m ∧ 1024*(r:ℝ)^2 ≤ m ∧ Real.sqrt m ≤ 32*((r:ℝ)+1) := by
  let r := m.sqrt / 32
  have hr : 32*r ≤ m.sqrt := by unfold r; omega
  have ht : m.sqrt+1 ≤ 32*(r+1) := by unfold r; omega
  refine ⟨r, ?_, ?_, ?_⟩
  · exact_mod_cast hr.trans (Nat.sqrt_le_self m)
  · have h1 : 32*(r:ℝ) ≤ m.sqrt := by exact_mod_cast hr
    have h2 : (m.sqrt:ℝ) ^ 2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
  · have h1 : (m.sqrt:ℝ)+1 ≤ 32*((r:ℝ)+1) := by exact_mod_cast ht
    apply le_trans _ h1
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' m).le⟩

theorem below_mean (hm : 1 ≤ m) (hi : (i:ℝ) ≤ m*p) (hp : 1/8 ≤ p) (hq : p ≤ 7/8) :
    bino p m i ≤ 64 / Real.sqrt (m:ℝ) := by
  obtain ⟨r,hr,hs,ht⟩ := window m
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos hpos)]
  have h := mul_le_mul_of_nonneg_right ht
    (nonneg (by linarith : 0 ≤ p) (by linarith) m i)
  linarith [block hi hp hq hr hs]

/-- Uniform anti-concentration for every count, including the two endpoints. -/
theorem atom_le {m i : ℕ} {p : ℝ} (hm : 1 ≤ m) (hi : i ≤ m) (hp : 1/8 ≤ p) (hq : p ≤ 7/8) :
    (m.choose i : ℝ) * p^i * (1-p)^(m-i) ≤ 64 / Real.sqrt (m : ℝ) := by
  by_cases h : (i:ℝ) ≤ m*p
  · exact below_mean hm h hp hq
  · have hh : ((m-i:ℕ):ℝ) ≤ m*(1-p) := by rw [Nat.cast_sub hi]; linarith
    have hb := below_mean hm hh (by linarith) (by linarith)
    rw [bino, Nat.choose_symm hi, Nat.sub_sub_self hi, sub_sub_cancel, mul_right_comm] at hb
    exact hb

end BinomialAtom

