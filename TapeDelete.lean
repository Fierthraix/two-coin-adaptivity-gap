import Tape
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Tape
open Finset

def bino (p : ℝ) (k i : ℕ) := (k.choose i:ℝ) * p^i * (1-p)^(k-i)

theorem delete_one (p : ℝ) (k i : ℕ) :
    (1 - (i:ℝ)/(k+1:ℝ)) * bino p (k+1) i +
      ((i:ℝ)+1)/(k+1:ℝ) * bino p (k+1) (i+1) = bino p k i := by
  rcases lt_trichotomy i (k+1) with h|h|h
  · have e := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_mul_succ_eq k i)
    have f := congrArg (fun a : ℕ => (a:ℝ)) (Nat.add_one_mul_choose_eq k i)
    push_cast [Nat.cast_sub h.le] at e f
    unfold bino
    rw [show k+1-i=k-i+1 by omega,show k+1-(i+1)=k-i by omega,pow_succ,pow_succ]
    field_simp
    linear_combination -(p^i*(1-p)^(k-i)*(1-p))*e -
      (p^i*(1-p)^(k-i)*p)*f
  · subst i
    have hp : (k:ℝ)+1 ≠ 0 := by positivity
    simp [bino,hp]
  · simp [bino,Nat.choose_eq_zero_of_lt h,
      Nat.choose_eq_zero_of_lt (by omega : k+1<i+1),
      Nat.choose_eq_zero_of_lt (by omega : k<i)]

variable {ι : Type} [Fintype ι]

/-- Signed count differences. Weights may include the normalization factor. -/
def signedCounts (p q w : ι → ℝ) (k i l j : ℕ) :=
  ∑ a, w a * bino (p a) k i * bino (q a) l j

/-- Adjacent-split identity (1) of Sublinear.md. The common pair of
    shorter lengths is k,l. The variables i,j may be outside its support. -/
theorem deletion (p q w : ι → ℝ) (k i l j : ℕ) :
    (1-(i:ℝ)/(k+1:ℝ)) * signedCounts p q w (k+1) i l j +
    ((i:ℝ)+1)/(k+1:ℝ) * signedCounts p q w (k+1) (i+1) l j =
    (1-(j:ℝ)/(l+1:ℝ)) * signedCounts p q w k i (l+1) j +
    ((j:ℝ)+1)/(l+1:ℝ) * signedCounts p q w k i (l+1) (j+1) := by
  simp only [signedCounts,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  linear_combination (w a * bino (q a) l j) * delete_one (p a) k i -
    (w a * bino (p a) k i) * delete_one (q a) l j

/-- A single word pair with counts i,j has exactly this fraction of the
    signed count difference, for any signed finite mixture. -/
theorem per_path (p q w : ι → ℝ) (k i l j : ℕ) (hi : i ≤ k) (hj : j ≤ l) :
    inv k i * inv l j * signedCounts p q w k i l j =
      ∑ a, w a * ((p a)^i * (1-p a)^(k-i)) * ((q a)^j * (1-q a)^(l-j)) := by
  have ha : 0 < (k.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hb : 0 < (l.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [signedCounts,mul_sum]
  apply sum_congr rfl
  intro a _
  unfold inv bino
  field_simp

end Tape
