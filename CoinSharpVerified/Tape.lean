import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- A deterministic transcript tree. Each branch specifies the next coin.
   Terminal coordinates are (first length, first heads, second length, second heads).
   For fixed lengths and heads each word pair has weight inv k i * inv l j. -/
noncomputable section
namespace Tape
open Finset

inductive Tree
  | leaf
  | first (tails heads : Tree)
  | second (tails heads : Tree)

abbrev Pay := ℕ → ℕ → ℕ → ℕ → ℝ

def total (w : Pay) : Tree → Pay
  | .leaf => w
  | .first u v => fun k i l j => total w u (k+1) i l j + total w v (k+1) (i+1) l j
  | .second u v => fun k i l j => total w u k i (l+1) j + total w v k i (l+1) (j+1)

def inv (k i : ℕ) : ℝ := 1 / k.choose i

def extSum (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n+1, i => extSum f n i + extSum f n (i+1)

theorem ext_nn (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) (n i : ℕ) : 0 ≤ extSum f n i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => rw [extSum]; exact add_nonneg (ih _) (ih _)

theorem binom (f : ℕ → ℝ) (n i : ℕ) :
    extSum f n i = ∑ r ∈ range (n+1), (n.choose r : ℝ) * f (i+r) := by
  induction n generalizing i with
  | zero => simp [extSum]
  | succ n ih =>
    rw [extSum,ih,ih,sum_range_succ' _ (n+1)]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
    rw [sum_range_succ' (fun r => (n.choose r : ℝ) * f (i+r)) n]
    rw [sum_range_succ (fun k => (n.choose (k+1):ℝ)*f (i+(k+1))) n]
    simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right]
    simp_rw [show ∀ k, i+1+k = i+(k+1) by intro k; omega]
    ring

theorem inv_nn (k i : ℕ) : 0 ≤ inv k i := by unfold inv; positivity

theorem inv_next (k i : ℕ) (h : i ≤ k) :
    inv (k+1) i = ((k:ℝ)+1-i) / (k+1:ℝ) * inv k i ∧
    inv (k+1) (i+1) = ((i:ℝ)+1) / (k+1:ℝ) * inv k i := by
  have hk : 0 < (k.choose i : ℝ) := by exact_mod_cast Nat.choose_pos h
  have ha : 0 < ((k+1).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ k+1)
  have hb : 0 < ((k+1).choose (i+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : i+1 ≤ k+1)
  have ht := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_mul_succ_eq k i)
  have hs := congrArg (fun a : ℕ => (a:ℝ)) (Nat.add_one_mul_choose_eq k i)
  push_cast [Nat.cast_sub (by omega : i ≤ k+1)] at ht hs
  unfold inv
  constructor <;> field_simp <;> linarith

theorem inv_mono (k i : ℕ) (h : i ≤ k) :
    inv k i ≤ inv (k+1) i + inv (k+1) (i+1) := by
  rw [(inv_next k i h).1,(inv_next k i h).2,← add_mul,← add_div]
  apply le_mul_of_one_le_left (inv_nn _ _)
  rw [le_div_iff₀ (by positivity : 0 < (k+1:ℝ))]
  linarith

def ticket (S : Finset ℕ) (K t : ℕ) := if t ∈ S then inv K t else 0

def budget (S : Finset ℕ) (K k i : ℕ) :=
  if k ≤ K then extSum (ticket S K) (K-k) i else 0

theorem budget_nn (S : Finset ℕ) (K k i : ℕ) : 0 ≤ budget S K k i := by
  unfold budget
  split
  · apply ext_nn
    intro j
    unfold ticket
    split
    · exact inv_nn _ _
    · exact le_rfl
  · exact le_rfl

theorem budget_decr (S : Finset ℕ) (K k i : ℕ) :
    budget S K (k+1) i + budget S K (k+1) (i+1) ≤ budget S K k i := by
  by_cases h : k+1 ≤ K
  · unfold budget
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega : k ≤ K),
      show K-k = K-(k+1)+1 by omega,extSum]
  · have hz (j : ℕ) : budget S K (k+1) j = 0 := by simp [budget,h]
    rw [hz,hz,add_zero]
    exact budget_nn _ _ _ _

theorem budget_lb (S : Finset ℕ) (K k i : ℕ) (hi : i ≤ k) (hk : k ≤ K)
    (hs : ∀ j, i ≤ j → j ≤ i+(K-k) → j ∈ S) :
    inv k i ≤ budget S K k i := by
  generalize he : K-k = d at *
  induction d generalizing k i with
  | zero =>
    have h : k = K := by omega
    subst k
    simp [budget,extSum,ticket,hs i le_rfl (by omega)]
  | succ d ih =>
    apply le_trans (inv_mono _ _ hi)
    apply le_trans _ (budget_decr _ _ _ _)
    exact add_le_add
      (ih (k+1) i (by omega) (by omega) (by omega) (fun j a b => hs _ a (by omega)))
      (ih (k+1) (i+1) (by omega) (by omega) (by omega) (fun j a b => hs _ (by omega) (by omega)))

theorem budget_start (S : Finset ℕ) (K : ℕ) : budget S K 0 0 ≤ S.card := by
  simp only [budget,Nat.zero_le,↓reduceIte,Nat.sub_zero,binom,zero_add]
  calc
    _ ≤ ∑ j ∈ range (K+1), if j ∈ S then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro j hj
      rw [mem_range] at hj
      have h : 0 < (K.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ K)
      unfold ticket inv
      split <;> simp [h.ne']
    _ ≤ _ := by
      rw [sum_boole]
      exact_mod_cast card_le_card (show (range (K+1)).filter (· ∈ S) ⊆ S from
        fun _ hj => (mem_filter.mp hj).2)

end Tape
