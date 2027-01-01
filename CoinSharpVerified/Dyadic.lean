import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp

/-! Sums in SharpUpper §§4.6, 6. Analytic inputs are explicit hypotheses. -/
noncomputable section
namespace Dyadic
open Finset

theorem geometric (f : ℕ → ℝ) (C q : ℝ) (hc : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ i, f i ≤ C * q^i) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ C / (1-q) := by
  have H : (1-q) * (∑ i ∈ range N, f i) ≤ C * (1-q^N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have hu := mul_le_mul_of_nonneg_left (h n) (by linarith : 0 ≤ 1-q)
      linarith
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  linarith [show 0 ≤ C * q^N by positivity]

theorem angular (a : ℕ) (B : ℝ) (hb : 0 ≤ B) (f : ℕ → ℝ)
    (h : ∀ b ≤ a, f b ≤ B * (2:ℝ)^b / 2^a) :
    (∑ b ∈ range (a+1), f b) ≤ 2*B := by
  have hsum : (∑ b ∈ range (a+1), (2:ℝ)^b) = 2*2^a-1 := by
    clear h
    induction a with
    | zero => norm_num
    | succ a ih => rw [sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ b ∈ range (a+1), B * (2:ℝ)^b / 2^a :=
      sum_le_sum fun b h' => h b (Nat.le_of_lt_succ (mem_range.mp h'))
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith

theorem low (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ i, f i ≤ B * (2^i)^6) (j : ℕ) :
    (∑ i ∈ range (j+1), f i) ≤ 2 * (B * (2^j)^6) := by
  induction j with
  | zero =>
    have hv := h 0
    simp at hv ⊢
    linarith
  | succ j ih =>
    rw [sum_range_succ]
    have u := h (j+1)
    rw [pow_succ (2:ℝ) j] at u ⊢
    linarith [show 0 ≤ B * (2^j)^6 by positivity]

theorem high (f : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ i, f i ≤ A / (2:ℝ)^i) (j N : ℕ) :
    (∑ i ∈ range N, f (j+i)) ≤ 2 * (A / (2:ℝ)^j) := by
  have g := geometric (fun i => f (j+i)) (A / 2^j) (1/2) (by positivity)
    (by norm_num) (by norm_num) (fun i => (h (j+i)).trans (by
      rw [pow_add, div_pow, one_pow]; exact le_of_eq (by ring))) N
  exact g.trans (le_of_eq (by ring))

/-- The geometric envelope with crossover given by X^7 = A^6 B. -/
theorem envelope (f : ℕ → ℝ) {A B X : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < X) (he : X^7 = A^6*B)
    (hn : ∀ i, 0 ≤ f i)
    (hl : ∀ i, f i ≤ A / (2:ℝ)^i) (hg : ∀ i, f i ≤ B * (2^i)^6) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ 4*X := by
  have ex : ∃ j : ℕ, A / 2^j ≤ X := by
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt (A/X) (by norm_num : (1:ℝ)<2)
    exact ⟨j, (div_le_iff₀ (by positivity)).mpr (by
      linarith [(div_lt_iff₀ hx).mp h])⟩
  let j := Nat.find ex
  have hj : A / 2^j ≤ X := Nat.find_spec ex
  have hlower : ∑ i ∈ range j, f i ≤ 2*X := by
    cases h : j with
    | zero => simp [hx.le]
    | succ k =>
      have hp : X < A / 2^k := lt_of_not_ge
        (Nat.find_min ex (show k < j by omega))
      have ht := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp hp
      have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (show 0 ≤ X*2^k by positivity) ht.le 6) hb.le
      have hk : B * (2^k)^6 ≤ X := by
        apply le_of_mul_le_mul_left _ (show 0 < X^6 by positivity)
        linarith
      exact (low f B hb.le hg k).trans (by linarith)
  calc
    _ ≤ ∑ i ∈ range (j+N), f i := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun i _ _ => hn i)
    _ ≤ _ := by rw [sum_range_add]; linarith [high f A ha.le hl j N]

theorem root_seven {x : ℝ} (hx : 0 < x) (q : ℕ) :
    (x ^ ((q:ℝ)/7))^7 = x^q := by
  rw [← Real.rpow_mul_natCast hx.le, show (q:ℝ)/7 * ↑(7:ℕ) = q by norm_num,
    Real.rpow_natCast]

/-- (11) with an arbitrary common constant C. -/
theorem splitRange (f : ℕ → ℝ) {C m n : ℝ} (hc : 0 < C)
    (hm : 0 < m) (hn : 0 < n) (hf : ∀ i, 0 ≤ f i)
    (hl : ∀ i, f i ≤ C*m / 2^i)
    (hg : ∀ i, f i ≤ (C*n/m) * (2^i)^6) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ 4*(C*n^(1/7:ℝ)*m^(5/7:ℝ)) := by
  apply envelope f (by positivity : 0 < C*m) (by positivity : 0 < C*n/m)
    (by positivity) _ hf hl hg
  rw [mul_pow, mul_pow, show (n^(1/7:ℝ))^7 = n by simpa using root_seven hn 1,
    show (m^(5/7:ℝ))^7 = m^5 by simpa using root_seven hm 5]
  field_simp

/-- The pure constant-order bound summed across dyadic split ranges.
    For m_i ≤ n/2^i take nonnegative costs F i a obeying both bounds of (11).
    The index a is the exponent in M = 4^a. -/
theorem critical (F : ℕ → ℕ → ℝ) (m : ℕ → ℝ) {C n : ℝ} (hc : 0 < C) (hn : 0 < n)
    (hm : ∀ i, 0 < m i) (hmi : ∀ i, m i ≤ n / 2^i)
    (hf : ∀ i a, 0 ≤ F i a)
    (hl : ∀ i a, F i a ≤ C*m i / 2^a)
    (hg : ∀ i a, F i a ≤ (C*n/m i) * (2^a)^6) (N : ℕ → ℕ) (J : ℕ) :
    (∑ i ∈ range J, ∑ a ∈ range (N i), F i a) ≤ 16*C*n^(6/7:ℝ) := by
  have point (i : ℕ) :
      (∑ a ∈ range (N i), F i a) ≤ (4*C*n^(6/7:ℝ)) * (3/4:ℝ)^i := by
    apply (splitRange (F i) hc (hm i) hn (hf i) (hl i) (hg i) (N i)).trans
    have hs : n^(1/7:ℝ)*(m i)^(5/7:ℝ) ≤ n^(6/7:ℝ)*(3/4:ℝ)^i := by
      have hm' := hm i
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7 ≠ (0:ℕ))).mp
      rw [mul_pow, mul_pow, show (n^(1/7:ℝ))^7 = n by simpa using root_seven hn 1,
        show ((m i)^(5/7:ℝ))^7 = m i^5 by simpa using root_seven (hm i) 5,
        show (n^(6/7:ℝ))^7 = n^6 by simpa using root_seven hn 6]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm i).le (hmi i) 5) hn.le).trans
      calc
        _ = n^6 * ((1/2:ℝ)^5)^i := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, div_pow, div_pow (1:ℝ) 2 i, one_pow]
          ring
        _ ≤ _ := by
          rw [← pow_mul (3/4:ℝ), Nat.mul_comm i 7, pow_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by norm_num) i) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hs hc.le]
  have h := geometric _ (4*C*n^(6/7:ℝ)) (3/4) (by positivity)
    (by norm_num) (by norm_num) point J
  exact h.trans (le_of_eq (by ring))

end Dyadic
