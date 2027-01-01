import Score
import Dyadic

/-! Exact source comparison and reduction to (n+1) by (n+1) grids.
    D controls support size independently of the budget n. -/
noncomputable section
namespace Comparison
open Realize Score Finset

variable {n D : ℕ}

def fixed (n : ℕ) (P : Pair D) (k : ℕ) := cost (diff P) k (n-k) / 2

def adaptive (P : Pair D) (t : Policy n) := leaves (tv P) t 0 0 0 0

def eligible (n : ℕ) (P : Pair D) := ∃ k ≤ n, 0 < fixed n P k

/-- For B ≥ 0 this is the upper bound on the best adaptive to best fixed ratio.
    The finite maximum may be selected separately for each policy. -/
def Upper (n : ℕ) (B : ℝ) : Prop :=
  ∀ D (P : Pair D), eligible n P → ∀ t : Policy n, ∃ k ≤ n,
    adaptive P t ≤ B * fixed n P k

def Witness (n : ℕ) (b : ℝ) : Prop :=
  ∃ (P : Pair n) (t : Policy n), eligible n P ∧
    ∀ k ≤ n, b * fixed n P k ≤ adaptive P t

theorem consistent (P : Pair D) (n : ℕ) : Coherent n (diff P) := by
  have all (w : Grid D) (a b c d : ℕ) :
      law P.x w a b c d = law P.x w (a+1) b c d + law P.x w a (b+1) c d ∧
      law P.x w a b c d = law P.x w a b (c+1) d + law P.x w a b c (d+1) := by
    constructor <;> simp only [law, ← sum_add_distrib] <;> apply sum_congr rfl <;>
      intro i _ <;> apply sum_congr rfl <;> intro j _ <;> unfold word <;>
      simp only [pow_succ] <;> ring
  constructor <;> intro a b c d _ _ <;> unfold diff
  · linarith [(all P.μ a b c d).1, (all P.ν a b c d).1]
  · linarith [(all P.μ a b c d).2, (all P.ν a b c d).2]

theorem vanishes (P : Pair D) (a : ℕ) :
    diff P a 0 0 0 = 0 ∧ diff P 0 0 a 0 = 0 := by
  constructor
  · simp only [diff, law, word, pow_zero, mul_one, ← sum_mul, P.rows, sub_self]
  · unfold diff law
    rw [sum_comm, sum_comm (f := fun i j => P.ν i j * _ * _)]
    simp only [word, pow_zero, mul_one, ← sum_mul, P.cols, sub_self]

theorem rowEq (f g : Line) (k a b : ℕ)
    (h : ∀ i j, i+j = a+b+k → f i j = g i j) :
    roll f k a b = roll g k a b :=
  le_antisymm (roll_le f g k a b (fun i j e => (h i j e).le))
    (roll_le g f k a b (fun i j e => (h i j e).ge))

theorem treeEq (f g : Table) (x : ℝ) (t : Policy n) (a b c d : ℕ)
    (h : ∀ i j s u, i+j+s+u = a+b+c+d+n → f i j s u = x*g i j s u) :
    leaves f t a b c d = x * leaves g t a b c d := by
  induction t generalizing a b c d with
  | leaf => exact h a b c d (by omega)
  | first t u ih it | second t u ih it =>
    simp only [leaves, mul_add]
    exact congrArg₂ (· + ·) (ih _ _ _ _ (fun i j s u e => h i j s u (by omega)))
      (it _ _ _ _ (fun i j s u e => h i j s u (by omega)))

/-- Exact simultaneous compression, including policies not known in advance. -/
theorem compress (P : Pair D) (n : ℕ) :
    ∃ (Q : Pair n) (r : ℝ), 0 < r ∧
      (∀ k ≤ n, fixed n Q k = r * fixed n P k) ∧
      (∀ t : Policy n, adaptive Q t = r * adaptive P t) := by
  obtain ⟨Q,s,hs,he⟩ := represent (diff P) (consistent P n)
    (fun a _ => (vanishes P a).1) (fun c _ => (vanishes P c).2)
  have h (a b c d : ℕ) (e : a+b+c+d = n) :
      |diff Q a b c d| = (2*s) * |diff P a b c d| := by
    change |law Q.x Q.μ a b c d - law Q.x Q.ν a b c d| = _
    rw [he a b c d (by omega) (by omega), abs_mul, abs_of_pos (by positivity : 0 < 2*s)]
  refine ⟨Q,2*s,by positivity,?_,?_⟩
  · intro k hk
    rw [fixed, fixed, ← mul_div_assoc]
    congr 1
    rw [cost, cost, ← roll_mul]
    apply rowEq
    intro i j hij
    rw [← roll_mul]
    apply rowEq
    intro c d hcd
    exact h i j c d (by omega)
  · intro t
    apply treeEq
    intro i j c d e
    rw [tv, tv, h i j c d (by omega), mul_div_assoc]

theorem gridSuffices (n : ℕ) (B : ℝ) : Upper n B ↔
    ∀ P : Pair n, eligible n P → ∀ t : Policy n, ∃ k ≤ n,
      adaptive P t ≤ B * fixed n P k := by
  constructor
  · exact fun h => h n
  · intro h d P hp t
    obtain ⟨Q,r,hr,hf,ha⟩ := compress P n
    obtain ⟨i,hi,hu⟩ := hp
    have hq : eligible n Q := ⟨i,hi,by rw [hf i hi]; exact mul_pos hr hu⟩
    obtain ⟨k,hk,he⟩ := h Q hq t
    refine ⟨k,hk,?_⟩
    rw [ha t, hf k hk] at he
    apply le_of_mul_le_mul_left _ hr
    linarith

/-- SharpLower input sizes N^6 and N^(-6), where N = n^(1/14).
    This step assumes the analytic estimates on the packet sum. -/
theorem packetBound (F : Table) (hf : Coherent n F) (t : Policy n)
    {a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (had : a*(n:ℝ)^(3/7:ℝ) ≤ leaves (useful F) t 0 0 0 0)
    (hfix : ∀ k ≤ n, cost F k (n-k) ≤ b / (n:ℝ)^(3/7:ℝ)) :
    Witness n (a / (4*b) * (n:ℝ)^(6/7:ℝ)) := by
  have hx : 0 < (n:ℝ)^(3/7:ℝ) := by positivity
  obtain ⟨P,hp,hk⟩ := transfer F hf t _ _ (by positivity) (by positivity) had hfix
  refine ⟨P,t,hp,?_⟩
  intro k h
  change a / (4*b) * (n:ℝ)^(6/7:ℝ) * fixedTV P k ≤ adaptiveTV P t
  rw [show (6/7:ℝ) = 3/7 + 3/7 by norm_num, Real.rpow_add (by positivity)]
  have hu := hk k h
  field_simp at hu ⊢
  linarith

/-- Explicit analytic obligations from SharpUpper. The noncritical terms
    including the omitted splits are covered by E. The critical terms are
    indexed by dyadic split range i and M = 4^a. -/
def ChartEstimates (n : ℕ) (C E : ℝ) : Prop :=
  ∀ P : Pair n, eligible n P → ∀ t : Policy n,
    ∃ (k J : ℕ) (N : ℕ → ℕ) (m : ℕ → ℝ) (F : ℕ → ℕ → ℝ),
      k ≤ n ∧
      (∀ i, 0 < m i) ∧ (∀ i, m i ≤ (n:ℝ) / 2^i) ∧
      (∀ i a, 0 ≤ F i a) ∧
      (∀ i a, F i a ≤ C*m i / 2^a) ∧
      (∀ i a, F i a ≤ (C*n/m i) * (2^a)^6) ∧
      adaptive P t ≤ (E*(n:ℝ)^(6/7:ℝ) +
        ∑ i ∈ range J, ∑ a ∈ range (N i), F i a) * fixed n P k

theorem chartBound {C E : ℝ} (hn : 0 < n) (hc : 0 < C)
    (h : ChartEstimates n C E) : Upper n ((E + 16*C)*(n:ℝ)^(6/7:ℝ)) := by
  apply (gridSuffices n _).mpr
  intro P hp t
  obtain ⟨k,J,N,m,F,hk,hm,hmi,hf,hl,hg,had⟩ := h P hp t
  have ht := Dyadic.critical F m hc (by exact_mod_cast hn : 0 < (n:ℝ))
    hm hmi hf hl hg N J
  have fpos : 0 ≤ fixed n P k :=
    div_nonneg (roll_nn _ (fun _ _ => roll_nn _ (fun _ _ => abs_nonneg _) _ _ _) _ _ _)
      (by norm_num)
  refine ⟨k,hk,had.trans (mul_le_mul_of_nonneg_right ?_ fpos)⟩
  linarith

/-- Both implications are conditional on the indicated analytic inputs. -/
theorem sharpFromEstimates {C E a b : ℝ} (hn : 0 < n)
    (hc : 0 < C) (ha : 0 < a) (hb : 0 < b) (h : ChartEstimates n C E)
    (lo : ∃ (F : Table) (t : Policy n), Coherent n F ∧
      a*(n:ℝ)^(3/7:ℝ) ≤ leaves (useful F) t 0 0 0 0 ∧
      ∀ k ≤ n, cost F k (n-k) ≤ b / (n:ℝ)^(3/7:ℝ)) :
    Witness n (a / (4*b) * (n:ℝ)^(6/7:ℝ)) ∧
    Upper n ((E + 16*C)*(n:ℝ)^(6/7:ℝ)) := by
  obtain ⟨F,t,hf,had,hfix⟩ := lo
  exact ⟨packetBound F hf t hn ha hb had hfix, chartBound hn hc h⟩

end Comparison
