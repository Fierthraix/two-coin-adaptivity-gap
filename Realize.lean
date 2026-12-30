import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Representation by finite laws, for arbitrary coherent word tables.
    a,b,c,d count heads and tails on the first and second tape respectively.
    This theorem does not use independence of the two mixing coordinates. -/
noncomputable section
namespace Realize
open Finset

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℝ
abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Row (n : ℕ) := Idx n → ℝ
abbrev Grid (n : ℕ) := Idx n → Row n

structure Coherent (n : ℕ) (F : Table) : Prop where
  first : ∀ a b c d, a+b < n → c+d ≤ n →
    F a b c d = F (a+1) b c d + F a (b+1) c d
  second : ∀ a b c d, a+b ≤ n → c+d < n →
    F a b c d = F a b (c+1) d + F a b c (d+1)

structure Pair (n : ℕ) where
  x : Row n
  bounds : ∀ i, 1/4 ≤ x i ∧ x i ≤ 3/4
  μ : Grid n
  ν : Grid n
  posμ : ∀ i j, 0 ≤ μ i j
  posν : ∀ i j, 0 ≤ ν i j
  sumμ : ∑ i, ∑ j, μ i j = 1
  sumν : ∑ i, ∑ j, ν i j = 1
  rows : ∀ i, ∑ j, μ i j = ∑ j, ν i j
  cols : ∀ j, ∑ i, μ i j = ∑ i, ν i j

variable {n : ℕ}

def word (p : ℝ) (a b : ℕ) := p^a * (1-p)^b

def law (x : Row n) (w : Grid n) : Table := fun a b c d =>
  ∑ i, ∑ j, w i j * word (x i) a b * word (x j) c d

theorem coherentLaw (x : Row n) (w : Grid n) : Coherent n (law x w) := by
  constructor <;> intro a b c d _ _ <;>
    simp only [law, ← sum_add_distrib] <;> apply sum_congr rfl <;> intro i _ <;>
    apply sum_congr rfl <;> intro j _ <;> unfold word <;>
    simp only [pow_succ] <;> ring

theorem extend {F G : Table} (hf : Coherent n F) (hg : Coherent n G)
    (he : ∀ a c, a ≤ n → c ≤ n → F a 0 c 0 = G a 0 c 0) :
    ∀ a b c d, a+b ≤ n → c+d ≤ n → F a b c d = G a b c d := by
  intro a b
  induction b generalizing a with
  | zero =>
    intro c d ha
    induction d generalizing c with
    | zero => exact he a c ha
    | succ d ih =>
      intro hc
      linarith [hf.second a 0 c d ha (by omega), hg.second a 0 c d ha (by omega),
        ih c (by omega), ih (c+1) (by omega)]
  | succ b ih =>
    intro c d ha hc
    linarith [hf.first a b c d (by omega) hc, hg.first a b c d (by omega) hc,
      ih a c d (by omega) hc, ih (a+1) c d (by omega) hc]

theorem grid (n : ℕ) :
    ∃ x : Row n, (∀ i, 1/4 ≤ x i ∧ x i ≤ 3/4) ∧ Function.Injective x := by
  let x : Row n := fun i => (i.val : ℝ) / (2 * (n + 1 : ℝ)) + 1/4
  have hd : 0 < 2 * ((n : ℝ) + 1) := by positivity
  refine ⟨x, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hl : 0 ≤ (i.val : ℝ) / (2 * (n + 1 : ℝ)) := by positivity
    have hh : (i.val : ℝ) / (2 * (n + 1 : ℝ)) ≤ 1/2 :=
      (div_le_iff₀ hd).mpr (by linarith)
    dsimp [x]
    constructor <;> linarith
  · intro i j h
    dsimp [x] at h
    have ht := (div_left_inj₀ hd.ne').mp (add_right_cancel h)
    exact Fin.ext (by exact_mod_cast ht)

def moments (x w : Row n) : Row n := fun i => ∑ j, w j * x j ^ i.val

theorem momentBij {x : Row n} (hx : Function.Injective x) :
    Function.Bijective (moments x) := by
  have hu : IsUnit (Matrix.vandermonde x).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have he : moments x = (Matrix.vandermonde x).transpose.mulVec := by
    funext w i
    simp [moments, Matrix.mulVec, dotProduct, mul_comm]
  rw [he]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,
    Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

theorem interpolate (F : Table) (hf : Coherent n F) {x : Row n}
    (hx : Function.Injective x) : ∃ w : Grid n,
    ∀ a b c d, a+b ≤ n → c+d ≤ n → law x w a b c d = F a b c d := by
  have h := (momentBij hx).2
  choose U hu using fun a : Idx n => h (fun c => F a.val 0 c.val 0)
  choose V hv using fun j : Idx n => h (fun a => U a j)
  let w : Grid n := fun i j => V j i
  refine ⟨w, extend (coherentLaw x w) hf ?_⟩
  intro a c ha hc
  let A : Idx n := ⟨a, by omega⟩
  let C : Idx n := ⟨c, by omega⟩
  have e (j : Idx n) : (∑ i, w i j * x i ^ a) = U A j := congrFun (hv j) A
  simp only [law, word, pow_zero, mul_one]
  rw [sum_comm]
  simp_rw [← sum_mul, e]
  exact congrFun (hu A) C

theorem zeroSums {x : Row n} (hx : Function.Injective x) (w : Grid n)
    (h₁ : ∀ a ≤ n, law x w a 0 0 0 = 0) (h₂ : ∀ c ≤ n, law x w 0 0 c 0 = 0) :
    (∀ i, ∑ j, w i j = 0) ∧ (∀ j, ∑ i, w i j = 0) := by
  have hz (u : Row n) (h : ∀ i, moments x u i = 0) : ∀ i, u i = 0 := by
    have e : u = (fun _ => 0) := (momentBij hx).1 (by
      funext i; rw [h]; simp [moments])
    intro i
    rw [e]
  constructor
  · apply hz (fun i => ∑ j, w i j)
    intro a
    simpa only [moments, law, word, pow_zero, mul_one, one_mul, ← sum_mul] using
      h₁ a.val (by omega)
  · apply hz (fun j => ∑ i, w i j)
    intro c
    have h := h₂ c.val (by omega)
    rw [law, sum_comm] at h
    simpa only [moments, word, pow_zero, mul_one, one_mul, ← sum_mul] using h

theorem normalize (x : Row n) (w : Grid n)
    (hx : ∀ i, 1/4 ≤ x i ∧ x i ≤ 3/4)
    (hu : ∀ i, ∑ j, w i j = 0) (hv : ∀ j, ∑ i, w i j = 0) :
    ∃ (P : Pair n) (c : ℝ), 0 < c ∧ P.x = x ∧
      ∀ i j, P.μ i j - P.ν i j = 2 * c * w i j := by
  let b : Grid n := fun i j => 1 + |w i j|
  let z := ∑ i, ∑ j, b i j
  have hz : 0 < z := by
    apply sum_pos _ univ_nonempty
    intro i _
    apply sum_pos _ univ_nonempty
    intro j _
    dsimp [b]
    positivity
  let v (s : ℝ) : Grid n := fun i j => z⁻¹ * (b i j + s * w i j)
  have row (s : ℝ) (i : Idx n) : ∑ j, v s i j = z⁻¹ * ∑ j, b i j := by
    simp only [v, ← mul_sum, sum_add_distrib, hu, mul_zero, add_zero]
  have col (s : ℝ) (j : Idx n) : ∑ i, v s i j = z⁻¹ * ∑ i, b i j := by
    simp only [v, ← mul_sum, sum_add_distrib, hv, mul_zero, add_zero]
  have tot (s : ℝ) : ∑ i, ∑ j, v s i j = 1 := by
    simp_rw [row, ← mul_sum]
    exact inv_mul_cancel₀ hz.ne'
  have hp (i j : Idx n) : 0 ≤ v 1 i j := by
    apply mul_nonneg (inv_nonneg.mpr hz.le)
    dsimp [b]
    linarith [neg_le_abs (w i j)]
  have hm (i j : Idx n) : 0 ≤ v (-1) i j := by
    apply mul_nonneg (inv_nonneg.mpr hz.le)
    dsimp [b]
    linarith [le_abs_self (w i j)]
  refine ⟨⟨x,hx,v 1,v (-1),hp,hm,tot 1,tot (-1),fun i =>
    (row 1 i).trans (row (-1) i).symm,fun j =>
    (col 1 j).trans (col (-1) j).symm⟩,z⁻¹,inv_pos.mpr hz,rfl,?_⟩
  intro i j
  dsimp [v]
  ring

/-- Every such table is a positively scaled difference of two genuine
    finite laws on [1/4,3/4]², simultaneously for all ordered word pairs. -/
theorem represent (F : Table) (hf : Coherent n F)
    (h₁ : ∀ a ≤ n, F a 0 0 0 = 0) (h₂ : ∀ c ≤ n, F 0 0 c 0 = 0) :
    ∃ (P : Pair n) (s : ℝ), 0 < s ∧
      ∀ a b c d, a+b ≤ n → c+d ≤ n →
        law P.x P.μ a b c d - law P.x P.ν a b c d = 2*s * F a b c d := by
  obtain ⟨x,hx,hi⟩ := grid n
  obtain ⟨w,hw⟩ := interpolate F hf hi
  obtain ⟨hu,hv⟩ := zeroSums hi w
    (fun a ha => (hw a 0 0 0 ha (by omega)).trans (h₁ a ha))
    (fun c hc => (hw 0 0 c 0 (by omega) hc).trans (h₂ c hc))
  obtain ⟨P,s,hs,hp,hg⟩ := normalize x w hx hu hv
  refine ⟨P,s,hs,?_⟩
  intro a b c d ha hc
  rw [hp, ← hw a b c d ha hc]
  simp only [law, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← sub_mul, ← sub_mul, hg]
  ring

def correct (F : Table) : Table := fun a b c d =>
  F a b c d - (if c = 0 then F a b 0 0 else 0)
    - (if a = 0 then F 0 0 c d else 0)
    + (if a = 0 ∧ c = 0 then F 0 0 0 0 else 0)

theorem coherentCorrect (F : Table) (hf : Coherent n F) : Coherent n (correct F) := by
  constructor
  · intro a b c d ha hc
    have h₁ := hf.first a b c d ha hc
    have h₂ := hf.first a b 0 0 ha (by omega)
    by_cases u : a = 0 <;> by_cases v : c = 0 <;>
      simp [correct, u, v] <;> subst_vars <;> linarith
  · intro a b c d ha hc
    have h₁ := hf.second a b c d ha hc
    have h₂ := hf.second 0 0 c d (by omega) hc
    by_cases u : a = 0 <;> by_cases v : c = 0 <;>
      simp [correct, u, v] <;> subst_vars <;> linarith

/-- The marginal correction preserves every leaf with heads on both tapes. -/
theorem correctedPair (F : Table) (hf : Coherent n F) :
    ∃ (P : Pair n) (s : ℝ), 0 < s ∧
      ∀ a b c d, a+b ≤ n → c+d ≤ n →
        law P.x P.μ a b c d - law P.x P.ν a b c d = 2*s * correct F a b c d ∧
        (0 < a → 0 < c → |law P.x P.μ a b c d - law P.x P.ν a b c d| / 2 =
          s * |F a b c d|) := by
  obtain ⟨P,s,hs,h⟩ := represent (correct F) (coherentCorrect F hf)
    (by intro a _; simp [correct]) (by intro c _; simp [correct])
  refine ⟨P,s,hs,?_⟩
  intro a b c d ha hc
  refine ⟨h a b c d ha hc, ?_⟩
  intro u v
  rw [h a b c d ha hc]
  simp [correct, u.ne', v.ne', abs_mul, abs_of_pos hs]
  ring

end Realize
