import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace PacketSigns
open Finset

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι]

def flip (i : ι) (s : ι → Bool) (j : ι) := if j = i then !(s j) else s j

omit [Fintype ι] in
theorem flip_twice (i : ι) : Function.Involutive (flip i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [flip, h]

def combine (f : ι → ℝ) (s : ι → Bool) := ∑ j, if s j then f j else - f j

theorem pair (f : ι → ℝ) (s : ι → Bool) (i : ι) :
    2 * |f i| ≤ |combine f s| + |combine f (flip i s)| := by
  have hd : combine f s - combine f (flip i s) =
      2 * (if s i then f i else - f i) := by
    unfold combine
    rw [← sum_sub_distrib, sum_eq_single i]
    · cases h : s i <;> simp [flip, h] <;> ring
    · intro j _ h
      simp [flip, h]
    · simp
  have hp := abs_sub (combine f s) (combine f (flip i s))
  rw [hd, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hp
  cases h : s i <;> simpa [h] using hp

theorem total (f : ι → ℝ) (i : ι) :
    ∑ _s : ι → Bool, |f i| ≤ ∑ s : ι → Bool, |combine f s| := by
  have h := sum_le_sum (s := (univ : Finset (ι → Bool))) (fun s _ => pair f s i)
  rw [sum_add_distrib, ← mul_sum] at h
  have he : (∑ s : ι → Bool, |combine f s|) = ∑ s : ι → Bool, |combine f (flip i s)| :=
    Fintype.sum_equiv (flip_twice i).toPerm _ _ (fun s => by
      change _ = |combine f (flip i (flip i s))|
      rw [flip_twice i s])
  linarith

theorem select (good : Finset Ω) (f : Ω → ι → ℝ) (choice : Ω → ι) :
    ∃ s : ι → Bool, ∑ w ∈ good, |f w (choice w)| ≤ ∑ w ∈ good, |combine (f w) s| := by
  have h := sum_le_sum (s := good) (fun w _ => total (f w) (choice w))
  rw [sum_comm, sum_comm (s := good)] at h
  obtain ⟨s, _, hs⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨s, hs⟩

theorem feedback {c d h : ℝ} (hc : 0 ≤ c) (hh : h = 0 ∨ h = 1)
    (hd : -1 ≤ d ∧ d ≤ 1 + c) :
    (let newValue := if d < 0 then d + c + h else d - h;
     -1 ≤ newValue ∧ newValue ≤ 1 + c) := by
  dsimp
  split <;> rcases hh with h0 | h0 <;> constructor <;> linarith

theorem phase_identity (k n t i j a c : ℝ) :
    (c+2*a)*(k-t) + (i-j-a*(2*k-n)) = c*(k-t)+i-j-a*(2*t-n) := by
  ring

theorem interval_by_endpoints (c : ℝ) (hc : 0 ≤ c)
    (steps : ℕ) (x y : ℕ → ℝ) (d : ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (hleft : d + ∑ i ∈ range steps, (c + x i) > 0)
    (hright : d - ∑ i ∈ range steps, y i < 0)
    (z : ℕ → ℝ) (hz : z 0 = d)
    (hs : ∀ i < steps, z (i+1) =
      if z i < 0 then z i + c + x i else z i - y i) :
    -1 ≤ z steps ∧ z steps ≤ 1 + c := by
  have inv : ∀ i ≤ steps, (-1 ≤ z i ∧ z i ≤ 1+c) ∨
      (z i < -1 ∧ z i = d + ∑ j ∈ range i, (c + x j)) ∨
      (1+c < z i ∧ z i = d - ∑ j ∈ range i, y j) := by
    intro i hi
    induction i with
    | zero =>
      rw [hz]
      simp only [range_zero, sum_empty, add_zero, sub_zero, and_true]
      grind
    | succ i ih =>
      rw [hs i hi, sum_range_succ, sum_range_succ]
      rcases ih (Nat.le_of_succ_le hi) with h | ⟨h, he⟩ | ⟨h, he⟩
      · left
        split
        · rcases hx i with ht | ht <;> constructor <;> linarith
        · rcases hy i with ht | ht <;> constructor <;> linarith
      · rw [ite_eq_left (by linarith)]
        rcases hx i with ht | ht <;> grind
      · rw [ite_eq_right (by linarith)]
        rcases hy i with ht | ht <;> grind
  rcases inv steps le_rfl with h | ⟨h, he⟩ | ⟨h, he⟩
  · exact h
  · linarith
  · linarith

end PacketSigns
