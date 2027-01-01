import Universal

/-! Uniform comparison for arbitrary Borel mixing laws on the full square.
There is no finite-support, interior-bias, marginal, or positive-TV hypothesis. -/
noncomputable section
namespace Mixture
open MeasureTheory Realize Score Finset

abbrev Bias := Set.Icc (0:ℝ) 1
abbrev Square := Bias × Bias

def like (a b c d : ℕ) (z : Square) : ℝ :=
  word z.1.val a b * word z.2.val c d

def model (μ : Measure Square) : Table :=
  fun a b c d => ∫ z, like a b c d z ∂μ

def signed (μ ν : Measure Square) : Table :=
  fun a b c d => model μ a b c d - model ν a b c d

variable (μ ν : Measure Square) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integrable (a b c d : ℕ) : Integrable (like a b c d) μ := by
  have hc : Continuous (like a b c d) := by unfold like word; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem coherent (n : ℕ) : Coherent n (model μ) := by
  constructor <;> intro a b c d _ _ <;> unfold model <;>
    rw [← integral_add (integrable μ _ _ _ _) (integrable μ _ _ _ _)] <;>
    apply integral_congr_ae <;> apply Filter.Eventually.of_forall <;> intro z <;>
    unfold like word <;> simp only [pow_succ] <;> ring

theorem coherent_signed (n : ℕ) : Coherent n (signed μ ν) := by
  constructor
  · intro a b c d h₁ h₂
    unfold signed
    rw [(coherent μ n).first a b c d h₁ h₂,(coherent ν n).first a b c d h₁ h₂]
    ring
  · intro a b c d h₁ h₂
    unfold signed
    rw [(coherent μ n).second a b c d h₁ h₂,(coherent ν n).second a b c d h₁ h₂]
    ring

def fixed (μ ν : Measure Square) (n k : ℕ) :=
  cost (signed μ ν) k (n-k)/2

def adaptive {n : ℕ} (μ ν : Measure Square) (t : Policy n) :=
  leaves (fun a b c d => |signed μ ν a b c d|/2) t 0 0 0 0

/-- A single split suffices for every deterministic adaptive policy.
The bound is valid also if all the fixed discrepancies vanish. -/
theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (μ ν : Measure Square),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∃ k ≤ n, ∀ t : Policy n, adaptive μ ν t ≤ C*(n:ℝ)^((6:ℝ)/7)*fixed μ ν n k := by
  obtain ⟨C,hC,h⟩ := Universal.coherentUpper
  refine ⟨C,hC,?_⟩
  intro n hn μ ν hμ hν
  let f := fun k => cost (signed μ ν) k (n-k)
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (n+1)) f (by simp)
  refine ⟨k,by simpa using hk,?_⟩
  intro t
  have hu := h hn (coherent_signed μ ν n) (f k)
    (fun i hi => hm i (mem_range.mpr (by omega))) t
  have he : adaptive μ ν t =
      1/2 * leaves (Universal.absolute (signed μ ν)) t 0 0 0 0 := by
    apply Comparison.treeEq
    intro a b c d _
    unfold Universal.absolute
    ring
  rw [he,fixed]
  change _ ≤ C*(n:ℝ)^((6:ℝ)/7)*(f k/2)
  linarith only [hu]

end Mixture
