import Mixture

/-! Embedding the finite lower-bound witnesses into Borel measures,
including actual equalities of pushforward measures. -/
noncomputable section
namespace Mixture
open MeasureTheory Realize Finset

variable {D : ℕ}

def bias (P : Pair D) (i : Idx D) : Bias :=
  ⟨P.x i,by linarith [(P.bounds i).1],by linarith [(P.bounds i).2]⟩

def embed (P : Pair D) (w : Grid D) : Measure Square :=
  ∑ i, ∑ j, ENNReal.ofReal (w i j) • Measure.dirac (bias P i,bias P j)

theorem prob (P : Pair D) (w : Grid D) (hp : ∀ i j, 0 ≤ w i j) (hs : ∑ i, ∑ j, w i j = 1) :
    IsProbabilityMeasure (embed P w) := by
  constructor
  simp only [embed,sum_apply,smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp _ i)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ => hp i j),hs,
    ENNReal.ofReal_one]

theorem embed_eq (P : Pair D) (w : Grid D) (hp : ∀ i j, 0 ≤ w i j) :
    model (embed P w) = law P.x w := by
  funext a b c d
  have hi (i j : Idx D) : Integrable (like a b c d)
      (ENNReal.ofReal (w i j) • Measure.dirac (bias P i,bias P j)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold embed model law
  rw [integral_finsetSum_measure (fun i _ => integrable_finsetSum_measure.mpr
    (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum_measure (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp i j),smul_eq_mul,mul_assoc]
  rfl

theorem marginal₁ (P : Pair D) :
    (embed P P.μ).map Prod.fst = (embed P P.ν).map Prod.fst := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs]
  simp only [embed,sum_apply,smul_apply,Measure.dirac_apply,Set.indicator,
    Set.mem_preimage,Pi.one_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [←sum_mul,←sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _ => P.posμ i j),
    ←ENNReal.ofReal_sum_of_nonneg (fun j _ => P.posν i j),P.rows]

theorem marginal₂ (P : Pair D) :
    (embed P P.μ).map Prod.snd = (embed P P.ν).map Prod.snd := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs]
  simp only [embed,sum_apply,smul_apply,Measure.dirac_apply,Set.indicator,
    Set.mem_preimage,Pi.one_apply,smul_eq_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_mul,←sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun i _ => P.posμ i j),
    ←ENNReal.ofReal_sum_of_nonneg (fun i _ => P.posν i j),P.cols]

theorem signed_embed (P : Pair D) :
    signed (embed P P.μ) (embed P P.ν) = Score.diff P := by
  unfold signed
  rw [embed_eq P _ P.posμ,embed_eq P _ P.posν]
  rfl

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ (μ ν : Measure Square) (t : Score.Policy n),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.map Prod.fst = ν.map Prod.fst ∧ μ.map Prod.snd = ν.map Prod.snd ∧
      (∃ k ≤ n, 0 < fixed μ ν n k) ∧
      ∀ k ≤ n, c*(n:ℝ)^((6:ℝ)/7)*fixed μ ν n k ≤ adaptive μ ν t := by
  refine ⟨Gap.c,Gap.c_pos,?_⟩
  intro n hn
  obtain ⟨P,t,hp,ht⟩ := Gap.allBudgets hn
  refine ⟨embed P P.μ,embed P P.ν,t,prob P _ P.posμ P.sumμ,prob P _ P.posν P.sumν,
    marginal₁ P,marginal₂ P,?_,?_⟩
  · simp only [fixed,signed_embed]
    exact hp
  · simp only [fixed,adaptive,signed_embed]
    exact ht

end Mixture
