import BorelWitness

/-! Equality of the sets of attainable optimal ratios at each fixed budget. -/
noncomputable section
namespace Mixture
open MeasureTheory Realize Score Finset Steering
variable {n : ℕ}

def Matched (μ ν : Measure Square) :=
  μ.map Prod.fst = ν.map Prod.fst ∧ μ.map Prod.snd = ν.map Prod.snd

theorem cancel {μ ν : Measure Square} (h : Matched μ ν) (k : ℕ) :
    signed μ ν k 0 0 0 = 0 ∧ signed μ ν 0 0 k 0 = 0 := by
  let f := fun z : Bias => z.val ^ k
  have hf : Continuous f := by unfold f; fun_prop
  have aux (ρ : Measure Square) (φ : Square → Bias) (hp : Measurable φ) :=
    integral_map (μ:=ρ) (f:=f) hp.aemeasurable hf.aestronglyMeasurable
  simp only [signed,model,like,word,pow_zero,mul_one,one_mul,sub_eq_zero]
  constructor
  · change (∫ z, f (Prod.fst z) ∂μ) = ∫ z, f (Prod.fst z) ∂ν
    rw [←aux μ _ measurable_fst,←aux ν _ measurable_fst,h.1]
  · change (∫ z, f (Prod.snd z) ∂μ) = ∫ z, f (Prod.snd z) ∂ν
    rw [←aux μ _ measurable_snd,←aux ν _ measurable_snd,h.2]

theorem compression {μ ν : Measure Square} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Matched μ ν) (n : ℕ) :
    ∃ (Q : Pair n) (r : ℝ), 0 < r ∧
      (∀ k ≤ n, Comparison.fixed n Q k = r * fixed μ ν n k) ∧
      (∀ t : Policy n, Comparison.adaptive Q t = r * adaptive μ ν t) := by
  obtain ⟨Q,s,hs,he⟩ := represent (signed μ ν) (coherent_signed μ ν n)
    (fun a _ => (cancel h a).1) (fun c _ => (cancel h c).2)
  have h₀ (a b c d : ℕ) (e : a+b+c+d = n) :
      |diff Q a b c d| = (2*s) * |signed μ ν a b c d| := by
    unfold diff
    rw [he a b c d (by omega) (by omega),abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
  refine ⟨Q,2*s,by positivity,?_,?_⟩
  · intro k hk
    rw [Comparison.fixed,fixed,←mul_div_assoc]
    congr 1
    rw [cost,cost,←roll_mul]
    apply Comparison.rowEq
    intro i j hij
    rw [←roll_mul]
    apply Comparison.rowEq
    intro c d hcd
    exact h₀ i j c d (by omega)
  · intro t
    apply Comparison.treeEq
    intro i j c d e
    rw [tv,h₀ i j c d (by omega),mul_div_assoc]

def ratios (n : ℕ) : Set ℝ :=
  {r | ∃ (μ ν : Measure Square), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Matched μ ν ∧ ∃ k ≤ n, 0 < fixed μ ν n k ∧
    (∀ k' ≤ n, fixed μ ν n k' ≤ fixed μ ν n k) ∧
    ∃ t : Policy n, (∀ u : Policy n, adaptive μ ν u ≤ adaptive μ ν t) ∧
      r = adaptive μ ν t / fixed μ ν n k}

theorem ratios_eq (n : ℕ) : ratios n = Gap.ratios n := by
  ext r
  constructor
  · rintro ⟨μ,ν,hμ,hν,hm,k,hk,hp,hf,t,ht,rfl⟩
    obtain ⟨P,s,hs,he,ha⟩ := compression hm n
    have hq : Comparison.eligible n P :=
      ⟨k,hk,by rw [he k hk]; exact mul_pos hs hp⟩
    refine ⟨n,P,hq,?_⟩
    have h₁ : Gap.best n P = s * fixed μ ν n k := by
      obtain ⟨j,hj,e⟩ := Gap.winner n P
      apply le_antisymm
      · rw [e,he j hj]
        exact mul_le_mul_of_nonneg_left (hf j hj) hs.le
      · rw [←he k hk]
        exact Gap.bound _ hk
    have h₂ : opt (tv P) n start = s * adaptive μ ν t := by
      obtain ⟨u,e⟩ := achieve (tv P) n start ⟨le_rfl,le_rfl⟩
      change _ = Comparison.adaptive P u at e
      apply le_antisymm
      · rw [e,ha u]
        exact mul_le_mul_of_nonneg_left (ht u) hs.le
      · rw [←ha t]
        exact Gap.leOpt _ t start ⟨le_rfl,le_rfl⟩
    rw [h₁,h₂,mul_div_mul_left _ _ hs.ne']
  · rintro ⟨D,P,hp,rfl⟩
    obtain ⟨k,hk,hf⟩ := Gap.winner n P
    obtain ⟨t,ht⟩ := achieve (tv P) n start ⟨le_rfl,le_rfl⟩
    have h₁ (j : ℕ) : fixed (embed P P.μ) (embed P P.ν) n j = Comparison.fixed n P j := by
      rw [fixed,signed_embed]; rfl
    have h₂ (u : Policy n) : adaptive (embed P P.μ) (embed P P.ν) u = Comparison.adaptive P u := by
      rw [adaptive,signed_embed]; rfl
    refine ⟨embed P P.μ,embed P P.ν,prob P _ P.posμ P.sumμ,prob P _ P.posν P.sumν,
      ⟨marginal₁ P,marginal₂ P⟩,k,hk,?_,?_,t,?_,?_⟩
    · rw [h₁,←hf]
      exact Gap.pos hp
    · intro j hj
      rw [h₁,h₁,←hf]
      exact Gap.bound _ hj
    · intro u
      rw [h₂,h₂]
      exact (Gap.leOpt _ u start ⟨le_rfl,le_rfl⟩).trans ht.le
    · rw [h₁,h₂,hf,ht]
      rfl

theorem sharp : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    b * (n:ℝ)^((6:ℝ)/7) ≤ sSup (ratios n) ∧ sSup (ratios n) ≤ B * (n:ℝ)^((6:ℝ)/7) := by
  simp_rw [ratios_eq]
  exact Gap.sharp

end Mixture
