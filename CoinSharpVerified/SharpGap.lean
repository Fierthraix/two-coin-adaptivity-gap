import RareCertificate

/-!
# Sharp order of the two-coin adaptivity gap

Shannon Morris, MathOverflow 515367. Here Gap.C is the literal supremum
of ratios over finite laws of arbitrary support size, on the interval
[1/4,3/4] in both coordinates and with equal corresponding marginals.
The law is sampled once. The decision tree is common to both hypotheses.
-/
noncomputable section
namespace Gap

/-- The upper bound on the original supremum, with no auxiliary estimates assumed. -/
theorem sharpUpper : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n → C n ≤ B * (n:ℝ)^((6:ℝ)/7) := by
  obtain ⟨B,hB,h⟩ := RareCertificate.upper
  exact ⟨B,hB,fun _ hn => h hn⟩

/-- The matching two-sided power law, for every integer budget from two onwards. -/
theorem sharp : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    b * (n:ℝ)^((6:ℝ)/7) ≤ C n ∧ C n ≤ B * (n:ℝ)^((6:ℝ)/7) := by
  obtain ⟨b,hb,hl⟩ := lower
  obtain ⟨B,hB,hu⟩ := sharpUpper
  exact ⟨b,B,hb,hB,fun n hn => ⟨hl n hn,hu n hn⟩⟩

/-- Witnesses and a direct uniform bound on all policies, without using
a supremum in the statement. -/
theorem sharpPolicies : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    Comparison.Witness n (b*(n:ℝ)^((6:ℝ)/7)) ∧
    Comparison.Upper n (B*(n:ℝ)^((6:ℝ)/7)) := by
  obtain ⟨B,hB,hu⟩ := sharpUpper
  exact ⟨c,B,c_pos,hB,fun n hn =>
    ⟨allBudgets hn,(upper_iff hn (by positivity)).mp (hu n hn)⟩⟩

/-- No positive linear lower bound can hold on an unbounded set of budgets. -/
theorem sublinear {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C n < ε * (n:ℝ) := by
  obtain ⟨B,hB,hu⟩ := sharpUpper
  obtain ⟨k,hk⟩ := exists_nat_gt ((B/ε)^7)
  refine ⟨max 2 k,?_⟩
  intro n hn
  obtain ⟨hn,hk'⟩ := max_le_iff.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : B/ε < (n:ℝ)^((1:ℝ)/7) := by
    apply lt_of_pow_lt_pow_left₀ 7 (by positivity)
    rw [← Real.rpow_mul_natCast hn'.le,show (1:ℝ)/7*(↑(7:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
    exact hk.trans_le (by exact_mod_cast hk')
  apply (hu n hn).trans_lt
  calc
    _ < ((n:ℝ)^((1:ℝ)/7)*ε)*(n:ℝ)^((6:ℝ)/7) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp h₁) (by positivity)
    _ = _ := by
      rw [mul_comm _ ε,mul_assoc,←Real.rpow_add hn',show (1:ℝ)/7+6/7=1 by norm_num,
        Real.rpow_one]

end Gap
