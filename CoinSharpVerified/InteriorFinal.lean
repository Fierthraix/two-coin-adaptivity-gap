import Interior
import EndCost

noncomputable section
namespace Interior
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction
open SplitScale Canonical Realize Comparison Cutoffs

theorem all_ends :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D r : ℕ} {R : Pair D} {A : ℕ → ℕ}, eligible N R →
      Chosen N r → Good N r A → ∀ tree,
        term N r R tree (SectorComplete.endPart N A) ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,h⟩ := EndCost.rowSum order valid_order
  refine ⟨1000*(C*3400)*2^856,by positivity,?_⟩
  intro N D r R A hp hc ha tree
  apply rows_bound hc _ (by positivity : 0 ≤ C*3400)
  intro i hi
  have hu := ha i hi
  have hr := h (J:=J r) (A:=A) hp (hc.membership hi).1 hu.pos hu.lo hu.small tree
  apply hr.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply (mul_le_mul_of_nonneg_left hu.price (sq_nonneg _)).trans
  rw [←mul_div_assoc,mul_comm _ (3400:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((hc.gain hi).trans
    (pow_le_pow_right₀ hc.one (by decide))) (by positivity)

omit side in
private theorem combine {x f g h e a b c d t : ℝ}
    (hx : x ≤ f+g+h+e) (hf : f ≤ a*t) (hg : g ≤ b*t) (hh : h ≤ c*t) (he : e ≤ d*t) :
    x ≤ (a+b+c+d)*t := by
  simp only [add_mul]
  exact hx.trans (add_le_add (add_le_add (add_le_add hf hg) hh) he)

omit side in
private theorem pos (n : ℕ) : 0 < 1000*(ErrorSum.C n * 16)*2^856 := by
  have h := ErrorSum.C_pos n
  positivity

set_option maxRecDepth 20000 in
omit side in
private theorem bind {P : ℝ → Prop} (n : ℕ) (h : P (1000*(ErrorSum.C n * 16)*2^856)) :
    ∃ d, 0 < d ∧ P d := ⟨_,pos n,h⟩

set_option maxRecDepth 20000 in
theorem error_bound :
    ∃ d : ℝ, 0 < d ∧ ∀ {N D r : ℕ} {R : Pair D}, eligible N R → Chosen N r →
      ∀ tree, ∑ i ∈ rows N r, err N r i R tree ≤ d * (N:ℝ)^((6:ℝ)/7) :=
  by
    apply bind order
    intro N D r R hp hc t
    exact all_errors hp hc t

/-- The full policy mass on selected cubes in the large split bands,
with no hypotheses on localization, profiles, policy or remainder. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D r : ℕ} {R : Pair D}, 0 < N → eligible N R → Chosen N r →
      ∀ tree, pay N r R tree ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨a,ha,h₁⟩ := all_critical
  obtain ⟨b,hb,h₂⟩ := all_regular
  obtain ⟨c,hc,h₃⟩ := all_ends
  obtain ⟨d,hd,h₄⟩ := error_bound
  refine ⟨a+b+c+d,add_pos (add_pos (add_pos ha hb) hc) hd,?_⟩
  intro N D r R hN hp hr tree
  obtain ⟨A,hA⟩ := hr.angles
  exact combine (decomposition hr hA R tree) (h₁ hN hp hr tree A)
    (h₂ hp hr hA tree) (h₃ hp hr hA tree) (h₄ hp hr tree)

end Interior
