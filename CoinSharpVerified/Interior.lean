import Cutoffs
import ErrorSum

/-! Summation on large split bands for interior empirical rates. -/
noncomputable section
namespace Interior
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction
open SplitScale Canonical Realize Comparison Cutoffs
open WindowCost (box mass budget)

def order : ℕ := 10000

def rowPay (N i : ℕ) (R : Pair D) (tree : Tape.Tree) :=
  ∑ q ∈ selected N i, ∑ u ∈ box N i q, fraction tree N u * |U N R (embed u)|

def pay (N r : ℕ) (R : Pair D) (tree : Tape.Tree) :=
  ∑ i ∈ rows N r, rowPay N i R tree

def rowTerm (N i : ℕ) (R : Pair D) (tree : Tape.Tree) (F : ℕ → Point → Torus → ℂ) :=
  ∑ q ∈ selected N i, WindowCost.mass N order i q R tree (F i q)

def term (N r : ℕ) (R : Pair D) (tree : Tape.Tree) (F : ℕ → Point → Torus → ℂ) :=
  ∑ i ∈ rows N r, rowTerm N i R tree F

def J (r : ℕ) (_ : ℕ) := r

def err (N r i : ℕ) (R : Pair D) (tree : Tape.Tree) :=
  ∑ q ∈ selected N i, SectorComplete.weight N i q tree * SectorComplete.err N order i q R (J r)

variable {N D r i : ℕ} {R : Pair D} {A : ℕ → ℕ}

def Good (N r : ℕ) (A : ℕ → ℕ) := ∀ i ∈ rows N r, Settings N r i (A i)

omit side in
theorem valid_order : 5 ≤ order := by decide

theorem decomposition (h : Chosen N r) (ha : Good N r A) (R : Pair D) (tree : Tape.Tree) :
    pay N r R tree ≤
      term N r R tree (SectorCost.criticalPart N (J r) A) +
      term N r R tree (SectorBridge.omitted N (J r) A) +
      term N r R tree (SectorComplete.endPart N A) +
      ∑ i ∈ rows N r, err N r i R tree := by
  unfold term pay
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  unfold rowTerm rowPay err
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  exact SectorComplete.cost (J:=J r) (A:=A) valid_order (h.membership hi).1 hq
    (ha i hi).lo (ha i hi).small

theorem all_critical :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D r : ℕ} {R : Pair D}, 0 < N → eligible N R → Chosen N r →
      ∀ tree A, term N r R tree (SectorCost.criticalPart N (J r) A) ≤
        C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,h⟩ := SectorCost.combined valid_order
  refine ⟨C,hC,?_⟩
  intro N D r R hN hp hc tree A
  apply le_trans _ (h hN hp tree (J r) A)
  apply sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (hc.membership hi).1)
  exact fun i _ _ => sum_nonneg fun q _ => sum_nonneg fun u _ =>
    mul_nonneg (fractionNonneg _ _ _) (norm_nonneg _)

omit side in
theorem rows_bound (h : Chosen N r) (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ rows N r, f i ≤ C*P r ^ 855) :
    ∑ i ∈ rows N r, f i ≤ (1000*C*2^856) * (N:ℝ)^((6:ℝ)/7) := by
  have hp := zero_lt_one.trans_le h.one
  apply (sum_le_sum hf).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h.count (by positivity : 0 ≤ C * P r ^ 855)).trans
  rw [show (1000*P r)*(C*P r^855) = (1000*C)*P r ^ 856 by rw [pow_succ _ 855]; ring,
    mul_assoc (1000*C)]
  exact mul_le_mul_of_nonneg_left h.size (by positivity)

theorem all_regular :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D r : ℕ} {R : Pair D} {A : ℕ → ℕ}, eligible N R →
      Chosen N r → Good N r A → ∀ tree,
        term N r R tree (SectorBridge.omitted N (J r) A) ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,h⟩ := RegularCost.rowSum order valid_order
  refine ⟨1000*(500*C)*2^856,by positivity,?_⟩
  intro N D r R A hp hc ha tree
  apply rows_bound hc _ (by positivity : 0 ≤ 500*C)
  intro i hi
  have hw := hc.regular hi (ha i hi)
  have hr := h (J:=J r) (A:=A) hp (hc.membership hi).1 (ha i hi).pos (ha i hi).lo tree
  apply hr.trans
  apply (mul_le_mul_of_nonneg_left hw hC.le).trans
  rw [←mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.one (by decide)) (by positivity)

private theorem all_errors_aux {n : ℕ} (hn : 5 ≤ n) (hp : eligible N R) (hc : Chosen N r) (tree : Tape.Tree)
    (hb : ((N:ℝ)+1)^4 / P r ^ n ≤ 16) (hi' : ∀ i ∈ rows N r, i < (large N n).card) :
    ∑ i ∈ rows N r, ∑ q ∈ selected N i, SectorComplete.weight N i q tree * SectorComplete.err N n i q R (J r) ≤
      (1000*(ErrorSum.C n * 16)*2^856) * (N:ℝ)^((6:ℝ)/7) := by
  have hh := ErrorSum.C_pos n
  apply rows_bound hc _ (by positivity : 0 ≤ ErrorSum.C n * 16)
  intro i hi
  apply (ErrorSum.bound hn (hi' i hi) hp (J r) tree).trans
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left hb hh.le).trans
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc.one)

theorem all_errors (hp : eligible N R) (hc : Chosen N r) (tree : Tape.Tree) :
    ∑ i ∈ rows N r, err N r i R tree ≤
      (1000*(ErrorSum.C order * 16)*2^856) * (N:ℝ)^((6:ℝ)/7) :=
  all_errors_aux valid_order hp hc tree hc.smallError fun _ hi => (hc.membership hi).1

end Interior
