import SectorComplete

/-! Summing the reconstruction loss over all selected cubes at one
split scale. The boxes are disjoint, so counting cells suffices once.
The moment order remains a variable throughout the power estimates. -/
noncomputable section
namespace ErrorSum
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Oscillatory Finset SplitScale Realize Comparison
open Canonical (selected)
open SectorComplete (err inputMass)
open SectorBridge (scale)

variable {N n i D : ℕ} {P : Pair D}

theorem weight_nonneg (N i : ℕ) (q : Point) (tree : Tape.Tree) :
    0 ≤ SectorComplete.weight N i q tree :=
  sum_nonneg (fun _ _ => fractionNonneg _ _ _)

theorem weight_sum (N i : ℕ) (tree : Tape.Tree) :
    ∑ q ∈ selected N i, SectorComplete.weight N i q tree ≤ ((N:ℝ)+1)^3 := by
  let E := (selected N i).biUnion (WindowCost.box N i)
  have hs : E ⊆ cells N := by
    intro u hu
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hu
    exact (mem_cellsAt (mem_filter.mp hq).1).1
  have hc : E.card ≤ (N+1)^3 := by
    have he := card_le_card (hs.trans (filter_subset _ _))
    simp only [card_product,card_range] at he
    exact he.trans_eq (by ring)
  have he : ∑ q ∈ selected N i, SectorComplete.weight N i q tree = ∑ u ∈ E, fraction tree N u := by
    unfold SectorComplete.weight
    exact (sum_biUnion (fun _ _ _ _ h =>
      WindowCost.boxes (N:=N) (i:=i) (Set.mem_univ _) (Set.mem_univ _) h)).symm
  rw [he]
  apply (sum_le_sum (s:=E) (fun u _ => fractionLeOne tree N u)).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

omit side in
theorem rate (hn : 5 ≤ n) (hi : i < (large N n).card) (J : ℕ → ℕ) :
    100000 * scale N J i / m N i ≤ 400000 / (2:ℝ)^(J i) := by
  have hw := (valid hn hi).1
  have hm : 0 < (m N i:ℝ) := by exact_mod_cast hw.width.m0
  rw [scale,← mul_div_assoc,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hm).mpr (by linarith only [hw.lo])) (by positivity)

def C (n : ℕ) : ℝ :=
  2 * ((400000:ℝ)^n * (constant n (AlignedCube.L n) (2^n) * (2*(n:ℝ)+1)^3)) + 1

omit side in
theorem C_pos (n : ℕ) : 0 < C n := by
  have hl : 0 ≤ AlignedCube.L n := by unfold AlignedCube.L; positivity
  have hc := constant_nn n hl (by positivity : (0:ℝ) ≤ 2^n)
  unfold C
  positivity

omit side in
private theorem one_bound {z A B D r X R : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 < D) (hr : 0 ≤ r) (hr' : r ≤ A/D) (hx : z ≤ X)
    (hc : 2*(A^n*B) ≤ R) :
    2 * (r^n * (B * z)) ≤ R*X / D^n := by
  have hx' := hz.trans hx
  calc
    _ ≤ 2 * ((A/D)^n * (B * X)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (pow_le_pow_left₀ hr hr' n) (mul_le_mul_of_nonneg_left hx hb)
        (mul_nonneg hb hz) (by positivity)
    _ = 2*(A^n*B)*X/D^n := by rw [div_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx') (by positivity)

theorem one (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N P)
    (J : ℕ → ℕ) (q : Point) :
    err N n i q P J ≤ C n * ((N:ℝ)+1) / ((2:ℝ)^(J i))^n := by
  have hz : 0 ≤ inputMass N n i q P := sum_nonneg fun _ _ => abs_nonneg _
  have hc := constant_nn n (valid hn hi).1.width.L0 (by positivity : (0:ℝ) ≤ 2^n)
  have hS := SectorComplete.scale_pos hn hi J
  exact one_bound (n:=n) hz (by norm_num : (0:ℝ) ≤ 400000)
    (mul_nonneg hc (by positivity : (0:ℝ) ≤ (2*(n:ℝ)+1)^3))
    (by positivity) (by positivity) (rate hn hi J) (global_mass hp _)
    (le_add_of_nonneg_right zero_le_one)

theorem bound (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N P)
    (J : ℕ → ℕ) (tree : Tape.Tree) :
    (∑ q ∈ selected N i, SectorComplete.weight N i q tree * err N n i q P J) ≤
      C n * ((N:ℝ)+1)^4 / ((2:ℝ)^(J i))^n := by
  have h := C_pos n
  apply (sum_le_sum (s:=selected N i) (fun q _ =>
    mul_le_mul_of_nonneg_left (one hn hi hp J q) (weight_nonneg N i q tree))).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (weight_sum N i tree) (by positivity)).trans_eq
  ring

theorem main (n : ℕ) (hn : 5 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N D i : ℕ} {P : Pair D}, i < (large N n).card → eligible N P →
      ∀ (J : ℕ → ℕ) (tree : Tape.Tree),
      (∑ q ∈ selected N i, SectorComplete.weight N i q tree * err N n i q P J) ≤
        K * ((N:ℝ)+1)^4 / ((2:ℝ)^(J i))^n :=
  ⟨C n,C_pos n,fun hi hp => bound hn hi hp⟩

end ErrorSum
