import RareCutoffs
import RareEndCost
import Interior

/-! Summing the three costs of the small-rate estimate. The input
certificate concerns one regular multiplier at a time. The angular end,
dyadic counts and reconstruction loss are discharged in this module. -/
noncomputable section
namespace RareAggregate
open Localization IntegerCounts Oscillatory Realize Comparison Reconstruction
open Finset MeasureTheory
open Cutoffs (Chosen rows P)
open SplitScale (H m large Side)
open RareGrid (a b x y cellsAt selected box mass evaluate patches)
open RareCutoffs (scale Settings)
open RareEndGeometry (ends)
open Interior (order valid_order)
open AngularCount (tau)
open scoped Real

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

structure Certified (C a b S H : ℝ) (j : ℕ) (M : Torus → ℂ) : Prop where
  integrable : Integrable M
  bounded : ∀ s, ‖M s + ends j a b s‖ ≤ 1
  plateau : ∀ s, 100000*S*‖symbol (character centered s) (weights a b)‖ ≤ 1 →
    M s + ends j a b s = 1
  source : ∀ {N K F : ℕ} {G : Finset Cell}, LocalMass.Cube N K F 2 H a b G →
    ∀ (tree : Tape.Tree) (z : Point),
      (∑ u ∈ G, fraction tree N u * ‖kernel centered M (embed u-z)‖) ≤
        C*j*(H/S)^2/S^((1:ℝ)/3)

def Available (C : ℝ) :=
  ∀ {a b x y S H : ℝ} {j : ℕ}, RareRoot.Rates a b x y →
    1 ≤ S → S ≤ H → 1 ≤ a^5*S^2 → √H ≤ H*a →
    tau j ≤ 1/16 → RareRoot.Scale a (tau j) S →
    ∃ M, Certified C a b S H j M

set_option linter.concreteInstances false
variable [side : SplitScale.Side]
variable {N n i r D k : ℕ} {q : Point} {R : Pair D} {tree : Tape.Tree} {C : ℝ}
  {M : Torus → ℂ}

def inputMass (N n i : ℕ) (q : Point) (R : Pair D) :=
  ∑ z ∈ input (patches N i q) (m N i) n, |U N R z|

def err (N n r i : ℕ) (q : Point) (R : Pair D) :=
  2 * ((100000 * scale N r i / m N i)^n *
    (constant n (AlignedCube.L n) (2^n) * (2*(n:ℝ)+1)^3 * inputMass N n i q R))

def weight (N i : ℕ) (q : Point) (tree : Tape.Tree) :=
  ∑ u ∈ box N i q, fraction tree N u

theorem evaluation (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hM : Certified C (a N i q) (b N i q) (scale N r i) (H N i) k M)
    {u : Cell} (hu : u ∈ box N i q) (R : Pair D) :
    ‖evaluate N n i q R (fun w => M w + ends k (a N i q) (b N i q) w) u -
      ↑(U N R (embed u))‖ ≤ err N n r i q R := by
  have h := RareGrid.regular hq
  have hw := (SplitScale.valid hn hi).1
  have hp : 0 < scale N r i := SectorComplete.scale_pos hn hi (fun _ => r)
  have hy : ∀ z ∈ input (patches N i q) (m N i) n,
      Aligned N (a N i q) (b N i q) (m N i) (AlignedCube.L n) z :=
    fun _ hmem => h.aligned hw hmem
  unfold err
  nth_rw 1 [show (2:ℝ) = 1+1 by norm_num]
  exact Reconstruction.reconstruction centered (bias₁ R) (bias₂ R) (IntegerCounts.coeff N R)
    (patches N i q) (by positivity : 0 ≤ 100000 * scale N r i)
    hw.width.m0 hw.width.L0 (a:=a N i q) (b:=b N i q) h.ha h.hb hy
    (hM.integrable.add (RareEndGeometry.ends_integrable _ _ _)).aestronglyMeasurable
    hM.bounded hM.plateau (embed u) (mem_image_of_mem embed hu)

theorem split (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hM : Certified C (a N i q) (b N i q) (scale N r i) (H N i) k M)
    (R : Pair D) (tree : Tape.Tree) :
    (∑ u ∈ box N i q, fraction tree N u * |U N R (embed u)|) ≤
      mass N n i q R tree M + mass N n i q R tree (ends k (a N i q) (b N i q)) +
      weight N i q tree * err N n r i q R := by
  apply le_trans _ (add_le_add (RareGrid.mass_add hM.integrable
    (RareEndGeometry.ends_integrable _ _ _)) le_rfl)
  rw [weight,sum_mul,RareGrid.mass,←sum_add_distrib]
  apply sum_le_sum
  intro u hu
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  have h := evaluation hn hi hq hM hu R
  rw [norm_sub_rev] at h
  have he := (norm_sub_norm_le (↑(U N R (embed u)):ℂ)
    (evaluate N n i q R (fun w => M w + ends k (a N i q) (b N i q) w) u))
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  linarith only [he,h]

theorem weight_sum (N i : ℕ) (tree : Tape.Tree) :
    ∑ q ∈ selected N i, weight N i q tree ≤ ((N:ℝ)+1)^3 := by
  have hc : (cellsAt N i).card ≤ (N+1)^3 := by
    have he := card_le_card (show cellsAt N i ⊆
        (range (N+1) ×ˢ (range (N+1) ×ˢ range (N+1))) from
      fun _ hu => (mem_filter.mp (RareGrid.mem_cellsAt hu).1).1)
    simp only [card_product,card_range] at he
    exact he.trans_eq (by ring)
  unfold weight
  rw [RareGrid.boxes]
  apply (sum_le_sum (s:=cellsAt N i) (fun u _ => fractionLeOne tree N u)).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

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

theorem one (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N R)
    (r : ℕ) (q : Point) :
    err N n r i q R ≤ ErrorSum.C n * ((N:ℝ)+1) / P r^n := by
  have hz : 0 ≤ inputMass N n i q R := sum_nonneg fun _ _ => abs_nonneg _
  have hc := constant_nn n (SplitScale.valid hn hi).1.width.L0 (by positivity : (0:ℝ) ≤ 2^n)
  have hS := SectorComplete.scale_pos hn hi (fun _ => r)
  exact one_bound (n:=n) hz (by norm_num : (0:ℝ) ≤ 400000)
    (mul_nonneg hc (by positivity : 0 ≤ (2*(n:ℝ)+1)^3))
    (by positivity : 0 < (2:ℝ)^r)
    (by positivity : 0 ≤ 100000 * SectorBridge.scale N (fun _ => r) i / m N i)
    (ErrorSum.rate hn hi (fun _ => r)) (global_mass hp _)
    (le_add_of_nonneg_right zero_le_one)

theorem error (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N R)
    (r : ℕ) (tree : Tape.Tree) :
    (∑ q ∈ selected N i, weight N i q tree * err N n r i q R) ≤
      ErrorSum.C n * ((N:ℝ)+1)^4 / P r^n := by
  have h := ErrorSum.C_pos n
  have hh : 0 < P r := by unfold P; positivity
  apply (sum_le_sum (s:=selected N i) (fun q _ =>
    mul_le_mul_of_nonneg_left (one hn hi hp r q)
      (sum_nonneg (fun _ _ => fractionNonneg tree N _)))).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (weight_sum N i tree) (by positivity)).trans_eq
  ring

def cap (N r i : ℕ) (C : ℝ) :=
  C*(500*P r)*(H N i / scale N r i)^2 / (scale N r i)^((1:ℝ)/3)

omit side in
theorem cap_bound (hc : Chosen N r) (hi : i ∈ rows N r) (hC : 0 < C) :
    cap N r i C * H N i ^ 2 ≤ (500*C) * P r ^ 855 := by
  have hp := zero_lt_one.trans_le hc.one
  have hh := zero_lt_one.trans_le ((RareCutoffs.one hc hi).trans (RareCutoffs.high hc i))
  have hs : H N i / scale N r i = P r := by
    rw [scale,div_div_eq_mul_div,mul_div_cancel_left₀ _ hh.ne']
  rw [cap,hs]
  calc
    _ = (500*C) * (P r^3 * (H N i^2 / scale N r i ^ ((1:ℝ)/3))) := by ring
    _ ≤ (500*C) * (P r^3 * P r^834) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc.gain hi)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.one (by decide)) (by positivity)

variable {j : Point → ℕ} {F : Point → Torus → ℂ}

def OnRow (N r i : ℕ) (j : Point → ℕ) :=
  ∀ q ∈ selected N i, Settings N r i (a N i q) (j q)

def Covers (N r i : ℕ) (C : ℝ) (j : Point → ℕ) (F : Point → Torus → ℂ) :=
  ∀ q ∈ selected N i, Certified C (a N i q) (b N i q) (scale N r i) (H N i) (j q) (F q)

theorem multipliers (hc : Chosen N r) (hi : i ∈ rows N r) (hm : Available C) :
    ∃ j F, OnRow N r i j ∧ Covers N r i C j F := by
  classical
  obtain ⟨j,hj⟩ := RareCutoffs.grid (side:=side) hc hi
  have he (q) (hq : q ∈ selected N i) :=
    let w := hj q hq
    hm (RareGrid.rates hq) w.one w.high w.moment w.sqrt w.small w.valid
  refine ⟨j,fun q => if hq : q ∈ selected N i then (he q hq).choose else 0,hj,?_⟩
  intro q hq
  simp only [dite_eq_left hq]
  exact (he q hq).choose_spec

theorem regular (hn : 5 ≤ n) (h₀ : i < (large N n).card) (he : eligible N R)
    (hc : Chosen N r) (hi : i ∈ rows N r) (hC : 0 < C)
    (hj : OnRow N r i j) (hf : Covers N r i C j F) (tree : Tape.Tree) :
    (∑ q ∈ selected N i, mass N n i q R tree (F q)) ≤
      (500*C*CubeTest.coeff n)*P r ^ 855 := by
  have hp := zero_lt_one.trans_le hc.one
  have hs := zero_lt_one.trans_le (RareCutoffs.one hc hi)
  have hb : 0 ≤ cap N r i C := by unfold cap; positivity
  have hk (q) (hq : q ∈ selected N i) (z : Point) :
      (∑ u ∈ box N i q, fraction tree N u * ‖kernel centered (F q) (embed u-z)‖) ≤
        cap N r i C := by
    apply ((hf q hq).source (RareGrid.local_cube hn h₀ hq) tree z).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj q hq).count hC.le)
        (sq_nonneg _)) (by positivity)
  apply (RareGrid.rowSum hn h₀ he F (fun q hq => (hf q hq).integrable) hb hk).trans
  rw [mul_left_comm,mul_comm (500*C) (CubeTest.coeff n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap_bound hc hi hC) (CubeTest.coeff_nn _)

theorem edge (n : ℕ) (hn : 5 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N i D r : ℕ} {R : Pair D} {j : Point → ℕ},
      eligible N R → Chosen N r → i ∈ rows N r → i < (large N n).card →
      OnRow N r i j → ∀ tree, (∑ q ∈ selected N i, mass N n i q R tree
        (ends (j q) (a N i q) (b N i q))) ≤ B * P r ^ 855 := by
  obtain ⟨B,hB,h⟩ := RareEndCost.rowSum (side:=side) n hn
  refine ⟨B*(2*10^20),by positivity,?_⟩
  intro N i D r R j hp hc hi h₀ hj tree
  have hP := zero_lt_one.trans_le hc.one
  have hh := zero_lt_one.trans_le ((RareCutoffs.one hc hi).trans (RareCutoffs.high hc i))
  have he (q) (hq : q ∈ selected N i) :
      tau (j q)^((7:ℝ)/8) ≤ (2*10^20)*P r ^ 855 / H N i ^ 2 :=
    (le_div_iff₀' (by positivity)).mpr (hj q hq).price
  apply (h hp h₀ (by positivity) (fun q hq => (hj q hq).small)
    (fun q hq => (hj q hq).edge) he tree).trans
  rw [mul_div_cancel₀ _ (by positivity : H N i^2 ≠ 0),mul_assoc B (2*10^20:ℝ)]

def pay (N r : ℕ) (R : Pair D) (tree : Tape.Tree) :=
  ∑ i ∈ rows N r, TapeSymmetry.mass N R tree (cellsAt N i)

/-- If a single angular regular multiplier is available at each admissible
scale and rate, the rare terminals have an aggregate O(N^(6/7)) bound.
The parameter n is retained to isolate the large fixed order. -/
theorem aggregate (hC : 0 < C) (hm : Available C) (n : ℕ) (hn : 5 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N D r : ℕ} {R : Pair D}, eligible N R →
      Chosen N r → ((N:ℝ)+1)^4 / P r ^ n ≤ 16 →
      (∀ i ∈ rows N r, i < (large N n).card) →
      ∀ tree, pay N r R tree ≤ B * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨B,hB,hb⟩ := edge (side:=side) n hn
  let T := 500*C*CubeTest.coeff n + B + ErrorSum.C n * 16
  have ht : 0 < T := by
    have := ErrorSum.C_pos n
    have hc := CubeTest.coeff_nn n
    unfold T
    positivity
  refine ⟨1000*T*2^856,by positivity,?_⟩
  intro N D r R hp hc hl hi' tree
  apply Interior.rows_bound hc _ ht.le
  intro i hi
  obtain ⟨j,F,hj,hf⟩ := multipliers (side:=side) hc hi hm
  have hv := hi' i hi
  have he : (∑ q ∈ selected N i, weight N i q tree * err N n r i q R) ≤
      ErrorSum.C n * 16 * P r ^ 855 := by
    apply (error hn hv hp r tree).trans
    rw [mul_div_assoc]
    have hs := ErrorSum.C_pos n
    exact (mul_le_mul_of_nonneg_left hl hs.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc.one))
  rw [TapeSymmetry.mass,←RareGrid.boxes]
  apply (sum_le_sum (fun q hq => split hn hv hq (hf q hq) R tree)).trans
  rw [sum_add_distrib,sum_add_distrib]
  unfold T
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (regular hn hv hp hc hi hC hj hf tree)
    (hb hp hc hi hv hj tree)) he

theorem main (hC : 0 < C) (hm : Available C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N D r : ℕ} {R : Pair D}, eligible N R →
      Chosen N r → ∀ tree, pay N r R tree ≤ B * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨B,hB,h⟩ := aggregate (side:=side) hC hm order valid_order
  exact ⟨B,hB,fun hp hc tree => h hp hc hc.smallError (fun _ hi => (hc.membership hi).1) tree⟩

end RareAggregate
