import Canonical

/-! The cost of an arbitrary torus multiplier on a canonical cube. -/
noncomputable section
namespace WindowCost
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction MeasureTheory
open SplitScale Canonical Realize Comparison

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def box (N i : ℕ) (q : Point) := AlignedCube.fiber (m N i) (cellsAt N i) q

def evaluate (N n i : ℕ) (q : Point) (P : Pair D) (M : Torus → ℂ) (u : Cell) :=
  let s := (box N i q).image embed
  restore centered M (output s (m N i) n) (fun x => mask (m N i) n s x * U N P x) (embed u)

def mass (N n i : ℕ) (q : Point) (P : Pair D) (tree : Tape.Tree) (M : Torus → ℂ) :=
  ∑ u ∈ box N i q, fraction tree N u * ‖evaluate N n i q P M u‖

variable {N n i D : ℕ} {q : Point} {P : Pair D} {tree : Tape.Tree} {M G : Torus → ℂ}

theorem evaluate_sum {ι : Type*} {s : Finset ι} {F : ι → Torus → ℂ}
    (h : ∀ j ∈ s, Integrable (F j)) (u : Cell) :
    evaluate N n i q P (fun w => ∑ j ∈ s, F j w) u =
      ∑ j ∈ s, evaluate N n i q P (F j) u := by
  unfold evaluate restore
  simp_rw [sum_mul]
  rw [integral_finsetSum]
  exact fun j hj => BandRestore.integrable_weighted (h j hj) _ _ _

theorem mass_sum {ι : Type*} {s : Finset ι} {F : ι → Torus → ℂ}
    (h : ∀ j ∈ s, Integrable (F j)) :
    mass N n i q P tree (fun w => ∑ j ∈ s, F j w) ≤
      ∑ j ∈ s, mass N n i q P tree (F j) := by
  unfold mass
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro u _
  rw [evaluate_sum h,←mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (fractionNonneg _ _ _)

theorem mass_add (hM : Integrable M) (hG : Integrable G) :
    mass N n i q P tree (fun w => M w + G w) ≤
      mass N n i q P tree M + mass N n i q P tree G := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  unfold evaluate restore
  simp_rw [add_mul]
  rw [integral_add (BandRestore.integrable_weighted hM _ _ _)
    (BandRestore.integrable_weighted hG _ _ _)]
  exact norm_add_le _ _

theorem reconstruction (hm : 0 < m N i) (hM : Integrable M) :
    (∑ u ∈ box N i q, fraction tree N u * |U N P (embed u)|) ≤
      mass N n i q P tree M + mass N n i q P tree (fun w => 1 - M w) := by
  have hh := mass_add (N:=N) (n:=n) (i:=i) (q:=q) (P:=P) (tree:=tree)
    hM ((integrable_const (1:ℂ)).sub hM)
  simp only [Pi.sub_apply,add_sub_cancel] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro u hu
  have h₁ : evaluate N n i q P (fun _ => 1) u = ↑(U N P (embed u)) :=
    restore_one centered hm _ _ _ _ (mem_image_of_mem embed hu)
  rw [h₁,Complex.norm_real,Real.norm_eq_abs]


/-- All cells actually hit by at least one selected first-orientation cube.
Closed dyadic boundaries can be present in more than one cube. -/
def covered (N n : ℕ) :=
  (range (large N n).card).biUnion (fun i => (selected N i).biUnion (box N i))

def outside (N n : ℕ) (P : Pair D) (tree : Tape.Tree) :=
  ∑ u ∈ cells N \ covered N n, fraction tree N u * |U N P (embed u)|

def budget (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (F : ℕ → Point → Torus → ℂ) :=
  ∑ i ∈ range (large N n).card, ∑ q ∈ selected N i, mass N n i q P tree (F i q)

omit side in
theorem biUnion_bound {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [biUnion_insert,sum_insert ha]
      apply le_trans _ (add_le_add le_rfl ih)
      have h := sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f)
      exact le_trans (le_add_of_nonneg_right (sum_nonneg (fun x _ => hf x))) h.le

theorem partition (hn : 5 ≤ n) (hp : eligible N P) (t : Score.Policy N)
    (F : ℕ → Point → Torus → ℂ)
    (hF : ∀ i < (large N n).card, ∀ q ∈ selected N i, Integrable (F i q)) :
    adaptive P t / best N P ≤
      outside N n P (toTree t) + budget N n P (toTree t) F +
        budget N n P (toTree t) (fun i q w => 1-F i q w) := by
  let f := fun u => fraction (toTree t) N u * |U N P (embed u)|
  have hf (u) : 0 ≤ f u := mul_nonneg (fractionNonneg _ _ _) (abs_nonneg _)
  have hcov : covered N n ⊆ cells N := by
    intro u hu
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hu
    obtain ⟨q,_,h⟩ := mem_biUnion.mp h
    exact (mem_cellsAt (mem_filter.mp h).1).1
  have he : adaptive P t / best N P = ∑ u ∈ cells N, f u := by
    rw [adaptive_ratio hp t,domain,sum_image embed_inj.injOn]
    apply sum_congr rfl
    intro u hu
    rw [h_embed t hu]
  rw [he,←sum_sdiff hcov,add_assoc]
  apply add_le_add le_rfl
  unfold budget
  rw [← sum_add_distrib]
  apply (biUnion_bound _ _ f hf).trans
  apply sum_le_sum
  intro i hi
  rw [← sum_add_distrib]
  apply (biUnion_bound _ _ f hf).trans
  apply sum_le_sum
  intro q hq
  exact reconstruction (valid hn (mem_range.mp hi)).1.width.m0 (hF i (mem_range.mp hi) q hq)


theorem boxes {N i : ℕ} :
    (Set.univ : Set Point).PairwiseDisjoint (box N i) := by
  intro q _ r _ h
  apply disjoint_left.mpr
  intro u hu hv
  exact h ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)

theorem rows (N : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun i => (selected N i).biUnion (box N i)) := by
  intro i _ j _ h
  have hs : Disjoint (cellsAt N i) (cellsAt N j) := by
    rcases lt_or_gt_of_ne h with hi|hj
    · exact split_disjoint hi
    · exact (split_disjoint hj).symm
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨q,_,hu⟩ := mem_biUnion.mp hu
  obtain ⟨r,_,hv⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp hs (mem_filter.mp hu).1 (mem_filter.mp hv).1

theorem one (hm : 0 < m N i) :
    mass N n i q P tree (fun _ => 1) =
      ∑ u ∈ box N i q, fraction tree N u * |U N P (embed u)| := by
  apply sum_congr rfl
  intro u hu
  have he : evaluate N n i q P (fun _ => 1) u = ↑(U N P (embed u)) :=
    restore_one centered hm _ _ _ _ (mem_image_of_mem embed hu)
  rw [he,Complex.norm_real,Real.norm_eq_abs]

theorem original (hn : 5 ≤ n) (hp : eligible N P) (t : Score.Policy N) :
    adaptive P t / best N P =
      outside N n P (toTree t) + budget N n P (toTree t) (fun _ _ _ => 1) := by
  let f := fun u => fraction (toTree t) N u * |U N P (embed u)|
  have hcov : covered N n ⊆ cells N := by
    intro u hu
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hu
    obtain ⟨q,_,h⟩ := mem_biUnion.mp h
    exact (mem_cellsAt (mem_filter.mp h).1).1
  have he : adaptive P t / best N P = ∑ u ∈ cells N, f u := by
    rw [adaptive_ratio hp t,domain,sum_image embed_inj.injOn]
    apply sum_congr rfl
    intro u hu
    rw [h_embed t hu]
  rw [he,←sum_sdiff hcov]
  congr 1
  unfold covered budget
  rw [sum_biUnion (fun _ _ _ _ h => rows N (Set.mem_univ _) (Set.mem_univ _) h)]
  apply sum_congr rfl
  intro i hi
  rw [sum_biUnion (fun _ _ _ _ h => boxes (Set.mem_univ _) (Set.mem_univ _) h)]
  exact sum_congr rfl fun _ _ => (one (valid hn (mem_range.mp hi)).1.width.m0).symm

theorem mass_complement (hM : Integrable M) :
    mass N n i q P tree (fun w => 1-M w) ≤
      mass N n i q P tree (fun _ => 1) + mass N n i q P tree M := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  unfold evaluate restore
  simp_rw [sub_mul]
  rw [integral_sub (BandRestore.integrable_weighted (integrable_const (1:ℂ)) _ _ _)
    (BandRestore.integrable_weighted hM _ _ _)]
  exact norm_sub_le _ _

theorem stability (hn : 5 ≤ n) (hp : eligible N P) (t : Score.Policy N)
    (F : ℕ → Point → Torus → ℂ)
    (hF : ∀ i < (large N n).card, ∀ q ∈ selected N i, Integrable (F i q)) :
    |adaptive P t / best N P -
      (outside N n P (toTree t) + budget N n P (toTree t) (fun i q w => 1-F i q w))| ≤
        budget N n P (toTree t) F := by
  apply abs_le.mpr
  constructor
  · have he : budget N n P (toTree t) (fun i q w => 1-F i q w) ≤
       budget N n P (toTree t) (fun _ _ _ => 1) + budget N n P (toTree t) F := by
      unfold budget
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro i hi
      rw [←sum_add_distrib]
      exact sum_le_sum fun q hq => mass_complement (hF i (mem_range.mp hi) q hq)
    rw [original hn hp t]
    linarith
  · linarith only [partition hn hp t F hF]

end WindowCost
