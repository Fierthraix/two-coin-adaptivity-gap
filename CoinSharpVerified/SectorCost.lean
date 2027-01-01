import Sectors
import WindowCost

noncomputable section
namespace SectorCost
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]

open Localization IntegerCounts Charges Oscillatory Finset Reconstruction MeasureTheory
open SplitScale Canonical Realize Comparison WindowCost
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def multiplier (sw : Bool) (N : ℕ) (J : ℕ → ℕ) (i : ℕ) (q : Point) (j : ℕ) :=
  Row.multiplier sw (AngularCount.tau j) (H N i) (tile sw N i q) (J i)

def branch (sw : Bool) (N : ℕ) (J A : ℕ → ℕ) (i : ℕ) (q : Point) (w : Torus) :=
  ∑ j ∈ (row sw N J A i).angles q, Sectors.extend (multiplier sw N J i q j) w

def criticalPart (N : ℕ) (J A : ℕ → ℕ) (i : ℕ) (q : Point) (w : Torus) :=
  branch false N J A i q w + branch true N J A i q w

variable {N n D i j : ℕ} {q : Point} {P : Pair D} {sw : Bool}
  {J A : ℕ → ℕ}

theorem legal (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (hj : j ∈ (row sw N J A i).angles q) :
    Integrable (multiplier sw N J i q j) ∧ Sectors.IsReal (multiplier sw N J i q j) := by
  obtain ⟨hx,hy,hd,he⟩ := Canonical.rates (sw:=sw) hq
  have hv := admissible (zero_lt_one.trans_le (valid hn hi).1.one) hx hy hj
  cases sw
  · exact ⟨RadialIntegral.band_integrable hv _ _,Sectors.real_band hv hd he⟩
  · exact ⟨SwapRestore.swapped_integrable hv _ _,Sectors.real_swappedBand_of_complement hv hd he⟩

theorem integrable_branch (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (sw : Bool) (J A : ℕ → ℕ) : Integrable (branch sw N J A i q) :=
  integrable_finsetSum _ (fun _ hj => Sectors.extend_integrable (legal hn hi hq hj).1)

theorem integrable (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i)
    (J A : ℕ → ℕ) : Integrable (criticalPart N J A i q) :=
  (integrable_branch hn hi hq false J A).add (integrable_branch hn hi hq true J A)

theorem branch_cost (hn : 5 ≤ n) (N : ℕ) (P : Pair D) (tree : Tape.Tree) (sw : Bool)
    (J A : ℕ → ℕ) :
    budget N n P tree (branch sw N J A) ≤
      32 * CriticalArcs.cost (row sw N J A) (large N n).card N n P tree := by
  unfold budget CriticalArcs.cost
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  unfold Row.cost
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [mul_sum]
  have h (j : ℕ) (hj : j ∈ (row sw N J A i).angles q) := legal hn hi' hq hj
  apply (mass_sum (F:=fun j => Sectors.extend (multiplier sw N J i q j))
    (fun _ hj => Sectors.extend_integrable (h _ hj).1)).trans
  apply sum_le_sum
  intro j hj
  unfold WindowCost.mass Row.target
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm (32:ℝ)]
  exact mul_le_mul_of_nonneg_left (Sectors.bound (h j hj).1 (h j hj).2 _ _ _) (fractionNonneg _ _ _)

theorem combined (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ (tree : Tape.Tree) (J A : ℕ → ℕ),
      budget N n P tree (criticalPart N J A) ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,h⟩ := Canonical.critical n hn
  refine ⟨64*C,by positivity,?_⟩
  intro N D P hN hp tree J A
  have hb (sw : Bool) := (branch_cost hn N P tree sw J A).trans
    (mul_le_mul_of_nonneg_left (h hN hp sw tree J A) (by norm_num))
  apply le_trans _ ((add_le_add (hb false) (hb true)).trans (le_of_eq (by ring)))
  unfold budget
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  exact mass_add (integrable_branch hn (mem_range.mp hi) hq false J A)
    (integrable_branch hn (mem_range.mp hi) hq true J A)


/-- The normalized statistic on the unselected cells, plus the one using
the full complementary multiplier on each selected cube. -/
def remainder (N n : ℕ) (P : Pair D) (t : Score.Policy N) (J A : ℕ → ℕ) :=
  outside N n P (toTree t) + budget N n P (toTree t)
    (fun i q w => 1-criticalPart N J A i q w)

/-- Removing the selected critical part, on both branches and over the
entire frequency torus, changes the adaptive ratio by O(N^(6/7)).
All masks, ranges, and multipliers here are explicit. -/
theorem remove (n : ℕ) (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ (t : Score.Policy N) (J A : ℕ → ℕ),
      |adaptive P t / best N P - remainder N n P t J A| ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,h⟩ := combined hn
  exact ⟨C,hC,fun hN hp t J A =>
    (stability hn hp t (criticalPart _ J A) (fun _ hi _ hq => integrable hn hi hq J A)).trans
      (h hN hp (toTree t) J A)⟩

/-- The remaining implication for a fixed choice of truncations. -/
theorem upper (n : ℕ) (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N →
      ∀ (J A : ℕ → ℕ) (B : ℝ), 0 ≤ B →
        (∀ P : Pair N, eligible N P → ∀ t : Score.Policy N,
          remainder N n P t J A ≤ B) →
        Gap.C N ≤ C * (N:ℝ)^((6:ℝ)/7) + B := by
  obtain ⟨C,hC,h⟩ := remove n hn
  refine ⟨C,hC,?_⟩
  intro N hN J A B hb hh
  have h₀ : 0 ≤ C * (N:ℝ)^((6:ℝ)/7) + B := by positivity
  rw [Gap.upper_iff hN h₀,IntegerCounts.upper_iff _ h₀]
  intro P hp t
  rw [← adaptive_ratio hp t]
  exact le_trans (sub_le_iff_le_add.mp ((abs_le.mp (h (by omega : 0 < N) hp t J A)).2))
    (add_le_add le_rfl (hh P hp t))

end SectorCost
