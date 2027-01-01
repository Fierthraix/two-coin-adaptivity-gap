import RareAggregate
import Uncovered

/-! Pass from the assembled small-rate bound to the actual adaptive
comparison constant. The only input is availability of the regular tests. -/
noncomputable section
namespace RareAssembly
open Realize Comparison Oscillatory Finset TapeSymmetry
open RareGrid (oriented cellsAt cellsAt_iff mem_cellsAt split_disjoint)
open RareAggregate (Available)
open SplitScale (H Side)
open InteriorCover (mass_union)

variable {N D r i : ℕ} {P : Pair D} {u : Cell} {C : ℝ}

theorem orient_strip (hu : u ∈ Uncovered.strip N) :
    ∃ o : Orientation, orient N o u ∈ cells N ∧ oriented N (orient N o u) := by
  obtain ⟨hc,hm,ht⟩ := mem_filter.mp hu
  have he : 0 < LowRate.boundary N u := lt_of_le_of_lt (by positivity) hm
  obtain ⟨ha,hb⟩ := lt_min_iff.mp he
  have hk : 0 < u.1 := by
    by_contra! hh
    have hz : u.1=0 := by omega
    have h := (lt_min_iff.mp ha).1
    norm_num [firstRate,hz] at h
  have hl : u.1 < N := by
    by_contra! hh
    have h := (lt_min_iff.mp hb).1
    norm_num [secondRate,Nat.sub_eq_zero_of_le hh] at h
  obtain ⟨sw,f,hs,hab,hb'⟩ := TapeSymmetry.sort hc hk hl
  change firstRate (orient N (sw,f,false) u) = LowRate.boundary N u at hs
  by_cases hq : secondRate N (orient N (sw,f,false) u) ≤ 1/2
  · exact ⟨(sw,f,false),orient_mem _ hc,he.trans_eq hs.symm,hs.le.trans ht.le,
      hab,hq,hm.le.trans hs.ge⟩
  obtain ⟨ha₀,hb₀⟩ := orient_rates (sw,f,false) hc hk hl
  obtain ⟨ha₁,hb₁⟩ := orient_rates (sw,f,true) hc hk hl
  have hy : firstRate (orient N (sw,f,true) u) = firstRate (orient N (sw,f,false) u) :=
    ha₁.trans ha₀.symm
  have hz : secondRate N (orient N (sw,f,true) u) =
      1-secondRate N (orient N (sw,f,false) u) := by
    rw [hb₁,hb₀]
    rfl
  refine ⟨(sw,f,true),orient_mem _ hc,?_,?_,?_,?_,?_⟩
  · rw [hy,hs]; exact he
  · rw [hy,hs]; exact ht.le
  · rw [hy,hz]; linarith only [hb']
  · rw [hz]; linarith only [hq]
  · rw [hy,hs]; exact hm.le

set_option linter.concreteInstances false
section
variable [side : Side]

def band (N : ℕ) (I : Finset ℕ) := I.biUnion (cellsAt N)

theorem band_pay (P : Pair D) (tree : Tape.Tree) :
    mass N P tree (band N (Cutoffs.rows N r)) = RareAggregate.pay N r P tree := by
  have hd : ((Cutoffs.rows N r) : Set ℕ).PairwiseDisjoint (cellsAt N) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact split_disjoint h
    · exact (split_disjoint h).symm
  rw [mass,band,sum_biUnion hd]
  rfl

end

def both (N : ℕ) (I : Finset ℕ) := @band ⟨false⟩ N I ∪ @band ⟨true⟩ N I

theorem mem_both {I : Finset ℕ} (hu : u ∈ cells N) (ho : oriented N u) (hi : i ∈ I)
    (hl : H N i ^ 2 ≤ ((min u.1 (N-u.1):ℕ):ℝ))
    (hh : ((min u.1 (N-u.1):ℕ):ℝ) < 2*H N i ^ 2) : u ∈ both N I := by
  rw [Nat.cast_min] at hl hh
  obtain ⟨hk,hl⟩ := le_min_iff.mp hl
  have hN := (TapeSymmetry.valid hu).1
  apply mem_union.mpr
  rcases min_lt_iff.mp hh with h|h
  · exact Or.inl (mem_biUnion.mpr ⟨i,hi,(cellsAt_iff (side:=⟨false⟩)).mpr
      ⟨hu,hN,hk,hl,h,ho⟩⟩)
  · exact Or.inr (mem_biUnion.mpr ⟨i,hi,(cellsAt_iff (side:=⟨true⟩)).mpr
      ⟨hu,hN,hk,hl,h,ho⟩⟩)


open Cutoffs

open scoped Classical
def ordered (N : ℕ) := (cells N).filter (oriented N)

theorem ordered_subset (hc : Chosen N r) :
    ordered N ⊆ SmallSplit.small N r ∪ both N (rows N r) := by
  intro u hu
  obtain ⟨hu,ho⟩ := mem_filter.mp hu
  apply mem_union.mpr
  by_cases hs : u ∈ SmallSplit.small N r
  · exact Or.inl hs
  · obtain ⟨i,hi,hl,hh⟩ := SmallSplit.outside hc hu hs
    exact Or.inr (mem_both hu ho hi hl hh)

theorem ordered_bound (hC : 0 < C) (hM : Available C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ tree, mass N P tree (ordered N) ≤ B * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨a,ha,h₁⟩ := RareAggregate.main (side:=⟨false⟩) hC hM
  obtain ⟨b,hb,h₂⟩ := RareAggregate.main (side:=⟨true⟩) hC hM
  obtain ⟨c,hc,h₃⟩ := SmallSplit.main
  refine ⟨c+(a+b),add_pos hc (add_pos ha hb),?_⟩
  intro N D P hN hp tree
  obtain ⟨r,hr⟩ := Cutoffs.choose hN
  apply (mass_mono P tree (ordered_subset hr)).trans
  apply (mass_union _ _ _ _).trans
  rw [add_mul,add_mul]
  apply add_le_add (h₃ hp hr tree)
  unfold both
  apply (mass_union _ _ _ _).trans
  rw [band_pay (side:=⟨false⟩),band_pay (side:=⟨true⟩)]
  exact add_le_add (h₁ hp hr tree) (h₂ hp hr tree)

theorem strip (hC : 0 < C) (hM : Available C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ tree, mass N P tree (Uncovered.strip N) ≤ B * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨c,hc,h⟩ := ordered_bound hC hM
  refine ⟨8*c,by positivity,?_⟩
  intro N D P hN hp tree
  rw [mul_assoc]
  apply cover_uniform (G:=ordered N) hp tree (filter_subset _ _)
  · intro u hu
    obtain ⟨o,ho⟩ := orient_strip hu
    exact ⟨o,mem_filter.mpr ho⟩
  · exact fun _ hq => h hN hq

theorem upper (hC : 0 < C) (hM : Available C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ}, 2 ≤ N → Gap.C N ≤ B*(N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨b,hb,h⟩ := strip hC hM
  obtain ⟨c,hc,hu⟩ := Uncovered.upper
  refine ⟨c+b,add_pos hc hb,?_⟩
  intro N hN
  rw [add_mul]
  apply hu hN _ (by positivity)
  intro P hp t
  exact h (by omega : 0 < N) hp (toTree t)

end RareAssembly
