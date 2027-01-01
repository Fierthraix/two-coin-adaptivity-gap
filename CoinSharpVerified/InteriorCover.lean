import InteriorFinal
import SmallSplit

/-! The interior of the empirical-rate square is covered after exchange
and reflection. Rows are disjoint within each choice of the shorter tape. -/
noncomputable section
namespace InteriorCover
open Realize Comparison IntegerCounts Oscillatory Finset TapeSymmetry SplitScale

def interior (N : ℕ) := (cells N).filter fun u =>
  1/20 ≤ min (min (firstRate u) (1-firstRate u))
    (min (secondRate N u) (1-secondRate N u))

variable {N D r i : ℕ} {P : Pair D} {u : Cell}

theorem mem_interior :
    u ∈ interior N ↔ u ∈ cells N ∧ 1/20 ≤ min (min (firstRate u) (1-firstRate u))
      (min (secondRate N u) (1-secondRate N u)) := mem_filter

theorem orient_inter (hu : u ∈ interior N) :
    ∃ o : Orientation, orient N o u ∈ cells N ∧ oriented N (orient N o u) := by
  obtain ⟨hc,hm⟩ := mem_interior.mp hu
  obtain ⟨ha,hb⟩ := le_min_iff.mp hm
  have hk : 0 < u.1 := by
    by_contra! hh
    have he : u.1 = 0 := by omega
    have h := (le_min_iff.mp ha).1
    norm_num [firstRate,he] at h
  have hl : u.1 < N := by
    by_contra! hh
    have h := (le_min_iff.mp hb).1
    norm_num [secondRate,Nat.sub_eq_zero_of_le hh] at h
  obtain ⟨sw,f,he,hab,hb'⟩ := TapeSymmetry.sort hc hk hl
  exact ⟨(sw,f,false),orient_mem _ hc,hm.trans he.ge,hab,hb'⟩

theorem mass_union (P : Pair D) (tree : Tape.Tree) (A B : Finset Cell) :
    mass N P tree (A ∪ B) ≤ mass N P tree A + mass N P tree B := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (fractionNonneg _ _ _) (abs_nonneg _))

set_option linter.concreteInstances false
section
variable [side : Side]

def band (N : ℕ) (I : Finset ℕ) := I.biUnion (cellsAt N)

/-- Since rates are filtered at the cell level, every cube has an
oriented anchor. No further terminals are lost in selecting cubes. -/
theorem all_selected (N i : ℕ) :
    Canonical.selected N i = (cellsAt N i).image (AlignedCube.tag (m N i)) := by
  apply filter_true_of_mem
  intro q hq
  have ha := (mem_filter.mp (AlignedCube.anchor_mem hq)).1
  exact (mem_cellsAt ha).2.2.2.2.2

theorem band_mass (P : Pair D) (tree : Tape.Tree) (I : Finset ℕ) :
    mass N P tree (band N I) =
      ∑ i ∈ I, ∑ q ∈ Canonical.selected N i, ∑ u ∈ WindowCost.box N i q,
        fraction tree N u * |U N P (embed u)| := by
  have hd : (I : Set ℕ).PairwiseDisjoint (cellsAt N) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact split_disjoint h
    · exact (split_disjoint h).symm
  rw [mass,band,sum_biUnion hd]
  apply sum_congr rfl
  intro i _
  rw [all_selected]
  exact AlignedCube.sum_fibers _ _ _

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

theorem band_pay [side : Side] (P : Pair D) (tree : Tape.Tree) :
    mass N P tree (band N (rows N r)) = Interior.pay N r P tree :=
  band_mass P tree _

/-- Coverage with either tape first, conditional only on the rate ordering. -/
theorem ordered_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ tree, mass N P tree (ordered N) ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨a,ha,h₁⟩ := @Interior.main ⟨false⟩
  obtain ⟨b,hb,h₂⟩ := @Interior.main ⟨true⟩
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
  exact add_le_add (h₁ hN hp hr tree) (h₂ hN hp hr tree)

/-- All four empirical frequencies at least 1/20, with no ordering of
the two tapes or the two frequencies assumed. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ tree, mass N P tree (interior N) ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨c,hc,h⟩ := ordered_bound
  refine ⟨8*c,by positivity,?_⟩
  intro N D P hN hp tree
  rw [mul_assoc]
  apply cover_uniform (G:=ordered N) hp tree (filter_subset _ _)
  · intro u hu
    obtain ⟨o,ho⟩ := orient_inter hu
    exact ⟨o,mem_filter.mpr ho⟩
  · exact fun _ hq => h hN hq

end InteriorCover

