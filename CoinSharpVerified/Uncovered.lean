import InteriorCover
import LowRate

/-! A direct reduction to a strip of empirical rates. -/
noncomputable section
namespace Uncovered
open Realize Comparison IntegerCounts Oscillatory Finset TapeSymmetry

def strip (N : ℕ) := (cells N).filter fun u =>
  (N:ℝ)^((-1:ℝ)/7) < LowRate.boundary N u ∧ LowRate.boundary N u < 1/20

def remainder (N : ℕ) (P : Pair D) (t : Score.Policy N) :=
  mass N P (toTree t) (strip N)

variable {N D : ℕ} {P : Pair D}

theorem total (hp : eligible N P) (t : Score.Policy N) :
    adaptive P t / best N P = mass N P (toTree t) (cells N) := by
  rw [adaptive_ratio hp t,domain,sum_image embed_inj.injOn,mass]
  apply sum_congr rfl
  intro u hu
  rw [h_embed t hu]

theorem paid :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ tree, mass N P tree (cells N \ strip N) ≤ C*(N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨c,hc,h⟩ := InteriorCover.main
  refine ⟨c+8*(5+3*1),by positivity,?_⟩
  intro N D P hN hp tree
  let A := (cells N).filter (fun z => LowRate.boundary N z ≤ 1*(N:ℝ)^((-1:ℝ)/7))
  have he : cells N \ strip N ⊆ InteriorCover.interior N ∪ A := by
    intro u hu
    obtain ⟨hu,hs⟩ := mem_sdiff.mp hu
    rw [mem_union]
    by_cases hh : 1/20 ≤ LowRate.boundary N u
    · exact Or.inl (mem_filter.mpr ⟨hu,hh⟩)
    refine Or.inr (mem_filter.mpr ⟨hu,?_⟩)
    rw [one_mul]
    exact le_of_not_gt fun hf => hs (mem_filter.mpr ⟨hu,hf,lt_of_not_ge hh⟩)
  apply (mass_mono P tree he).trans
  apply (InteriorCover.mass_union _ _ _ _).trans
  rw [add_mul,mul_assoc 8]
  exact add_le_add (h hN hp tree)
    (LowRate.boundary_power (C:=1) zero_le_one hN hp tree (filter_subset _ _) fun _ hx =>
      (mem_filter.mp hx).2)

theorem remove :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {P : Pair D}, 0 < N → eligible N P →
      ∀ t : Score.Policy N, adaptive P t / best N P - remainder N P t ∈
        Set.Icc 0 (C*(N:ℝ)^((6:ℝ)/7)) := by
  obtain ⟨C,hC,h⟩ := paid
  refine ⟨C,hC,?_⟩
  intro N D P hN hp t
  rw [total hp t, remainder,mass,mass,←sum_sdiff (show strip N ⊆ cells N from filter_subset _ _),
    add_sub_cancel_right]
  exact ⟨sum_nonneg fun u _ => mul_nonneg (fractionNonneg _ _ u) (abs_nonneg _),
    h hN hp _⟩

theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ B : ℝ, 0 ≤ B →
      (∀ P : Pair N, eligible N P → ∀ t : Score.Policy N, remainder N P t ≤ B) →
        Gap.C N ≤ C*(N:ℝ)^((6:ℝ)/7)+B := by
  obtain ⟨C,hC,h⟩ := remove
  refine ⟨C,hC,?_⟩
  intro N hN B hb hh
  have h₀ : 0 ≤ C*(N:ℝ)^((6:ℝ)/7)+B := by positivity
  rw [Gap.upper_iff hN h₀,IntegerCounts.upper_iff _ h₀]
  intro P hp t
  rw [← adaptive_ratio hp t]
  exact le_trans (sub_le_iff_le_add.mp (h (by omega : 0 < N) hp t).2)
    (add_le_add le_rfl (hh P hp t))

end Uncovered
