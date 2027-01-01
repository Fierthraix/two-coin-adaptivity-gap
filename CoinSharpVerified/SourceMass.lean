import Critical
import Annuli

/-! A source weight independent of the cube, deletion order and angular scale.
The localization width m need only exceed H/4. -/

noncomputable section
open IntegerCounts Localization Comparison Realize Finset

namespace SourceMass

variable {N D n m j : ℕ} {P : Pair D} {L H a b : ℝ} {s : Finset Point} {z : Point}

def weight (N : ℕ) (P : Pair D) (z : Point) := ∑ v ∈ offsets 5, |U N P (z+v)|

theorem nonneg (N : ℕ) (P : Pair D) (z : Point) : 0 ≤ weight N P z :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem slice (hp : eligible N P) (k : ℤ) (hs : ∀ z ∈ s, z.1 = k) :
    ∑ z ∈ s, weight N P z ≤ 1331 := by
  unfold weight
  rw [sum_comm]
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans
  · norm_num [offsets_card]
  intro v _
  have h := unit_mass hp (k+v.1) (s.image (fun z => z + v)) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact congrArg (· + v.1) (hs x hx))
  rwa [sum_image (add_left_injective v).injOn] at h

theorem total (hp : eligible N P) (R : ℕ) (hr : (R:ℝ)+1 ≤ 4*H^2)
    (hs : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 ≤ R) :
    ∑ z ∈ s, weight N P z ≤ 5324 * H^2 := by
  unfold weight
  rw [sum_comm]
  apply (sum_le_sum (g:=fun _ => 4*H^2) ?_).trans
  · simp only [sum_const,nsmul_eq_mul,offsets_card]
    push_cast
    exact le_of_eq (by ring)
  intro v _
  have h := mass_by_splits hp (s.image (fun z => z + v)) (Icc v.1 (R + v.1)) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx0,hx1⟩ := hs x hx
    rw [mem_Icc]
    exact ⟨le_add_of_nonneg_left hx0,add_le_add_left hx1 _⟩)
  rw [sum_image (add_left_injective v).injOn,Int.card_Icc,
    show ((R:ℤ)+v.1+1-v.1).toNat = R+1 by omega] at h
  push_cast at h
  exact h.trans hr

def coefficient (n : ℕ) (L : ℝ) :=
  ∑ j ∈ range 6, 4^j * constant j L (2^n)

theorem coeff_nonneg (n : ℕ) (hL : 0 ≤ L) : 0 ≤ coefficient n L :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (constant_nn j hL (by positivity))

/-- One pointwise majorant for all four profiles, at the localization width m. -/
theorem power_bound (P : Pair D) (hm : 0 < m) (hH : 0 < H) (hw : H ≤ 4*m)
    (hL : 0 ≤ L) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hj : j ≤ 5) (hn : 5 ≤ n) (hz : z ∈ output s m n)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y) :
    H^j * |power (weights a b) j (fun y => mask m n s y * U N P y) z| ≤
      coefficient n L * weight N P z := by
  have hjn := hj.trans hn
  have h₀ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hf : Jet m z j (mask m n s) (2^n) := (cutoff_jet hm n _ z).lower hjn
  have hne : Near j z (Aligned N a b m L) :=
    fun _ hv => hy _ (shift_grow hz (offsets_mono hjn hv))
  have he := pointwise (bias₁ P) (bias₂ P) (coeff N P) h₀ hL ha hb hf hne
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le hw j) (abs_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 4^j)).trans
  rw [← mul_assoc]
  have hc : 4^j * constant j L (2^n) ≤ coefficient n L :=
    single_le_sum (fun i _ => mul_nonneg (by positivity) (constant_nn i hL (by positivity)))
      (by simp only [mem_range]; omega : j ∈ range 6)
  have hu : (∑ v ∈ offsets j, |U N P (z+v)|) ≤ weight N P z :=
    sum_le_sum_of_subset_of_nonneg (offsets_mono hj) (fun _ _ _ => abs_nonneg _)
  exact mul_le_mul hc hu (sum_nonneg (fun _ _ => abs_nonneg _)) (coeff_nonneg n hL)

end SourceMass
