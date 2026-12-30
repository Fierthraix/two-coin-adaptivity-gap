import Localization
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
Normalized continuous Fourier inversion and multiplier reconstruction in
SharpUpper.md §1. The frequency variables lie in (ℝ / ℤ)³, with normalized
Haar measure. Real coordinates in these circles represent turns, i.e. an
angle divided by 2π. Both the usual chart and the shifted cover of §4 occur.
-/
noncomputable section
namespace Reconstruction
open MeasureTheory UnitAddTorus Localization Finset
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Index := Fin 3 → ℤ

/-- Integer labels of the ordinary torus characters. -/
def plain : Point →+ Index where
  toFun y := ![y.1, y.2.1, y.2.2]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' := by intros; funext i; fin_cases i <;> rfl

/-- An injective integer change on character labels implements a torus
    cover. A translation of the original angular variables is also allowed. -/
structure Chart where
  index : Point →+ Index
  inj : Function.Injective index
  origin : Torus

def standard : Chart where
  index := plain
  inj := by
    intro x y h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  origin := 0

/-- At displacement (k,i,j), centered counts have displacements
    x₀ = 2i − k, y₀ = 2j + k. Coordinate order is T,w,z. -/
def centeredIndex : Point →+ Index where
  toFun x := ![2*x.1, 2*x.2.1 - 2*x.2.2 - 2*x.1, 2*x.2.1 + 2*x.2.2]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' := by
    intros
    funext i
    fin_cases i <;> simp <;> ring

def centered : Chart where
  index := centeredIndex
  inj := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [centeredIndex] at h0 h1 h2
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  origin := ![0, ((1/2:ℝ) : UnitAddCircle), ((1/2:ℝ) : UnitAddCircle)]

def character (C : Chart) (t : Torus) (x : Point) : ℂ :=
  mFourier (C.index x) t * mFourier (plain x) C.origin

theorem character_add (C : Chart) (t : Torus) (x y : Point) :
    character C t (x+y) = character C t x * character C t y := by
  simp only [character, map_add, mFourier_add]
  ring

theorem character_unit (C : Chart) (t : Torus) (x : Point) :
    ‖character C t x‖ = 1 := by
  simp only [character, mFourier, ContinuousMap.coe_mk, norm_mul,
    norm_prod, fourier_apply, Circle.norm_coe, prod_const_one, mul_one]

theorem continuous_character (C : Chart) (x : Point) :
    Continuous (fun t => character C t x) :=
  (mFourier (C.index x)).continuous.mul continuous_const

theorem monomial_integral (x y : Index) :
    (∫ t : Torus, mFourier x t * mFourier (-y) t) = if x = y then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3))) y x
  simp only [mFourierLp, ContinuousMap.inner_toLp] at h
  simpa only [mFourier_neg, eq_comm (a := y)] using h

theorem orthogonal (C : Chart) (x y : Point) :
    (∫ t : Torus, character C t x * character C t (-y)) = if x = y then 1 else 0 := by
  have e (t : Torus) :
      character C t x * character C t (-y) =
      mFourier (C.index x) t * mFourier (-C.index y) t *
        mFourier (plain (x + -y)) C.origin := by
    simp only [character, map_neg, map_add, mFourier_add]
    ring
  simp_rw [e]
  rw [integral_mul_const, monomial_integral]
  simp only [C.inj.eq_iff]
  split
  · rename_i h
    simp [h, mFourier_zero]
  · simp

theorem normalized_cube (F : Torus → ℂ) :
    (∫ t : Torus, F t) =
    ∫ t : Fin 3 → ℝ in {t | ∀ i, t i ∈ Set.Ioc (0:ℝ) 1}, F (fun i => (t i : UnitAddCircle)) := by
  simpa only [zero_add] using integral_preimage F (fun _ => 0)

/-- The transform sign agrees with Localization.transform. -/
def restore (C : Chart) (M : Torus → ℂ) (s : Finset Point) (g : Arr) (x : Point) : ℂ :=
  ∫ t, M t * (character C t x * transform (character C t) s g)

def kernel (C : Chart) (M : Torus → ℂ) (x : Point) : ℂ :=
  ∫ t, M t * character C t x

variable {M : Torus → ℂ} {B : ℝ}

/-- With a measurable bounded multiplier the reconstruction is convolution
    of the original finite array with the multiplier's inverse transform. -/
theorem convolution (C : Chart) (s : Finset Point) (g : Arr) (x : Point)
    (hM : Integrable M) :
    restore C M s g x = ∑ y ∈ s, kernel C M (x-y) * (g y : ℂ) := by
  have e (t : Torus) : M t * (character C t x * transform (character C t) s g) =
      ∑ y ∈ s, M t * character C t (x-y) * (g y : ℂ) := by
    simp only [transform, sub_eq_add_neg, character_add, mul_sum, mul_assoc]
  unfold restore
  simp_rw [e]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro y _
    exact integral_mul_const _ _
  · intro y _
    apply Integrable.mul_const
    exact hM.mul_bdd (continuous_character C (x-y)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (character_unit C t _).le)

theorem kernel_one (C : Chart) (x y : Point) :
    kernel C (fun _ => 1) (x-y) = if x = y then 1 else 0 := by
  simp only [kernel, one_mul, sub_eq_add_neg, character_add, orthogonal]

theorem inversion (C : Chart) (s : Finset Point) (g : Arr) (x : Point) :
    restore C (fun _ => 1) s g x = if x ∈ s then (g x : ℂ) else 0 := by
  rw [convolution C s g x (integrable_const (1:ℂ))]
  simp [kernel_one, ite_mul]

theorem continuous_weighted (C : Chart) (s : Finset Point) (g : Arr) (x : Point) :
    Continuous (fun t => character C t x * transform (character C t) s g) := by
  apply (continuous_character C x).mul
  unfold transform
  exact continuous_finsetSum _ fun y _ => (continuous_character C (-y)).mul continuous_const

/-- A pointwise small spectral tail implies a uniform pointwise physical error.
    Measurability and the two multiplier conditions are all that is needed. -/
theorem plateau (C : Chart) (s : Finset Point) (g : Arr) (x : Point)
    (w : Dir → ℝ) (S ε : ℝ) (hε : 0 ≤ ε)
    (hM : AEStronglyMeasurable M) (hb : ∀ t, ‖M t‖ ≤ B)
    (h1 : ∀ t, S * ‖symbol (character C t) w‖ ≤ 1 → M t = 1)
    (hsmall : ∀ t, 1 ≤ S * ‖symbol (character C t) w‖ →
      ‖transform (character C t) s g‖ ≤ ε) :
    ‖restore C M s g x - (if x ∈ s then (g x : ℂ) else 0)‖ ≤ (B+1)*ε := by
  let G := fun t => character C t x * transform (character C t) s g
  have hg : Integrable G := (continuous_weighted C s g x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h : Integrable (fun t => M t * G t) :=
    hg.bdd_mul hM (Filter.Eventually.of_forall hb)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  rw [← inversion C s g x]
  simp only [restore, one_mul]
  rw [← integral_sub h hg]
  have bound (t : Torus) : ‖M t * G t - G t‖ ≤ (B+1)*ε := by
    rcases le_total (S * ‖symbol (character C t) w‖) 1 with hl|hr
    · rw [h1 t hl, one_mul, sub_self, norm_zero]
      positivity
    · rw [← sub_one_mul, norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · exact (norm_sub_le _ _).trans (add_le_add (hb t) norm_one.le)
      · simpa only [G, norm_mul, character_unit, one_mul] using hsmall t hr
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (volume : Measure Torus))
      (f := fun t => M t * G t - G t) (Filter.Eventually.of_forall bound)

variable {ι : Type} [Fintype ι] {m n N : ℕ} {a b L S : ℝ}

theorem mem_output {s : Finset Point} {x : Point} (hx : x ∈ s) :
    x ∈ output s m n := by
  apply mem_grow.mpr
  refine ⟨x, hx, 0, ?_, add_zero x⟩
  simp [offsets]
  omega

/-- The original values are recovered exactly on the original set for a
    constant multiplier, despite the support enlargement in Localization. -/
theorem restore_one (C : Chart) (hm : 0 < m) (s : Finset Point) (n : ℕ)
    (g : Arr) (x : Point) (hx : x ∈ s) :
    restore C (fun _ => 1) (output s m n) (fun y => mask m n s y * g y) x = (g x : ℂ) := by
  rw [inversion, ite_eq_left (mem_output hx), mask_one hm s hx n, one_mul]

/-- Local reconstruction for every unitary chart above, including the finite
    cover. Here m is the integer spatial scale, n the deletion order and N
    the toss budget. No regularity beyond measurability is imposed on M. -/
theorem reconstruction_all (C : Chart) (p q w : ι → ℝ) (s : Finset Point)
    (hS : 0 ≤ S) (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y)
    (hM : AEStronglyMeasurable M) (hB : ∀ t, ‖M t‖ ≤ B)
    (h1 : ∀ t, S * ‖symbol (character C t) (weights a b)‖ ≤ 1 → M t = 1)
    (x : Point) :
    ‖restore C M (output s m n) (fun y => mask m n s y * counts N p q w y) x -
       ((mask m n s x * counts N p q w x : ℝ) : ℂ)‖ ≤
    (B+1) * ((S/m)^n * (constant n L (2^n) * (2*(n:ℝ)+1)^3 *
      ∑ y ∈ input s m n, |counts N p q w y|)) := by
  have hA := constant_nn n hL (by positivity : (0:ℝ) ≤ 2^n)
  have hε : 0 ≤ (S/m)^n * (constant n L (2^n) * (2*(n:ℝ)+1)^3 *
      ∑ y ∈ input s m n, |counts N p q w y|) := by
    positivity
  have h := plateau C (output s m n) (fun y => mask m n s y * counts N p q w y) x
    (weights a b) S _ hε hM hB h1
  have he : (if x ∈ output s m n then ((mask m n s x * counts N p q w x : ℝ) : ℂ) else 0) =
      ((mask m n s x * counts N p q w x : ℝ) : ℂ) := by
    split
    · rfl
    · rename_i hx
      have h0 : mask m n s x = 0 := by
        apply outside hm
        intro v hv
        exact fun he => hx (grow_mono (Nat.le_add_right _ n) (reverse_grow he hv))
      simp [h0]
  rw [he] at h
  apply h
  intro t ht
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (m:ℝ)^n), mul_comm]
  exact frequency_bound p q w s S (character_add C t) (character_unit C t)
    hS ht hm hL ha hb hy

/-- On the original cells, the reconstruction target is the unmasked count. -/
theorem reconstruction (C : Chart) (p q w : ι → ℝ) (s : Finset Point)
    (hS : 0 ≤ S) (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y)
    (hM : AEStronglyMeasurable M) (hB : ∀ t, ‖M t‖ ≤ B)
    (h1 : ∀ t, S * ‖symbol (character C t) (weights a b)‖ ≤ 1 → M t = 1)
    (x : Point) (hx : x ∈ s) :
    ‖restore C M (output s m n) (fun y => mask m n s y * counts N p q w y) x -
       (counts N p q w x : ℂ)‖ ≤
    (B+1) * ((S/m)^n * (constant n L (2^n) * (2*(n:ℝ)+1)^3 *
      ∑ y ∈ input s m n, |counts N p q w y|)) := by
  have h := reconstruction_all C p q w s hS hm hL ha hb hy hM hB h1 x
  rw [mask_one hm s hx n, one_mul] at h
  exact h

/-! Identification of the two frequency coordinate systems. -/

def turns (u : Fin 3 → ℝ) : Torus := fun i => u i

theorem monomial_turns (u : Fin 3 → ℝ) (y : Index) :
    mFourier y (turns u) = Complex.exp (2 * (Real.pi:ℂ) * Complex.I *
      ((y 0:ℂ)*u 0 + (y 1:ℂ)*u 1 + (y 2:ℂ)*u 2)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three, turns,
    fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

theorem character_standard (u : Fin 3 → ℝ) (y : Point) :
    character standard (turns u) y = Complex.exp (2 * (Real.pi:ℂ) * Complex.I *
      ((y.1:ℂ)*u 0 + (y.2.1:ℂ)*u 1 + (y.2.2:ℂ)*u 2)) := by
  rw [character, monomial_turns]
  have hz : mFourier (plain y) standard.origin = 1 := by
    simp [mFourier, standard]
  rw [hz, mul_one]
  rfl

/-- For T,w,z measured in turns, the constant half-turns in x,y contribute
    (i+j)/2. This is the displacement version of the phase in §4. -/
theorem character_centered (u : Fin 3 → ℝ) (y : Point) :
    character centered (turns u) y = Complex.exp (2 * (Real.pi:ℂ) * Complex.I *
      (2*(y.1:ℂ)*u 0 + (2*y.2.1-2*y.2.2-2*y.1)*u 1 +
       (2*y.2.1+2*y.2.2)*u 2 + ((y.2.1:ℂ)+y.2.2)/2)) := by
  have hor : centered.origin = turns ![0,1/2,1/2] := by
    funext i
    fin_cases i <;> simp [turns, centered]
  rw [character, hor, monomial_turns, monomial_turns, ← Complex.exp_add]
  congr 1
  simp [centered, centeredIndex, plain]
  ring

theorem symbol_formula (C : Chart) (t : Torus) (a b : ℝ) :
    symbol (character C t) (weights a b) =
      1 - (a:ℂ) + a * character C t (0,1,0) -
      character C t (-1,0,0) * (1 - (b:ℂ) + b * character C t (0,0,1)) := by
  have zero : character C t (0,0,0) = 1 := by
    simp [show ((0,0,0):Point) = 0 from rfl, character, mFourier_zero]
  have add : character C t (-1,0,1) =
      character C t (-1,0,0) * character C t (0,0,1) := by
    rw [← character_add]
    rfl
  simp only [symbol, Fintype.sum_prod_type, Fintype.sum_bool, weights, step, zero, add]
  push_cast
  ring

/-- The original deletion symbol, at t,x,y in turns. -/
theorem symbol_standard (u : Fin 3 → ℝ) (a b : ℝ) :
    symbol (character standard (turns u)) (weights a b) =
      1 - (a:ℂ) + a * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * u 1) -
      Complex.exp (-(2 * (Real.pi:ℂ) * Complex.I * u 0)) *
      (1 - (b:ℂ) + b * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * u 2)) := by
  simp [symbol_formula, character_standard]

/-- The power on each frequency band can be moved exactly to the input
    array. This also applies to the two consecutive powers in §4.4. -/
theorem move_power (C : Chart) (M : Torus → ℂ) (s : Finset Point) (g : Arr)
    (w : Dir → ℝ) (hm : 0 < m) {j : ℕ} (hj : j ≤ n) (x : Point) :
    restore C (fun t => M t * symbol (character C t) w ^ j) (output s m n)
      (fun y => mask m n s y * g y) x =
    restore C M (output s m n) (power w j (fun y => mask m n s y * g y)) x := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change M t * symbol (character C t) w ^ j * _ = M t * (_ * _)
  rw [transform_power (character_add C t) hm g w hj]
  ring

/-- The physical kernel test (3), for an arbitrary nonnegative policy
    weight. E is any uniform reconstruction error on the target set s. -/
theorem kernel_test (C : Chart) (s t : Finset Point) (g F h : Arr)
    (hM : Integrable M) (hh : ∀ x ∈ s, 0 ≤ h x)
    (E : ℝ) (he : ∀ x ∈ s, ‖restore C M t F x - (g x : ℂ)‖ ≤ E) :
    ∑ x ∈ s, h x * |g x| ≤ (∑ x ∈ s, h x) * E +
      ∑ y ∈ t, |F y| * ∑ x ∈ s, h x * ‖kernel C M (x-y)‖ := by
  have one (x : Point) (hx : x ∈ s) :
      |g x| ≤ E + ∑ y ∈ t, ‖kernel C M (x-y)‖ * |F y| := by
    have h1 : ‖(g x : ℂ) - restore C M t F x‖ ≤ E := by
      rw [norm_sub_rev]
      exact he x hx
    have h2 : ‖restore C M t F x‖ ≤ ∑ y ∈ t, ‖kernel C M (x-y)‖ * |F y| := by
      rw [convolution C t F x hM]
      apply (norm_sum_le _ _).trans
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
    have h3 := (norm_add_le ((g x : ℂ) - restore C M t F x) (restore C M t F x)).trans
      (add_le_add h1 h2)
    simpa only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] using h3
  apply (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (one x hx) (hh x hx)).trans
  simp only [mul_add, mul_sum, sum_mul, sum_add_distrib]
  rw [sum_comm (s := t) (t := s)]
  exact le_of_eq (by
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring)


/-- Kernel test with the explicit error supplied by signed-count localization.
    The two spatial sums have finite support without any limiting argument. -/
theorem localized_kernel_test (C : Chart) (p q w : ι → ℝ) (s : Finset Point)
    (hS : 0 ≤ S) (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y)
    (hM : AEStronglyMeasurable M) (hB : ∀ t, ‖M t‖ ≤ B)
    (h1 : ∀ t, S * ‖symbol (character C t) (weights a b)‖ ≤ 1 → M t = 1)
    (h : Arr) (hh : ∀ x ∈ s, 0 ≤ h x) :
    ∑ x ∈ s, h x * |counts N p q w x| ≤
      (∑ x ∈ s, h x) * ((B+1) * ((S/m)^n * (constant n L (2^n) * (2*(n:ℝ)+1)^3 *
        ∑ y ∈ input s m n, |counts N p q w y|))) +
      ∑ y ∈ output s m n, |mask m n s y * counts N p q w y| *
        ∑ x ∈ s, h x * ‖kernel C M (x-y)‖ := by
  have hi : Integrable M :=
    (integrable_const B).mono' hM (Filter.Eventually.of_forall hB)
  exact kernel_test C s (output s m n) (counts N p q w)
    (fun y => mask m n s y * counts N p q w y) h hi hh _
    (reconstruction C p q w s hS hm hL ha hb hy hM hB h1)

end Reconstruction

