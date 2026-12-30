import Dyadic

/-!
Counting the angular scales and summing the transverse levels in §4.6 of
SharpUpper.md.  The two terms with the same increasing rate are grouped.
The third term decreases by a factor of four over two angular steps.
-/
noncomputable section
namespace AngularCount
open Finset

def tau (b : ℕ) : ℝ := 1 / 2^b

def up (H mu : ℝ) (b : ℕ) : ℝ := max 1 (H*mu) * 4^b
def down (H la : ℝ) (b : ℕ) : ℝ := H*la / 2^b
def size (H la mu : ℝ) (b : ℕ) := max (up H mu b) (down H la b)

theorem size_formula (H la mu : ℝ) (b : ℕ) :
    size H la mu b = max (max (1 / (tau b)^2) (H*la*tau b)) (H*mu/(tau b)^2) := by
  have he : ((2:ℝ)^b)^2 = 4^b := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  unfold size up down tau
  rw [max_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 4^b), one_mul, div_pow, one_pow,
    he, div_div_eq_mul_div, one_mul, div_one, div_div_eq_mul_div, div_one, ← mul_div_assoc,
    mul_one, max_right_comm]

theorem exists_power (H la mu : ℝ) (b : ℕ) : ∃ a : ℕ, size H la mu b ≤ 4^a := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (size H la mu b) (by norm_num : (1:ℝ) < 4)
  exact ⟨a,ha.le⟩

/-- The exponent of the least power of four dominating the maximum. -/
def scale (H la mu : ℝ) (b : ℕ) : ℕ := Nat.find (exists_power H la mu b)

variable {H la mu : ℝ} {a b : ℕ}

theorem scale_spec (H la mu : ℝ) (b : ℕ) :
    size H la mu b ≤ 4^(scale H la mu b) :=
  Nat.find_spec (exists_power H la mu b)

theorem scale_min (h : size H la mu b ≤ 4^a) : scale H la mu b ≤ a :=
  Nat.find_min' (exists_power H la mu b) h

theorem le_size (H la mu : ℝ) (b : ℕ) : 4^b ≤ size H la mu b :=
  (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ 4^b) (le_max_left 1 (H*mu))).trans
    (le_max_left _ _)

theorem le_scale (H la mu : ℝ) (b : ℕ) : b ≤ scale H la mu b :=
  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 4)).mp
    ((le_size H la mu b).trans (scale_spec H la mu b))

theorem band (h : scale H la mu b = a) :
    4^a / 4 < size H la mu b ∧ size H la mu b ≤ 4^a := by
  refine ⟨?_, h ▸ scale_spec H la mu b⟩
  cases a with
  | zero =>
    have h1 := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := b)).trans (le_size H la mu b)
    norm_num
    linarith
  | succ a =>
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact lt_of_not_ge (fun hs => by have := scale_min hs; omega)

/-- All angular indices in the specified band, with no truncation. -/
def angles (H la mu : ℝ) (a : ℕ) : Finset ℕ :=
  (range (a+1)).filter (fun b => scale H la mu b = a)

theorem mem_angles : b ∈ angles H la mu a ↔ scale H la mu b = a := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by have := le_scale H la mu b; omega),h⟩

theorem short {s : Finset ℕ} {k : ℕ}
    (h : ∀ i ∈ s, ∀ j ∈ s, j < i+k) : s.card ≤ k := by
  by_cases hs : s.Nonempty
  · have hsub : s ⊆ Ico (s.min' hs) (s.min' hs + k) :=
      fun j hj => mem_Ico.mpr ⟨s.min'_le j hj, h _ (s.min'_mem hs) j hj⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem up_short {s : Finset ℕ}
    (h : ∀ b ∈ s, 4^a / 4 < up H mu b ∧ up H mu b ≤ 4^a) : s.card ≤ 1 := by
  apply short
  intro i hi j hj
  by_contra! he
  have h1 : 4 * up H mu i ≤ up H mu j := by
    have hm : 0 ≤ max 1 (H*mu) := zero_le_one.trans (le_max_left _ _)
    unfold up
    rw [show (4:ℝ) * (max 1 (H*mu) * 4^i) = max 1 (H*mu) * 4^(i+1) by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) hm
  linarith [(h i hi).1,(h j hj).2]

theorem down_short {s : Finset ℕ}
    (h : ∀ b ∈ s, 4^a / 4 < down H la b ∧ down H la b ≤ 4^a) : s.card ≤ 2 := by
  apply short
  intro i hi j hj
  by_contra! he
  have hj' := (h j hj).1
  have hi' := (h i hi).2
  unfold down at hi' hj'
  rw [lt_div_iff₀ (by positivity)] at hj'
  rw [div_le_iff₀ (by positivity)] at hi'
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  have := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 4^a / 4)
  rw [pow_add] at this
  linarith

/-- At most three angular scales occur, including when a rate vanishes. -/
theorem multiplicity (H la mu : ℝ) (a : ℕ) : (angles H la mu a).card ≤ 3 := by
  let s := angles H la mu a
  let P := fun b => 4^a/4 < up H mu b
  have hl : (s.filter P).card ≤ 1 := by
    apply up_short (H := H) (mu := mu) (a := a)
    intro b hb
    obtain ⟨hm,hp⟩ := mem_filter.mp hb
    exact ⟨hp,(max_le_iff.mp (band (mem_angles.mp hm)).2).1⟩
  have hr : (s.filter (fun b => ¬P b)).card ≤ 2 := by
    apply down_short (H := H) (la := la) (a := a)
    intro b hb
    obtain ⟨hm,hp⟩ := mem_filter.mp hb
    have h := band (mem_angles.mp hm)
    exact ⟨(lt_max_iff.mp h.1).resolve_left hp,(max_le_iff.mp h.2).2⟩
  exact (card_filter_add_card_filter_not (s := s) P).symm.le.trans (Nat.add_le_add hl hr)

/-- Any finite choice of indices at scale a obeys the same bound. -/
theorem card_le {s : Finset ℕ} (hs : ∀ b ∈ s, scale H la mu b = a) : s.card ≤ 3 :=
  (card_le_card (show s ⊆ angles H la mu a from fun b hb =>
    mem_angles.mpr (hs b hb))).trans (multiplicity H la mu a)

variable {ι : Type*}

/-- Sum by source cell, with fixed parameters for that cell. I may restrict
    the allowed angular scales to any subfamily of the full set. -/
theorem weighted (s : Finset ι) (w h u v : ι → ℝ) (a : ℕ) (I : ι → Finset ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (hI : ∀ x ∈ s, ∀ b ∈ I x, scale (h x) (u x) (v x) b = a) :
    ∑ x ∈ s, ∑ _b ∈ I x, w x ≤ 3 * ∑ x ∈ s, w x := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw x hx)
  exact_mod_cast card_le (hI x hx)

/-- The same estimate in angular-first order. -/
theorem weighted_by_angle (s : Finset ι) (w h u v : ι → ℝ) (a : ℕ) (B : Finset ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∑ b ∈ B, ∑ x ∈ s with scale (h x) (u x) (v x) b = a, w x ≤
      3 * ∑ x ∈ s, w x := by
  simp only [sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter]
  exact weighted s w h u v a _ hw (fun _ _ _ hb => (mem_filter.mp hb).2)

/-- The annular level j has radius r = 2^j. The initial plateau uses p = 0
    and every outer annulus uses p = 4. -/
def order (j : ℕ) : ℕ := if j = 0 then 0 else 4
def factor (j : ℕ) : ℝ := ((2:ℝ)^j) ^ ((5:ℝ)/2 - order j)

theorem factor_ratio (j : ℕ) :
    factor j = ((2:ℝ)^j) ^ ((5:ℝ)/2) / ((2:ℝ)^j) ^ order j := by
  rw [factor, Real.rpow_sub (by positivity : (0:ℝ) < 2^j), Real.rpow_natCast]

theorem factor_pos (j : ℕ) : 0 < factor j := by
  unfold factor
  positivity

theorem factor_le (j : ℕ) : factor j ≤ 1 / (2:ℝ)^j := by
  by_cases hj : j = 0
  · simp [hj,factor]
  · rw [factor, order, ite_eq_right hj, one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    norm_num

theorem factor_range (J : ℕ) : ∑ j ∈ range J, factor j ≤ 2 := by
  have h := Dyadic.high factor 1 (by norm_num : (0:ℝ) ≤ 1) factor_le 0 J
  simpa using h

theorem factor_sum (J : Finset ℕ) : ∑ j ∈ J, factor j ≤ 2 := by
  have hsub : J ⊆ range (J.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => (factor_pos j).le)).trans (factor_range _)

/-- For one source and one angle, an arbitrary finite collection of
    levels costs at most twice its unweighted bound. -/
theorem level_sum (J : Finset ℕ) (f : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ j ∈ J, f j ≤ factor j * A) :
    ∑ j ∈ J, f j ≤ 2*A := by
  apply (sum_le_sum hf).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (factor_sum J) ha

/-- Local count in §4.6. Both sets of indices can vary by source.
    The shell and angular bounds give a constant 6 independent of the cutoff. -/
theorem local_count (s : Finset ι) (w h u v : ι → ℝ)
    (I : ι → Finset ℕ) (J : ι → ℕ → Finset ℕ)
    (F : ι → ℕ → ℕ → ℝ) (a : ℕ) {C m : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hm : ∑ x ∈ s, w x ≤ m)
    (hI : ∀ x ∈ s, ∀ b ∈ I x, scale (h x) (u x) (v x) b = a)
    (hF : ∀ x ∈ s, ∀ b ∈ I x, ∀ j ∈ J x b,
      F x b j ≤ C * factor j * w x / (2:ℝ)^a) :
    ∑ x ∈ s, ∑ b ∈ I x, ∑ j ∈ J x b, F x b j ≤ 6*C*m / 2^a := by
  have h0 : 0 ≤ 2*C / 2^a := by positivity
  calc
    _ ≤ ∑ x ∈ s, ∑ _b ∈ I x, (2*C / 2^a) * w x := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro b hb
      have hw' := hw x hx
      rw [show 2*C / 2^a * w x = 2*(C*w x/2^a) by ring]
      apply level_sum _ _ (by positivity)
      intro j hj
      exact (hF x hx b hb j hj).trans (le_of_eq (by ring))
    _ ≤ 3 * ∑ x ∈ s, (2*C / 2^a) * w x :=
      weighted s _ h u v a I (fun x hx => mul_nonneg h0 (hw x hx)) hI
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := mul_le_mul_of_nonneg_left hm h0
      exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)).trans (le_of_eq (by ring))

/-- Companion global count when the aggregated angular cost retains
    the extra oscillatory factor 1/(τ √M) = 2^b / 2^a. -/
theorem global_count (a : ℕ) (J : ℕ → Finset ℕ) (F : ℕ → ℕ → ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ b ≤ a, ∀ j ∈ J b, F b j ≤ factor j * (A * 2^b / 2^a)) :
    ∑ b ∈ range (a+1), ∑ j ∈ J b, F b j ≤ 4*A := by
  rw [show 4*A = 2*(2*A) by ring]
  apply Dyadic.angular _ _ (by positivity)
  intro b hb
  rw [show 2*A * 2^b / 2^a = 2 * (A * 2^b / 2^a) by ring]
  exact level_sum _ _ (by positivity) (hF b hb)

/-- Membership in the exact factor-four band, with the lower endpoint open. -/
theorem band_iff : scale H la mu b = a ↔
    4^a / 4 < size H la mu b ∧ size H la mu b ≤ 4^a := by
  refine ⟨band, fun h => le_antisymm (scale_min h.2) ?_⟩
  by_contra! hl
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (show scale H la mu b + 1 ≤ a from hl)
  rw [pow_succ] at he
  linarith [h.1, scale_spec H la mu b]

/-- Three is sharp for the angular index problem. -/
theorem sharp : (angles 32 (1/2) 0 2).card = 3 := by
  have h : range 3 ⊆ angles 32 (1/2) 0 2 := by
    intro b hb
    rw [mem_angles, band_iff]
    have := mem_range.mp hb
    have he : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases he with rfl|rfl|rfl <;> norm_num [size, up, down, max_def]
  exact le_antisymm (multiplicity _ _ _ _) (by simpa using card_le_card h)


theorem sqrt_scale (a : ℕ) : Real.sqrt ((4:ℝ)^a) = 2^a := by
  rw [show (4:ℝ)^a = ((2:ℝ)^a)^2 by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num]
  exact Real.sqrt_sq (by positivity)

theorem angular_gain (a b : ℕ) :
    1 / (tau b * Real.sqrt ((4:ℝ)^a)) = 2^b / (2:ℝ)^a := by
  rw [sqrt_scale, tau]
  field_simp

end AngularCount

