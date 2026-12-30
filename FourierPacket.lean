import PacketAnalytic

noncomputable section
namespace PacketAnalytic
open Complex Realize MeasureTheory

/-! A finite quadrature for the oscillatory estimate.

Use four independent uniform lattice offsets in the first coordinate and two in
the second. Each averaging step gives an inverse frequency on a smaller complex
bidisk. This avoids mixed derivatives and gives an exact finite packet.
-/
namespace Quadrature

abbrev Amp := ℂ → ℂ → ℂ

def Regular (R C : ℝ) (f : Amp) : Prop :=
  ∀ x y, ‖x‖ < R → ‖y‖ < R → ‖f x y‖ ≤ C ∧
    DifferentiableAt ℂ (fun z => f z y) x ∧ DifferentiableAt ℂ (f x) y

variable {M : ℕ} {R C ξ η : ℝ} {f : Amp}

private lemma cauchy_lip {g : ℂ → ℂ}
    (h : ∀ z, ‖z‖ < R → ‖g z‖ ≤ C ∧ DifferentiableAt ℂ g z)
    {x y : ℂ} (hx : ‖x‖ < R-1/8) (hy : ‖y‖ < R-1/8) :
    ‖g x-g y‖ ≤ 8*C*‖x-y‖ := by
  have sub {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) (R-1/8))
      {t : ℂ} (ht : t ∈ Metric.closedBall z (1/8)) : ‖t‖ < R := by
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [Metric.mem_ball, dist_zero_right] at hz
    linarith only [hz, ht, norm_sub_norm_le t z]
  have bd (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (R-1/8)) :
      ‖deriv g z‖ ≤ 8*C := by
    rw [show 8*C = C/(1/8) by ring]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (DifferentiableOn.diffContOnCl ?_) ?_
    · rw [closure_ball _ (by norm_num)]
      exact fun t ht => (h t (sub hz ht)).2.differentiableWithinAt
    · exact fun t ht => (h t (sub hz (Metric.sphere_subset_closedBall ht))).1
  refine Convex.norm_image_sub_le_of_norm_deriv_le ?_ bd (convex_ball _ _)
    (by simpa [Metric.mem_ball] using hy) (by simpa [Metric.mem_ball] using hx)
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (h z (by linarith)).2

def offset (M j : ℕ) : ℂ := ((j:ℝ)/(16*M) : ℝ)
def base (M : ℕ) (ξ : ℝ) := cexp (((ξ/(16*M):ℝ):ℂ)*I)
def smooth (M : ℕ) (ξ : ℝ) (f : Amp) : Amp :=
  fun x y => (((M:ℝ)⁻¹:ℝ):ℂ) *
    ∑ j ∈ Finset.range M, base M ξ ^ j * f (x+offset M j) y

private lemma offset_le (hm : 0 < M) {j : ℕ} (hj : j ≤ M) : ‖offset M j‖ ≤ 1/16 := by
  rw [offset, Complex.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [show (j:ℝ) ≤ M by exact_mod_cast hj]

private lemma base_le (hm : 0 < M) (hξ : |ξ| ≤ M) :
    |ξ| ≤ 32*(M:ℝ)*‖base M ξ-1‖ := by
  let z := (((ξ/(16*M):ℝ):ℂ)*I)
  have hz : ‖z‖ = |ξ| / (16*M) := by
    rw [show z = _ from rfl, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*M)]
  have hl : ‖z‖ ≤ 1/2 := by
    rw [hz, div_le_iff₀ (by positivity)]
    linarith only [hξ, abs_nonneg ξ]
  have h := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by linarith)
  have hv : ‖z‖ ≤ 2*‖cexp z-1‖ := by
    rw [norm_sub_rev] at h
    linarith only [norm_sub_norm_le z (cexp z-1), h,
      mul_le_mul_of_nonneg_left hl (norm_nonneg z)]
  rw [hz, div_le_iff₀ (by positivity)] at hv
  change |ξ| ≤ 32*(M:ℝ)*‖cexp z-1‖
  linarith only [hv]

private lemma telescope (b : ℂ) (g : ℕ → ℂ) (m : ℕ) :
    (b-1) * (∑ j ∈ Finset.range m, b^j * g j) =
      b^m * g m - g 0 + ∑ j ∈ Finset.range m, b^(j+1) * (g j - g (j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma sum_norm {g : ℕ → ℂ} (hs : ∀ j, j < M → ‖g j‖ ≤ C) :
    ‖∑ j ∈ Finset.range M, g j‖ ≤ (M:ℝ)*C := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j hj => hs j (Finset.mem_range.mp hj))).trans ?_
  simp

private lemma geometric_sum {g : ℕ → ℂ}
    (hm : 0 < M) (hc : 0 ≤ C) (hξ : |ξ| ≤ M)
    (hg : ∀ j, j ≤ M → ‖g j‖ ≤ C)
    (hd : ∀ j, j < M → ‖g j-g (j+1)‖ ≤ C/(2*M)) :
    ‖(((M:ℝ)⁻¹:ℝ):ℂ) * ∑ j ∈ Finset.range M, base M ξ ^ j * g j‖ ≤
      97*C / (1+|ξ|) := by
  let b := base M ξ
  let S := ∑ j ∈ Finset.range M, b^j * g j
  have hb : ‖b‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hS : ‖S‖ ≤ M*C := by
    apply sum_norm
    intro j hj
    rw [norm_mul, norm_pow, hb, one_pow, one_mul]
    exact hg j hj.le
  have hD : ‖(b-1)*S‖ ≤ 3*C := by
    unfold S
    rw [telescope]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) (sum_norm (C:=C/(2*M)) ?_)).trans ?_
    · intro j hj
      rw [norm_mul, norm_pow, hb, one_pow, one_mul]
      exact hd j hj
    rw [norm_mul, norm_pow, hb, one_pow, one_mul, show (M:ℝ)*(C/(2*M)) = C/2 by field_simp]
    linarith only [hg M le_rfl,hg 0 (Nat.zero_le _),hc]
  rw [norm_mul] at hD
  have h' : |ξ| * ‖S‖ ≤ 96*(M:ℝ)*C := by
    have hb' : |ξ| ≤ 32*(M:ℝ)*‖b-1‖ := base_le hm hξ
    linarith only [mul_le_mul_of_nonneg_right hb' (norm_nonneg S),
      mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) M)]
  change ‖(((M:ℝ)⁻¹:ℝ):ℂ)*S‖ ≤ _
  rw [norm_mul, Complex.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity),
    mul_assoc, inv_mul_le_iff₀ (by positivity)]
  linarith only [hS, h']

private lemma shift_lt (hm : 0 < M) {x : ℂ} (hx : ‖x‖ < R-1/4) {j : ℕ} (hj : j ≤ M) :
    ‖x+offset M j‖ < R-1/8 := by
  linarith only [hx, norm_add_le x (offset M j), offset_le hm hj]

lemma Regular.smooth (hf : Regular R C f) (hm : 0 < M) (hc : 0 ≤ C) (hξ : |ξ| ≤ M) :
    Regular (R-1/4) (97*C/(1+|ξ|)) (smooth M ξ f) := by
  intro x y hx hy
  have hs (j : ℕ) (hj : j ≤ M) := hf (x+offset M j) y
    (by linarith only [shift_lt hm hx hj]) (by linarith only [hy])
  refine ⟨?_,?_,?_⟩
  · refine geometric_sum (g:=fun j => f (x+offset M j) y) hm hc hξ
      (fun j hj => (hs j hj).1) ?_
    intro j hj
    have h := cauchy_lip (g:=fun z => f z y)
      (fun z hz => ⟨(hf z y hz (by linarith only [hy])).1,
        (hf z y hz (by linarith only [hy])).2.1⟩)
      (shift_lt hm hx hj.le) (shift_lt hm hx hj)
    have hd : x+offset M j - (x+offset M (j+1)) = -(((1/(16*M):ℝ):ℂ)) := by
      unfold offset
      push_cast
      ring
    rw [hd, norm_neg, Complex.norm_of_nonneg (by positivity)] at h
    exact h.trans (by right; ring)
  · unfold Quadrature.smooth
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j hj
    apply DifferentiableAt.const_mul
    exact (hs j (Finset.mem_range.mp hj).le).2.1.comp (f:=fun z => z+offset M j) x
      (by fun_prop)
  · unfold Quadrature.smooth
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j hj
    apply DifferentiableAt.const_mul
    exact (hs j (Finset.mem_range.mp hj).le).2.2

def twice (M : ℕ) (ξ : ℝ) (f : Amp) : Amp := smooth M ξ (smooth M ξ f)
def turn (f : Amp) : Amp := fun x y => f y x
def average (M : ℕ) (f : Amp) : ℂ :=
  twice M 0 (twice M 0 (turn (twice M 0 (turn f)))) 0 0

def wave (ξ η : ℝ) (f : Amp) : Amp :=
  fun x y => cexp ((ξ*x+η*y)*I) * f x y

private lemma turn_wave : turn (wave ξ η f) = wave η ξ (turn f) := by
  funext x y
  unfold turn wave
  rw [add_comm]

private lemma smooth_wave : smooth M 0 (wave ξ η f) = wave ξ η (smooth M ξ f) := by
  funext x y
  unfold smooth wave
  rw [mul_left_comm (cexp _), Finset.mul_sum (a:=cexp _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show base M 0 = 1 by simp [base], one_pow, one_mul, ← mul_assoc]
  unfold base
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  unfold offset
  push_cast
  ring

private lemma twice_wave : twice M 0 (wave ξ η f) = wave ξ η (twice M ξ f) := by
  rw [twice, smooth_wave, smooth_wave, twice]

private lemma Regular.turn (hf : Regular R C f) : Regular R C (turn f) := by
  intro x y hx hy
  obtain ⟨ht,hu,hv⟩ := hf y x hy hx
  exact ⟨ht,hv,hu⟩

private lemma Regular.twice (hf : Regular R C f) (hm : 0 < M) (hc : 0 ≤ C) (hξ : |ξ| ≤ M) :
    Regular (R-1/2) (97^2*C/(1+|ξ|)^2) (twice M ξ f) := by
  have h := (hf.smooth hm hc hξ).smooth hm (by positivity) hξ
  rw [show R-1/2 = R-1/4-1/4 by ring,
    show 97^2*C/(1+|ξ|)^2 = 97*(97*C/(1+|ξ|))/(1+|ξ|) by field_simp]
  exact h

/-- Decay for one fixed six-fold averaging rule on the entire frequency square. -/
theorem oscillatory (hf : Regular 2 C f) (hm : 0 < M) (hc : 0 ≤ C)
    (hξ : |ξ| ≤ M) (hη : |η| ≤ M) :
    ‖average M (wave ξ η f)‖ ≤ 97^6*C/((1+|ξ|)^4*(1+|η|)^2) := by
  rw [average, turn_wave, twice_wave, turn_wave, twice_wave, twice_wave, wave]
  simp only [mul_zero, zero_mul, add_zero, Complex.exp_zero, one_mul]
  have h₁ := (hf.turn.twice hm hc hη).turn
  have h₂ := h₁.twice hm (by positivity) hξ
  have h₃ := h₂.twice hm (by positivity) hξ
  refine (h₃ 0 0 (by norm_num) (by norm_num)).1.trans ?_
  right
  field_simp

private def mean {X : Type*} [Fintype X] (g : X → ℂ) : ℂ :=
  (((Fintype.card X:ℝ)⁻¹:ℝ):ℂ) * ∑ x, g x

private lemma mean_prod {X Y : Type*} [Fintype X] [Fintype Y] (g : X × Y → ℂ) :
    mean g = mean (fun x => mean (fun y => g (x,y))) := by
  unfold mean
  rw [Fintype.card_prod, Fintype.sum_prod_type, ← Finset.mul_sum]
  push_cast
  ring

private lemma smooth_mean {x y : ℂ} :
    smooth M 0 f x y = mean (fun j : Fin M => f (x+offset M j) y) := by
  unfold smooth mean
  rw [Fin.sum_univ_eq_sum_range (fun j => f (x+offset M j) y), Fintype.card_fin]
  simp [base]

abbrev Cube (M : ℕ) := Fin M × Fin M × Fin M × Fin M × Fin M × Fin M

theorem measurable_cube (M : ℕ) : OpensMeasurableSpace (Cube M) :=
  ⟨fun s _ => (Set.toFinite s).measurableSet⟩

def law (M : ℕ) : Measure (Cube M) :=
  (Fintype.card (Cube M) : ENNReal)⁻¹ • Measure.count

lemma probability (hm : 0 < M) : IsProbabilityMeasure (law M) := by
  have : 0 < Fintype.card (Cube M) := by
    simp only [Cube, Fintype.card_prod, Fintype.card_fin]
    positivity
  rw [isProbabilityMeasure_iff, law, smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, smul_eq_mul]
  simpa using ENNReal.inv_mul_cancel (a:=(Fintype.card (Cube M) : ENNReal))
    (by positivity) (ENNReal.natCast_ne_top _)

def argX (s : Cube M) : ℂ := offset M s.1 + offset M s.2.1 +
    offset M s.2.2.1 + offset M s.2.2.2.1
def argY (s : Cube M) : ℂ := offset M s.2.2.2.2.1 + offset M s.2.2.2.2.2

private lemma average_eq (f : Amp) :
    (∫ s, (f (argX s) (argY s)).re ∂law M) = (average M f).re := by
  have h : mean (fun s : Cube M => f (argX s) (argY s)) = average M f := by
    simp only [Cube, mean_prod, average, twice, turn, smooth_mean, argX, argY, zero_add]
  rw [← h, mean, Complex.re_ofReal_mul, Complex.re_sum, law, integral_smul_measure,
    integral_count, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma small_args (s : Cube M) : ‖argX s‖ ≤ 2 ∧ ‖argY s‖ ≤ 2 := by
  have bound (j : Fin M) := offset_le (lt_of_le_of_lt (Nat.zero_le _) j.isLt) j.isLt.le
  unfold argX argY
  constructor
  · refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (bound _)).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) (bound _)) le_rfl).trans ?_
    linarith only [bound s.1, bound s.2.1]
  · refine (norm_add_le _ _).trans ?_
    linarith only [bound s.2.2.2.2.1, bound s.2.2.2.2.2]

variable {a ε ρ : ℝ}

def low (ε ρ : ℝ) (y : ℂ) := ((ε*ρ^5:ℝ):ℂ)*y*I
def high (ε ρ : ℝ) (x : ℂ) := ((ε*ρ^3:ℝ):ℂ)*x*I

private lemma scaled (ha : Shape a ε ρ) {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    Window ε ρ (low ε ρ y) (high ε ρ x) := by
  have he := ha.he
  have ht := ha.ht
  constructor
  · rw [low, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity), norm_I, mul_one]
    linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ ε*ρ^5 by positivity)]
  · rw [high, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity), norm_I, mul_one]
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ ε*ρ^3 by positivity)]

def Rmap (M : ℕ) (ε ρ : ℝ) (s : Cube M) := low ε ρ (argY s)
def Vmap (M : ℕ) (ε ρ : ℝ) (s : Cube M) := high ε ρ (argX s)

theorem window (ha : Shape a ε ρ) (s : Cube M) :
    Window ε ρ (Rmap M ε ρ s) (Vmap M ε ρ s) := scaled ha (small_args s).1 (small_args s).2

private def amplitude (a ε ρ X : ℝ) : Amp :=
  fun x y => cexp (err a ε ρ (low ε ρ y) (high ε ρ x) * (X:ℂ))

private lemma amplitude_reg (ha : Shape a ε ρ) (X : ℝ) :
    Regular 2 (Real.exp (ρ^7*|X|)) (amplitude a ε ρ X) := by
  intro x y hx hy
  have bx : x ∈ Metric.ball (0:ℂ) 2 := by simpa [Metric.mem_ball] using hx
  have by' : y ∈ Metric.ball (0:ℂ) 2 := by simpa [Metric.mem_ball] using hy
  have curve {r v : ℂ → ℂ}
      (hp : ∀ z ∈ Metric.ball (0:ℂ) 2, Window ε ρ (r z) (v z))
      (hr : DifferentiableOn ℂ r (Metric.ball 0 2))
      (hv : DifferentiableOn ℂ v (Metric.ball 0 2)) :
      DifferentiableOn ℂ (fun z => cexp (err a ε ρ (r z) (v z) * (X:ℂ)))
        (Metric.ball 0 2) :=
    ((holomorphic_root Metric.isOpen_ball (fun z hz => domain ha (hp z hz)) hr hv).mul
      (differentiableOn_const _)).cexp
  refine ⟨?_,?_,?_⟩
  · rw [amplitude, Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((err_bound ha (scaled ha hx.le hy.le)).trans ?_)
      (abs_nonneg _)
    have ht := ha.ht
    have h₁ := pow_le_pow_left₀ ha.he ha.he' 2
    exact mul_le_of_le_one_left (by positivity) (by linarith only [h₁])
  · have h := curve (r:=fun _ => low ε ρ y) (v:=high ε ρ)
      (fun z hz => scaled ha (by simpa using (le_of_lt (Metric.mem_ball.mp hz))) hy.le)
      (differentiableOn_const _) (by unfold high; fun_prop)
    exact h.differentiableAt (Metric.isOpen_ball.mem_nhds bx)
  · have h := curve (r:=low ε ρ) (v:=fun _ => high ε ρ x)
      (fun z hz => scaled ha hx.le (by simpa using (le_of_lt (Metric.mem_ball.mp hz))))
      (by unfold low; fun_prop) (differentiableOn_const _)
    exact h.differentiableAt (Metric.isOpen_ball.mem_nhds by')

private lemma identify (a ε ρ : ℝ) (M t i l j m : ℕ) :
    signal (law M) a ε ρ t i l j m (Rmap M ε ρ) (Vmap M ε ρ) =
      (average M (wave (ε*ρ^3*drift a t i l j m) (ε*ρ^5*tot a i l j m)
        (amplitude a ε ρ (diff a i l j m)))).re := by
  rw [← average_eq, signal]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  apply congrArg Complex.re
  unfold wave amplitude Rmap Vmap phase
  rw [← Complex.exp_add]
  congr 1
  unfold high low
  push_cast
  ring

private lemma absorb {D U E : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (ht : 0 < ρ) (hE : 0 ≤ E) :
    97^6*E/((1+|ε*ρ^3*D|)^4*(1+|ε*ρ^5*U|)^2) ≤
    (97/ε)^6 * E * (1/(1+ρ^3*|D|)^4) * (1/(1+ρ^5*|U|)^2) := by
  have h₁ : ε*(1+ρ^3*|D|) ≤ 1+|ε*ρ^3*D| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε*ρ^3)]
    linarith only [he']
  have h₂ : ε*(1+ρ^5*|U|) ≤ 1+|ε*ρ^5*U| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε*ρ^5)]
    linarith only [he']
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 4)
      (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity) (by positivity))).trans ?_
  right
  field_simp

theorem signal_le_of_mesh (ha : Shape a ε ρ) (he : 0 < ε) (hm : 0 < M)
    {t i l j m : ℕ} (hξ : |ε*ρ^3*drift a t i l j m| ≤ M)
    (hη : |ε*ρ^5*tot a i l j m| ≤ M) :
    |signal (law M) a ε ρ t i l j m (Rmap M ε ρ) (Vmap M ε ρ)| ≤
      (97/ε)^6 * Real.exp (ρ^7*|diff a i l j m|) *
        (1/(1+ρ^3*|drift a t i l j m|)^4) * (1/(1+ρ^5*|tot a i l j m|)^2) := by
  rw [identify]
  exact (Complex.abs_re_le_norm _).trans
    ((oscillatory (amplitude_reg ha _) hm (by positivity) hξ hη).trans
      (absorb he (by linarith only [ha.he']) ha.ht (by positivity)))

/-- One mesh works for all parameters and schedules at a given horizon. -/
def mesh (n : ℕ) : ℕ := 4*n+1

lemma mesh_pos (n : ℕ) : 0 < mesh n := Nat.succ_pos _

theorem signal_le (ha : Shape a ε ρ) (he : 0 < ε)
    {n t i l j m : ℕ} (ht : t ≤ n) (hn : (i+l)+(j+m) = n) :
    |signal (law (mesh n)) a ε ρ t i l j m (Rmap (mesh n) ε ρ) (Vmap (mesh n) ε ρ)| ≤
      (97/ε)^6 * Real.exp (ρ^7*|diff a i l j m|) *
        (1/(1+ρ^3*|drift a t i l j m|)^4) * (1/(1+ρ^5*|tot a i l j m|)^2) := by
  have hu : (t:ℝ) ≤ n := by exact_mod_cast ht
  have h : (i:ℝ)+l+(j+m) = n := by exact_mod_cast hn
  have hρ := ha.ht
  have hρ' : ρ ≤ 1 := by linarith only [ha.ht']
  have he' : ε ≤ 1 := by linarith only [ha.he']
  have ha₀ : 0 ≤ a := by linarith only [ha.bias.1]
  have ha₁ : a ≤ 1 := by linarith only [ha.bias.2]
  have hd : 0 < gap a := ha.ht.trans_le ha.hl
  have hct : 0 ≤ ct a := by unfold ct; positivity
  have h₁ : ε*ρ^3*ct a ≤ 1 := by
    rw [ct, ← mul_div_assoc, div_le_iff₀ hd, one_mul]
    refine le_trans ?_ ha.hl
    calc
      _ ≤ (1*ρ^3)*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right he' (by positivity))
          (by linarith only [ha.bias.2]) (by positivity) (by positivity)
      _ ≤ ρ := by
        rw [mul_one, one_mul, pow_succ]
        exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hρ.le hρ')
  have h₂ (k : ℕ) : ε*ρ^k ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) he').trans (pow_le_one₀ hρ.le hρ')
  have h₃ {v x : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hx : |x| ≤ n) : |v*x| ≤ n := by
    rw [abs_mul, abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv').trans hx
  have hΔ : |(i:ℝ)+l-t| ≤ n := by
    apply abs_le.mpr
    constructor <;> linarith
  have hX : |(i:ℝ)-j| ≤ n := by
    apply abs_le.mpr
    constructor <;> linarith
  have hY : |2*(t:ℝ)-n| ≤ n := by
    apply abs_le.mpr
    constructor <;> linarith
  apply signal_le_of_mesh ha he (mesh_pos n)
  · rw [drift, h, show ct a*((i:ℝ)+l-t)+i-j-a*(2*t-n) =
        ct a*((i:ℝ)+l-t)+((i:ℝ)-j)-a*(2*t-n) by ring, mul_sub, mul_add, ← mul_assoc]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (h₃ (by positivity) h₁ hΔ) (h₃ (by positivity) (h₂ 3) hX))
      (h₃ (by positivity) (h₂ 3) (h₃ ha₀ ha₁ hY))).trans ?_
    unfold mesh
    push_cast
    linarith
  · rw [tot, h]
    have hU : |(i:ℝ)+j-a*n| ≤ n := by
      apply abs_le.mpr
      have hn₁ := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) ha₁
      have hn₂ : 0 ≤ a*n := by positivity
      constructor <;> linarith
    refine (h₃ (by positivity) (h₂ 5) hU).trans ?_
    unfold mesh
    push_cast
    linarith

/-- The selected table for the target split t at horizon n. -/
def table (n t : ℕ) (a ε ρ : ℝ) : Table :=
  packet (law (mesh n)) a ε ρ t (n-t) (Rmap (mesh n) ε ρ) (Vmap (mesh n) ε ρ)

theorem table_coherent (ha : Shape a ε ρ) (n t : ℕ) :
    Coherent n (table n t a ε ρ) := by
  let := measurable_cube (mesh n)
  let := probability (mesh_pos n)
  exact coherent (law (mesh n)) ha (window ha) continuous_of_discreteTopology
    continuous_of_discreteTopology _ _ _

theorem table_good (ha : Shape a ε ρ) {n t i l j m : ℕ}
    (ht : t ≤ n) (hn : (i+l)+(j+m) = n) (hg : Good a ρ t i l j m) :
    9/10 * (a^(i+j)*(1-a)^(l+m)) ≤ |table n t a ε ρ i l j m| := by
  let := measurable_cube (mesh n)
  let := probability (mesh_pos n)
  exact packet_good (law (mesh n)) ha (window ha) continuous_of_discreteTopology
    continuous_of_discreteTopology (hn.trans (Nat.add_sub_of_le ht).symm) hg

theorem table_eq (ha : Shape a ε ρ) {n t i l j m : ℕ}
    (ht : t ≤ n) (hn : (i+l)+(j+m) = n) :
    table n t a ε ρ i l j m = (-1:ℝ)^(i+j) * word a i l * word a j m *
      signal (law (mesh n)) a ε ρ t i l j m (Rmap (mesh n) ε ρ) (Vmap (mesh n) ε ρ) :=
  packet_eq (law (mesh n)) ha (window ha) (hn.trans (Nat.add_sub_of_le ht).symm)

theorem table_le (ha : Shape a ε ρ) (he : 0 < ε)
    {n t i l j m : ℕ} (ht : t ≤ n) (hn : (i+l)+(j+m) = n) :
    |table n t a ε ρ i l j m| ≤ word a i l * word a j m *
      ((97/ε)^6 * Real.exp (ρ^7*|diff a i l j m|) *
        (1/(1+ρ^3*|drift a t i l j m|)^4) * (1/(1+ρ^5*|tot a i l j m|)^2)) := by
  have ha₁ : 0 ≤ a := by linarith [ha.bias.1]
  have ha₂ : 0 ≤ 1-a := by linarith [ha.bias.2]
  have hw (i l : ℕ) : 0 ≤ word a i l := by unfold word; positivity
  rw [table_eq ha ht hn, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (hw _ _), abs_of_nonneg (hw _ _)]
  exact mul_le_mul_of_nonneg_left (signal_le ha he ht hn) (mul_nonneg (hw _ _) (hw _ _))

end Quadrature
end PacketAnalytic
