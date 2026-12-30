import Longitudinal

/-! Phase sizes for the normalized critical arcs in §4.5 of SharpUpper.md.
Normalizing the sine by τ keeps denominators bounded away from zero,
even when the chart approaches a trigonometric endpoint. -/
noncomputable section
namespace PhaseBounds
open Longitudinal Real

def slope (τ l μ X Y d x : ℝ) : ℝ :=
  2*τ*d + τ*(X*l/(cos (τ*x)^2 + l^2*sin (τ*x)^2) +
    Y*μ/(sin (τ*x)^2 + μ^2*cos (τ*x)^2))

def bend (τ l μ X Y x : ℝ) : ℝ :=
  2*τ^2*sin (τ*x)*cos (τ*x)*
    (X*l*(1-l^2)/(cos (τ*x)^2 + l^2*sin (τ*x)^2)^2 -
      Y*μ*(1-μ^2)/(sin (τ*x)^2 + μ^2*cos (τ*x)^2)^2)

variable {a b H τ l μ X Y d M A W : ℝ}

/-- The ordinary second order longitudinal Jet for a real-valued function,
with the codomain coerced to ℂ as required in Longitudinal. -/
def Bound (a b C : ℝ) (f : ℝ → ℝ) : Prop :=
  Jet false a b C 2 (fun x => (f x : ℂ))

private theorem scaleJet {F : ℝ → ℂ} {B C : ℝ} {n : ℕ}
    (h : Jet false a b B n F) {z : ℂ} (hz : ‖z‖ ≤ C) :
    Jet false a b (C*B) n (fun x => z * F x) := by
  have hl : ∀ {m : ℕ} {G : ℝ → ℂ}, Jet false a b B m G →
      Level false a b (C*B) (fun x => z * G x) := by
    intro m G hh
    refine ⟨hh.level.cont.const_mul z,?_,by simp⟩
    intro x hx
    rw [norm_mul]
    exact mul_le_mul hz (hh.level.bound x hx) (norm_nonneg _) ((norm_nonneg _).trans hz)
  induction n generalizing F with
  | zero => exact hl h
  | succ n ih =>
    obtain ⟨G,hd,hg⟩ := h.next
    exact ⟨hl h,_,fun x hx => (hd x hx).const_mul z,ih hg⟩

variable {F G : ℝ → ℝ} {B C : ℝ}

theorem Bound.scale (h : Bound a b B F) {z : ℝ} (hz : |z| ≤ C) :
    Bound a b (C*B) (fun x => z * F x) := by
  have hn : ‖(z:ℂ)‖ ≤ C := by rwa [Complex.norm_real,Real.norm_eq_abs]
  unfold Bound at *
  simp only [Complex.ofReal_mul]
  exact scaleJet h hn

theorem Bound.add (h : Bound a b B F) (t : Bound a b C G) :
    Bound a b (B+C) (fun x => F x+G x) := by
  unfold Bound at *
  simp only [Complex.ofReal_add]
  exact h.add t

theorem Bound.sub (h : Bound a b B F) (t : Bound a b C G) :
    Bound a b (B+C) (fun x => F x-G x) := by
  unfold Bound at *
  simp only [sub_eq_add_neg,Complex.ofReal_add,Complex.ofReal_neg]
  exact h.add t.neg

theorem Bound.mul (h : Bound a b B F) (t : Bound a b C G) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    Bound a b (2^2*B*C) (fun x => F x*G x) := by
  unfold Bound at *
  simp only [Complex.ofReal_mul]
  exact h.mul t hB hC

theorem Bound.sq (h : Bound a b B F) (hB : 0 ≤ B) :
    Bound a b (2^2*B*B) (fun x => (F x)^2) := by
  simpa only [pow_two] using h.mul h hB hB

theorem Bound.mono (h : Bound a b B F) (hh : B ≤ C) :
    Bound a b C F := Jet.mono h hh

/-- A second-order reciprocal estimate. Bounding the reciprocal to
first order before taking the second derivative avoids singularities. -/
private theorem invJet {f : ℝ → ℂ} (h : Jet false a b 32 2 f)
    (hl : ∀ x ∈ Set.Icc a b, 1/16 ≤ ‖f x‖) :
    Jet false a b (10^10) 2 f⁻¹ := by
  have hn (x) (hx : x ∈ Set.Icc a b) : f x ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hl x hx))
  have h₀ : Level false a b 16 f⁻¹ := by
    refine ⟨h.level.cont.inv₀ hn,?_,by simp⟩
    intro x hx
    rw [Pi.inv_apply,norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (hn x hx))]
    linarith only [hl x hx]
  obtain ⟨g,hd,hg⟩ := h.next
  have d : Diff a b f⁻¹ (-(g*f⁻¹*f⁻¹)) := by
    intro x hx
    apply ((hd x hx).inv (hn x hx)).congr_deriv
    simp only [Pi.neg_apply,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv]
    ring
  have h₁ : Jet false a b 8192 1 f⁻¹ := by
    have h₁' := ((hg.level.mul h₀ (by norm_num)).mul h₀ (by norm_num)).neg
    have h₁'' : Jet false a b 16 0 f⁻¹ := h₀
    exact ⟨(h₁''.mono (show (16:ℝ) ≤ 8192 by norm_num)).level,_,d,
      by norm_num at h₁'; exact h₁'⟩
  have g₁ := hg.mul h₁ (by norm_num) (by norm_num)
  have g₂ := (g₁.mul h₁ (by norm_num) (by norm_num)).neg
  exact ⟨(h₁.mono (by norm_num : (8192:ℝ) ≤ 10^10)).level,_,d,g₂.mono (by norm_num)⟩

theorem Bound.inv (h : Bound a b 32 F)
    (hl : ∀ x ∈ Set.Icc a b, 1/16 ≤ F x) :
    Bound a b (10^10) (fun x => (F x)⁻¹) := by
  unfold Bound at *
  simp only [Complex.ofReal_inv]
  apply invJet h
  intro x hx
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (hl x hx).trans (le_abs_self _)

private theorem realJetTwo {f g h : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h)
    (h₀ : ∀ x ∈ Set.Icc a b, |f x| ≤ 2)
    (h₁ : ∀ x, |g x| ≤ 2) (h₂ : ∀ x, |h x| ≤ 2) : Bound a b 2 f := by
  have lf {u : ℝ → ℝ} (hu : Continuous u) (he : ∀ x ∈ Set.Icc a b, |u x| ≤ 2) :
      Level false a b 2 (fun x => (u x : ℂ)) := by
    refine ⟨(Complex.continuous_ofReal.comp hu).continuousOn,?_,by simp⟩
    intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact he x hx
  have cf := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have cg := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  exact ⟨lf cf h₀,_,fun x _ => (hf x).ofReal_comp,
    lf cg (fun x _ => h₁ x),_,fun x _ => (hg x).ofReal_comp,lf hc (fun x _ => h₂ x)⟩

private theorem linearDeriv (τ x : ℝ) : HasDerivAt (fun y => τ*y) τ x := by
  simpa using (hasDerivAt_id' x).const_mul τ

private theorem unitProduct {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    x*y ≤ 1 := (mul_le_mul_of_nonneg_right hx hy).trans (by simpa using hy')

theorem sinNormalized (hτ : 0 < τ) (ht : τ ≤ 1)
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ) :
    Bound a b 2 (fun x => sin (τ*x)/τ) := by
  apply realJetTwo (g := fun x => cos (τ*x)) (h := fun x => -sin (τ*x)*τ)
  · intro x
    apply ((linearDeriv τ x).sin.div_const τ).congr_deriv
    field_simp
  · exact fun x => (linearDeriv τ x).cos
  · fun_prop
  · intro x hx
    rw [abs_of_nonneg (div_nonneg (by linarith [hs x hx] : 0 ≤ sin (τ*x)) hτ.le),
      div_le_iff₀ hτ]
    exact hs' x hx
  · exact fun x => (abs_cos_le_one _).trans (by norm_num)
  · intro x
    rw [abs_mul,abs_neg,abs_of_pos hτ]
    exact (unitProduct (abs_sin_le_one _) hτ.le ht).trans (by norm_num)

theorem cosNormalized (hτ : 0 < τ) (ht : τ ≤ 1) :
    Bound a b 2 (fun x => cos (τ*x)) := by
  apply realJetTwo (g := fun x => -sin (τ*x)*τ) (h := fun x => -(cos (τ*x)*τ)*τ)
  · exact fun x => (linearDeriv τ x).cos
  · exact fun x => (linearDeriv τ x).sin.neg.mul_const τ
  · fun_prop
  · exact fun x _ => (abs_cos_le_one _).trans (by norm_num)
  · intro x
    rw [abs_mul,abs_neg,abs_of_pos hτ]
    exact (unitProduct (abs_sin_le_one _) hτ.le ht).trans (by norm_num)
  · intro x
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos hτ]
    exact (unitProduct (unitProduct (abs_cos_le_one _) hτ.le ht) hτ.le ht).trans (by norm_num)

def leftDen (τ l x : ℝ) : ℝ :=
  cos (τ*x)^2 + (l*τ)^2 * (sin (τ*x)/τ)^2

def rightDen (τ μ x : ℝ) : ℝ :=
  (sin (τ*x)/τ)^2 + (μ/τ)^2 * cos (τ*x)^2

private theorem denJet (hf : Bound a b 2 F) (hg : Bound a b 2 G)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Bound a b 32 (fun x => F x^2 + z^2 * (G x)^2) := by
  have h : |z^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  exact ((hf.sq (by norm_num)).add ((hg.sq (by norm_num)).scale h)).mono (by norm_num)

private theorem denLower {x y z : ℝ} (h : 1/4 ≤ x) : 1/16 ≤ x^2 + z^2 * y^2 :=
  (show (1:ℝ)/16 ≤ x^2 by nlinarith).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem denBounds (hτ : 0 < τ) (ht : τ ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hm : 0 ≤ μ) (hm' : μ ≤ τ)
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x)) :
    Bound a b 32 (leftDen τ l) ∧ Bound a b 32 (rightDen τ μ) ∧
    (∀ x ∈ Set.Icc a b, 1/16 ≤ leftDen τ l x) ∧
    (∀ x ∈ Set.Icc a b, 1/16 ≤ rightDen τ μ x) := by
  have hs₀ := sinNormalized hτ ht hs hs'
  have hc₀ := cosNormalized (a := a) (b := b) hτ ht
  refine ⟨denJet hc₀ hs₀ (mul_nonneg hl hτ.le) (unitProduct hl' hτ.le ht),
    denJet hs₀ hc₀ (div_nonneg hm hτ.le) ((div_le_one hτ).mpr hm'),
    fun x hx => denLower (hc x hx), fun x hx => ?_⟩
  apply denLower
  rw [le_div_iff₀ hτ]
  linarith [hs x hx]

theorem leftIdentity (hτ : 0 < τ) (l x : ℝ) :
    leftDen τ l x = cos (τ*x)^2+l^2*sin (τ*x)^2 := by
  unfold leftDen
  rw [mul_pow,div_pow]
  field_simp

theorem rightIdentity (hτ : 0 < τ) (μ x : ℝ) :
    τ^2 * rightDen τ μ x = sin (τ*x)^2 + μ^2 * cos (τ*x)^2 := by
  unfold rightDen
  rw [div_pow,div_pow]
  field_simp

theorem slopeIdentity (hτ : 0 < τ) (l μ X Y d x : ℝ) :
    slope τ l μ X Y d x - 2*(τ*d) =
      (τ*X*l) / leftDen τ l x + (Y*μ/τ) / rightDen τ μ x := by
  rw [slope,← leftIdentity hτ,← rightIdentity hτ,div_mul_eq_div_div]
  field_simp
  ring

theorem bendIdentity (hτ : 0 < τ) (l μ X Y x : ℝ) :
    bend τ l μ X Y x =
      sin (τ*x)/τ * cos (τ*x) *
        (((τ*X*l)*(2*τ^2*(1-l^2))) * ((leftDen τ l x)⁻¹)^2 -
         ((Y*μ/τ)*(2*(1-μ^2))) * ((rightDen τ μ x)⁻¹)^2) := by
  rw [bend,← leftIdentity hτ,← rightIdentity hτ,mul_pow (τ^2) (rightDen τ μ x)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

def sizeConstant : ℝ := 10^24

theorem sizeConstantGe : 2 ≤ sizeConstant := by norm_num [sizeConstant]

theorem coefficients (hH : 0 < H) (hτ : 0 < τ) (ht : τ ≤ 1) (hl : 0 ≤ l) (hm : 0 ≤ μ)
    (h₁ : H*l*τ ≤ M) (h₂ : H*μ/τ^2 ≤ M) (hw : W = spatial H τ X Y) :
    |τ*X*l| ≤ W*M ∧ |Y*μ/τ| ≤ W*M := by
  have hx : |X|/H ≤ W := by
    rw [hw,spatial]
    linarith [show 0 ≤ |Y|/(H*τ) by positivity]
  have hy : |Y|/(H*τ) ≤ W := by
    rw [hw,spatial]
    exact le_add_of_nonneg_left (by positivity)
  have hW := (show 0 ≤ |X|/H by positivity).trans hx
  have hu : H*μ ≤ M := by
    have h' := (div_le_iff₀ (by positivity : 0 < τ^2)).mp h₂
    have hM := (show 0 ≤ H*l*τ by positivity).trans h₁
    exact h'.trans (mul_le_of_le_one_right hM (by nlinarith))
  constructor
  · apply le_trans _ (mul_le_mul hx h₁ (by positivity) hW)
    rw [abs_mul,abs_mul,abs_of_pos hτ,abs_of_nonneg hl]
    exact le_of_eq (by field_simp)
  · apply le_trans _ (mul_le_mul hy hu (by positivity) hW)
    rw [abs_div,abs_mul,abs_of_pos hτ,abs_of_nonneg hm]
    exact le_of_eq (by field_simp)

private theorem slopeBound {x y D E N : ℝ} (hx : |x| ≤ N) (hy : |y| ≤ N)
    (hd : 1/16 ≤ D) (he : 1/16 ≤ E) :
    |x/D + y/E| ≤ 32*N := by
  have hn := (abs_nonneg x).trans hx
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos (by linarith : 0 < D),abs_of_pos (by linarith : 0 < E)]
  apply (add_le_add (div_le_div₀ hn hx (by norm_num) hd)
    (div_le_div₀ hn hy (by norm_num) he)).trans
  exact le_of_eq (by ring)

private theorem coefficientBound {x t p N : ℝ} (hx : |x| ≤ N)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |x*(2*t^2*(1-p^2))| ≤ 2*N := by
  rw [abs_mul]
  have h : |2*t^2*(1-p^2)| ≤ 2 := by
    have h₁ : 0 ≤ 1-p^2 := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ 2*t^2)
      (by nlinarith : 1-p^2 ≤ 1)).trans
    nlinarith
  exact (mul_le_mul hx h (abs_nonneg _) ((abs_nonneg _).trans hx)).trans (mul_comm _ _).le

private theorem bendSize {U V N : ℝ} (hn : 0 ≤ N) (hu : |U| ≤ 2*N) (hv : |V| ≤ 2*N)
    (hs : Bound a b 2 (fun x => sin (τ*x)/τ)) (hc : Bound a b 2 (fun x => cos (τ*x)))
    (hd : Bound a b 32 F) (he : Bound a b 32 G)
    (hD : ∀ x ∈ Set.Icc a b, 1/16 ≤ F x) (hE : ∀ x ∈ Set.Icc a b, 1/16 ≤ G x) :
    Bound a b (sizeConstant*N) (fun x => sin (τ*x)/τ * cos (τ*x) *
      (U * ((F x)⁻¹)^2 - V * ((G x)⁻¹)^2)) := by
  have hl := ((hd.inv hD).sq (by norm_num)).scale hu
  have hr := ((he.inv hE).sq (by norm_num)).scale hv
  have hsc := hs.mul hc (by norm_num) (by norm_num)
  apply (hsc.mul (hl.sub hr) (by norm_num) (by positivity)).mono
  unfold sizeConstant
  linarith only [hn]

/-- Uniform first-derivative size and bounds through the fourth derivative
of the full phase for the regular critical branch. -/
theorem sizes (hH : 0 < H) (hτ : 0 < τ) (ht : τ ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hm : 0 ≤ μ) (hm' : μ ≤ τ) (h₁ : H*l*τ ≤ M) (h₂ : H*μ/τ^2 ≤ M)
    (hA : sizeConstant ≤ A) (hw : W = spatial H τ X Y)
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x)) :
    (∀ x ∈ Set.Icc a b, |slope τ l μ X Y d x - 2*(τ*d)| ≤ A*W*M) ∧
    Jet false a b (A*W*M) 2 (fun x => (bend τ l μ X Y x : ℂ)) := by
  obtain ⟨hX,hY⟩ := coefficients hH hτ ht hl hm h₁ h₂ hw
  have hn := (abs_nonneg _).trans hX
  obtain ⟨hd,he,hD,hE⟩ := denBounds hτ ht hl hl' hm hm' hs hs' hc
  have hlb : sizeConstant*(W*M) ≤ A*W*M := by
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_right hA hn
  constructor
  · intro x hx
    rw [slopeIdentity hτ]
    exact (slopeBound hX hY (hD x hx) (hE x hx)).trans
      ((mul_le_mul_of_nonneg_right (by norm_num [sizeConstant] : 32 ≤ sizeConstant) hn).trans hlb)
  · have hu := coefficientBound hX hτ.le ht hl hl'
    have hv : |(Y*μ/τ)*(2*(1-μ^2))| ≤ 2*(W*M) := by
      simpa using coefficientBound hY (le_of_lt zero_lt_one) le_rfl hm (hm'.trans ht)
    simp_rw [bendIdentity hτ]
    exact ((bendSize hn hu hv (sinNormalized hτ ht hs hs') (cosNormalized hτ ht)
      hd he hD hE).mono hlb)

end PhaseBounds
