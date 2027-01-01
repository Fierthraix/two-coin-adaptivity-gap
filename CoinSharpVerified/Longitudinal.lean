import Oscillatory

/-!
Longitudinal integration by parts in the critical charts of SharpUpper.md,
§4.5. The nonstationary estimate iterates division by the full (variable)
phase derivative. This avoids losses from differentiating the nonlinear
phase in the split-frequency tail.
-/
noncomputable section
namespace Longitudinal
open MeasureTheory
open scoped Real

/-- Bounds common to every order of derivative. The Boolean indicates
vanishing endpoints for integration by parts. -/
structure Level (kill : Bool) (a b C : ℝ) (f : ℝ → ℂ) : Prop where
  cont : ContinuousOn f (Set.Icc a b)
  bound : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C
  vanish : kill = true → f a = 0 ∧ f b = 0

def Diff (a b : ℝ) (f g : ℝ → ℂ) : Prop :=
  ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x

/-- All derivatives up to order m have the displayed uniform bound. -/
def Jet (kill : Bool) (a b C : ℝ) : ℕ → (ℝ → ℂ) → Prop
  | 0, f => Level kill a b C f
  | m+1, f => Level kill a b C f ∧ ∃ g, Diff a b f g ∧ Jet kill a b C m g

variable {a b C B R : ℝ} {m : ℕ} {f g f' g' : ℝ → ℂ} {k : Bool}

theorem Jet.level (h : Jet k a b C m f) : Level k a b C f := by
  cases m with
  | zero => exact h
  | succ _ => exact h.1

theorem Jet.next (h : Jet k a b C (m+1) f) :
    ∃ f', Diff a b f f' ∧ Jet k a b C m f' := h.2

theorem Jet.lower (h : Jet k a b C (m+1) f) : Jet k a b C m f := by
  induction m generalizing f with
  | zero => exact h.level
  | succ m ih =>
    obtain ⟨F,hd,hF⟩ := h.next
    exact ⟨h.level,F,hd,ih hF⟩

theorem Jet.mono (h : Jet k a b C m f) (hl : C ≤ B) : Jet k a b B m f := by
  induction m generalizing f with
  | zero =>
    exact ⟨h.level.cont, fun x hx => (h.level.bound x hx).trans hl, h.level.vanish⟩
  | succ m ih =>
    obtain ⟨F,hd,hF⟩ := h.next
    exact ⟨⟨h.level.cont,fun x hx => (h.level.bound x hx).trans hl,h.level.vanish⟩,F,hd,ih hF⟩

theorem Level.add (h : Level k a b C f) (t : Level k a b B g) :
    Level k a b (C+B) (f+g) := by
  refine ⟨h.cont.add t.cont, ?_, ?_⟩
  · exact fun x hx => (norm_add_le _ _).trans (add_le_add (h.bound x hx) (t.bound x hx))
  · intro e
    simp only [Pi.add_apply, (h.vanish e).1, (h.vanish e).2, (t.vanish e).1, (t.vanish e).2,
      add_zero, and_self]

theorem Jet.add (h : Jet k a b C m f) (t : Jet k a b B m g) :
    Jet k a b (C+B) m (f+g) := by
  induction m generalizing f g with
  | zero => exact h.level.add t.level
  | succ m ih =>
    obtain ⟨F,hf,hF⟩ := h.next
    obtain ⟨G,hg,hG⟩ := t.next
    exact ⟨h.level.add t.level,F+G,fun x hx => (hf x hx).add (hg x hx),ih hF hG⟩

theorem Level.neg (h : Level k a b C f) : Level k a b C (-f) := by
  refine ⟨h.cont.neg,?_,?_⟩
  · intro x hx
    rw [Pi.neg_apply,norm_neg]
    exact h.bound x hx
  · intro e
    simp only [Pi.neg_apply,(h.vanish e).1,(h.vanish e).2,neg_zero,and_self]

theorem Jet.neg (h : Jet k a b C m f) : Jet k a b C m (-f) := by
  induction m generalizing f with
  | zero => exact h.level.neg
  | succ m ih =>
    obtain ⟨F,hf,hF⟩ := h.next
    exact ⟨h.level.neg,-F,fun x hx => (hf x hx).neg,ih hF⟩

theorem Level.mul (h : Level k a b C f) (t : Level false a b B g) (hc : 0 ≤ C) :
    Level k a b (C*B) (f*g) := by
  refine ⟨h.cont.mul t.cont,?_,?_⟩
  · intro x hx
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (h.bound x hx) (t.bound x hx) (norm_nonneg _) hc
  · intro e
    simp only [Pi.mul_apply,(h.vanish e).1,(h.vanish e).2,zero_mul,and_self]

theorem Jet.mul (h : Jet k a b C m f) (t : Jet false a b B m g) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    Jet k a b (2^m*C*B) m (f*g) := by
  induction m generalizing f g with
  | zero =>
    rw [pow_zero,one_mul]
    exact h.level.mul t.level hc
  | succ m ih =>
    obtain ⟨F,hf,hF⟩ := h.next
    obtain ⟨G,hg,hG⟩ := t.next
    have h₀ : C*B ≤ 2^(m+1)*C*B := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hc hb) (one_le_pow₀ (by norm_num))
    have hl : Level k a b (2^(m+1)*C*B) (f*g) :=
      ⟨h.level.cont.mul t.level.cont,fun x hx => ((h.level.mul t.level hc).bound x hx).trans h₀,
        (h.level.mul t.level hc).vanish⟩
    refine ⟨hl,F*g+f*G,fun x hx => (hf x hx).mul (hg x hx),?_⟩
    apply ((ih hF t.lower).add (ih h.lower hG)).mono
    exact le_of_eq (by ring)

/-- Growth constant for dividing a smooth amplitude by a large derivative. -/
def loss : ℕ → ℝ
  | 0 => 1
  | m+1 => loss m * (1 + 2^m * loss m)

theorem lossGe (m : ℕ) : 1 ≤ loss m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [loss]
    have hh : 0 ≤ loss m := by linarith
    exact one_le_mul_of_one_le_of_one_le ih (le_add_of_nonneg_right (by positivity))

theorem Level.divide (h : Level k a b C f)
    (ht : ContinuousOn g (Set.Icc a b)) (hc : 0 ≤ C)
    (hr : 0 < R) (hg : ∀ x ∈ Set.Icc a b, R ≤ ‖g x‖) :
    Level k a b (C/R) (f/g) := by
  refine ⟨h.cont.div ht (fun x hx => norm_pos_iff.mp (hr.trans_le (hg x hx))), ?_, ?_⟩
  · intro x hx
    rw [Pi.div_apply,norm_div]
    exact div_le_div₀ hc (h.bound x hx) hr (hg x hx)
  · intro e
    simp only [Pi.div_apply,(h.vanish e).1,(h.vanish e).2,zero_div,and_self]

theorem Diff.quotient (h : Diff a b f f') (t : Diff a b g g') (hr : 0 < R)
    (hg : ∀ x ∈ Set.Icc a b, R ≤ ‖g x‖) :
    Diff a b (f/g) ((f' + -(f/g * g'))/g) := by
  intro x hx
  have ne := norm_pos_iff.mp (hr.trans_le (hg x hx))
  apply ((h x hx).div (t x hx) ne).congr_deriv
  simp only [Pi.div_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
  field_simp
  ring

theorem Jet.divide (h : Jet k a b C m f) (hc : 0 ≤ C)
    (t : Diff a b g g') (hr : 0 < R) (hg : ∀ x ∈ Set.Icc a b, R ≤ ‖g x‖)
    (ht : Jet false a b R (m-1) g') :
    Jet k a b (loss m*C/R) m (f/g) := by
  have ct : ContinuousOn g (Set.Icc a b) :=
    fun x hx => (t x hx).continuousAt.continuousWithinAt
  induction m generalizing f C with
  | zero =>
    rw [loss,one_mul]
    exact h.level.divide ct hc hr hg
  | succ m ih =>
    have hL := lossGe m
    have hp : 0 < loss m := by linarith
    have hh : Jet false a b R (m-1) g' := by
      cases m with
      | zero => exact ht
      | succ _ => exact ht.lower
    have d := ih h.lower hc hh
    obtain ⟨F,hf,hF⟩ := h.next
    have tn := (d.mul ht (by positivity) hr.le).neg
    have dn := ih (hF.add tn) (by positivity) hh
    have hl := h.level.divide ct hc hr hg
    have le : C/R ≤ loss (m+1)*C/R :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left hc (lossGe _)) hr.le
    refine ⟨⟨hl.cont,fun x hx => (hl.bound x hx).trans le,hl.vanish⟩,_,
      hf.quotient t hr hg, dn.mono ?_⟩
    rw [loss]
    apply le_of_eq
    field_simp


variable {φ v v' : ℝ → ℝ}

/-- After division by φ', a single integration by parts simply replaces
the amplitude by its derivative, up to a constant of modulus one. -/
theorem ibp (hab : a ≤ b) (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (v x) x)
    (hv : ContinuousOn v (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, v x ≠ 0)
    (h : Diff a b (f / fun x => (v x : ℂ)) g)
    (hg : ContinuousOn g (Set.Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * f x‖ =
    ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * g x‖ := by
  let E := fun x => Complex.exp (↑(φ x) * Complex.I)
  let E' := fun x => E x * (↑(v x) * Complex.I)
  let F := f / fun x => (v x : ℂ)
  have de : ∀ x ∈ Set.uIcc a b, HasDerivAt E (E' x) x := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx => ((hφ x hx).ofReal_comp.mul_const Complex.I).cexp
  have df : ∀ x ∈ Set.uIcc a b, HasDerivAt F (g x) x := by
    rw [Set.uIcc_of_le hab]
    exact h
  have cφ : ContinuousOn φ (Set.Icc a b) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have ce : ContinuousOn E' (Set.Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn cφ).mul_const Complex.I).cexp.mul
      ((Complex.continuous_ofReal.comp_continuousOn hv).mul_const Complex.I)
  have ie : IntervalIntegrable E' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have ig : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have eq : (∫ x in a..b, E' x * F x) = Complex.I * ∫ x in a..b, E x * f x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hvx := Complex.ofReal_ne_zero.mpr (hne x hx)
    dsimp only [F, E', Pi.div_apply]
    field_simp
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul de df ie ig
  have e₁ : F a = 0 := by simp only [F,Pi.div_apply,ha,zero_div]
  have e₂ : F b = 0 := by simp only [F,Pi.div_apply,hb,zero_div]
  change ‖∫ x in a..b, E x * f x‖ = ‖∫ x in a..b, E x * g x‖
  rw [e,eq,e₁,e₂,mul_zero,mul_zero,sub_zero,zero_sub,norm_neg,norm_mul,Complex.norm_I,one_mul]

def cost : ℕ → ℝ
  | 0 => 1
  | m+1 => cost m * loss (m+1)

theorem costGe (n : ℕ) : 1 ≤ cost n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact one_le_mul_of_one_le_of_one_le ih (lossGe _)

/-- Repeated nonstationary integration by parts. If |φ'| ≥ R, its
successive positive-order derivatives are bounded by R, and all
amplitude derivatives through order m are bounded by C and vanish at
the endpoints, the integral is O_m((b-a) C / R^m). -/
theorem nonstationary (hab : a ≤ b) (hr : 0 < R) (hc : 0 ≤ C)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hbig : ∀ x ∈ Set.Icc a b, R ≤ |v x|)
    (hv' : Jet false a b R (m-1) (fun x => (v' x : ℂ)))
    (hf : Jet true a b C m f) :
    ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤
      (b-a)*cost m*C/R^m := by
  have cv : ContinuousOn v (Set.Icc a b) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  induction m generalizing C f with
  | zero =>
    have cφ : ContinuousOn φ (Set.Icc a b) :=
      fun x hx => (hφ x hx).continuousAt.continuousWithinAt
    rw [cost,pow_zero,div_one,mul_one]
    exact Oscillatory.trivialBound hab cφ hf.level.cont hf.level.bound
  | succ m ih =>
    have dg : Diff a b (fun x => (v x : ℂ)) (fun x => (v' x : ℂ)) :=
      fun x hx => (hv x hx).ofReal_comp
    have hb : ∀ x ∈ Set.Icc a b, R ≤ ‖(v x : ℂ)‖ := by
      intro x hx
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hbig x hx
    obtain ⟨G,hd,hG⟩ := (hf.divide hc dg hr hb hv').next
    obtain ⟨ha₀,hb₀⟩ := hf.level.vanish rfl
    rw [ibp hab hφ cv (fun x hx => abs_pos.mp (hr.trans_le (hbig x hx)))
      hd hG.level.cont ha₀ hb₀]
    have hl : 0 < loss (m+1) := lt_of_lt_of_le zero_lt_one (lossGe _)
    have hv'' : Jet false a b R (m-1) (fun x => (v' x : ℂ)) := by
      cases m with
      | zero => exact hv'
      | succ _ => exact hv'.lower
    apply (ih (by positivity) hv'' hG).trans
    rw [cost, pow_succ]
    exact le_of_eq (by ring)

/-! ## Combining the longitudinal and curvature estimates -/

variable {M τ r W Q A V T : ℝ}

/-- The remaining assertions compare ordinary positive numbers, so the
near and far bounds can be proved for any real absolute integral B. -/
def constant (n : ℕ) (A : ℝ) : ℝ :=
  (4+2*(n:ℝ)*π)*A*(1+A)^2 + 4*cost 3

theorem constantPos (n : ℕ) (hA : 1 ≤ A) : 0 < constant n A := by
  have h₀ : 0 < A := by linarith
  have h₁ : 0 < cost 3 := zero_lt_one.trans_le (costGe _)
  unfold constant
  positivity

def tailFactor (τ M W T : ℝ) : ℝ :=
  τ*√M * W^5 * (1+|T|/M)^2

private theorem nearFactor (hW : 1 ≤ W) (hM : 1 ≤ M) (hτ : 0 < τ)
    (hscale : τ*√M ≤ A*√r*√(1+Q)) (hne : |T| ≤ A*W*M) :
    tailFactor τ M W T ≤ A * √r * √(1+Q) * W^7 * (1+A)^2 := by
  have hw : 0 < W := by linarith
  have hm : 0 < M := by linarith
  have he : 1+|T|/M ≤ (1+A)*W := by
    have hh := (div_le_iff₀ hm).mpr hne
    linarith
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|T|/M) he 2
  unfold tailFactor
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ τ*√M*W^5)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ W^5)) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

private theorem farFactor (hW : 1 ≤ W) (hM : 1 ≤ M) (hτ' : τ ≤ 1)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hfar : A*W*M < |T|) :
    tailFactor τ M W T ≤ 4*√r * W^7 * |T|^3 := by
  have hw : 0 < W := by linarith
  have hm : 0 < M := by linarith
  have ht : M ≤ |T| :=
    (le_mul_of_one_le_left hm.le (one_le_mul_of_one_le_of_one_le hA hW)).trans hfar.le
  have hl : τ*√M ≤ |T| := by
    apply (mul_le_of_le_one_left (Real.sqrt_nonneg _) hτ').trans
    exact (Real.sqrt_le_iff.mpr ⟨hm.le, by nlinarith⟩).trans ht
  have hs : 1 ≤ √r := by
    nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith), Real.sqrt_nonneg r]
  have he : 1+|T|/M ≤ 2*|T| := by
    have hh := div_le_self (abs_nonneg T) hM
    linarith
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|T|/M) he 2
  have hw' : W^5 ≤ √r*W^7 :=
    (pow_le_pow_right₀ hW (show 5 ≤ 7 by decide)).trans
      (le_mul_of_one_le_left (by positivity) hs)
  unfold tailFactor
  apply (mul_le_mul (mul_le_mul hl hw' (by positivity) (abs_nonneg _))
    hh (sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem combine (n : ℕ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hW : 1 ≤ W) (hM : 1 ≤ M) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hscale : τ*√M ≤ A*√r*√(1+Q))
    (hnear : B ≤ (4+2*(n:ℝ)*π) * (V/W^7) / √(1+Q))
    (hfar : A*W*M < |T| → B ≤ cost 3 * (V/W^7) / |T|^3) :
    B ≤ constant n A * V * √r / tailFactor τ M W T := by
  have hw : 0 < W := by linarith
  have hm : 0 < M := by linarith
  have ha : 0 < A := by linarith
  have hd : 0 < tailFactor τ M W T := by unfold tailFactor; positivity
  have hc : 0 < cost 3 := zero_lt_one.trans_le (costGe _)
  rw [le_div_iff₀ hd]
  rcases le_or_gt |T| (A*W*M) with h|h
  · have hh := nearFactor hW hM hτ hscale h
    apply (mul_le_mul_of_nonneg_left hh hB).trans
    apply (mul_le_mul_of_nonneg_right hnear (by positivity)).trans
    have h₀ : (4+2*(n:ℝ)*π)*A*(1+A)^2 ≤ constant n A :=
      le_add_of_nonneg_right (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ hV) (Real.sqrt_nonneg _))
    apply le_of_eq
    field_simp
  · have ht : 0 < |T| := lt_trans (by positivity) h
    have hh := farFactor hW hM hτ' hA hr h
    apply (mul_le_mul_of_nonneg_left hh hB).trans
    apply (mul_le_mul_of_nonneg_right (hfar h) (by positivity)).trans
    have h₀ : 4*cost 3 ≤ constant n A := le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ hV) (Real.sqrt_nonneg _))
    apply le_of_eq
    field_simp

/-- A nonstationary tail bound for the split displacement T. The first
derivative differs from 2T by at most A W M, as do the absolute bounds
for the second through fourth derivatives. -/
theorem tail (hab : a ≤ b) (hlen : b-a ≤ 1) (hV : 0 ≤ V)
    (hW : 1 ≤ W) (hM : 1 ≤ M) (hA : 1 ≤ A)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv₀ : ∀ x ∈ Set.Icc a b, |v x - 2*T| ≤ A*W*M)
    (hv' : Jet false a b (A*W*M) 2 (fun x => (v' x : ℂ)))
    (hf : Jet true a b (V/W^7) 3 f)
    (hfar : A*W*M < |T|) :
    ‖∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤
      cost 3 * (V/W^7) / |T|^3 := by
  have hw : 0 < W := by linarith
  have ht : 0 < |T| := zero_lt_one.trans_le
    ((one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hW) hM).trans hfar.le)
  have hbig : ∀ x ∈ Set.Icc a b, |T| ≤ |v x| := by
    intro x hx
    have he := abs_sub_abs_le_abs_sub (2*T) (v x)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    linarith only [hv₀ x hx, hfar, he]
  apply (nonstationary hab ht (by positivity : 0 ≤ V/W^7) hφ hv hbig
    (hv'.mono hfar.le) hf).trans
  have hc : 0 < cost 3 := zero_lt_one.trans_le (costGe _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc.le hlen) (by positivity)

/-- Full normalized longitudinal estimate with arbitrary scale Q ≥ 0.
The integral is over one rescaled interval of length at most one.
All amplitude derivatives through third order must have spatial decay
W⁻⁷, and the amplitude must vanish proportionally to the curvature for
Q ≥ 1. The parameter T is the signed product τ d_k. -/
theorem criticalArc (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hW : 1 ≤ W) (hM : 1 ≤ M) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hscale : τ*√M ≤ A*√r*√(1+Q))
    (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ 1)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv₀ : ∀ x ∈ Set.Icc (u 0) (u n), |v x - 2*T| ≤ A*W*M)
    (hv' : Jet false (u 0) (u n) (A*W*M) 2 (fun x => (v' x : ℂ)))
    (hm : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (hf : Jet true (u 0) (u n) (V/W^7) 3 f)
    (hc : 1 ≤ Q → ∀ x ∈ Set.Icc (u 0) (u n), Q * ‖f x‖ ≤ (V/W^7) * |v' x|) :
    ‖∫ x in u 0..u n, Complex.exp (↑(φ x) * Complex.I) * f x‖ ≤
      constant n A * V * √r / tailFactor τ M W T := by
  have hab := hu (Nat.zero_le n)
  refine combine n (norm_nonneg _) hV hQ hW hM hτ hτ' hA hr hscale ?_
    (tail hab hlen hV hW hM hA hφ hv hv₀ hv' hf)
  have hw : 0 < W := by linarith
  have hC : 0 ≤ V/W^7 := by positivity
  have cv' : ContinuousOn v' (Set.Icc (u 0) (u n)) := by
    have h := Complex.continuous_re.comp_continuousOn hv'.level.cont
    simpa only [Function.comp_def,Complex.ofReal_re] using h
  obtain ⟨F,hd,hf'⟩ := hf.next
  have ht : (∫ x in u 0..u n, ‖F x‖) ≤ V/W^7 := by
    have hi : IntervalIntegrable (fun x => ‖F x‖) volume (u 0) (u n) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact hf'.level.cont.norm
    apply (intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      hf'.level.bound).trans
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hC hlen
  exact Oscillatory.chartBound zero_lt_one hC hQ u n hu hlen hφ hv cv' hm hd
    hf'.level.cont (by simpa only [div_one] using hf.level.bound)
    (by simpa only [div_one] using ht) (by simpa only [mul_one] using hc)

/-- Scale comparison for the least power of four in §4.5.
Only the upper inequality M ≤ 4 max(...) is needed here. -/
theorem scaleFromParameters {H l μ : ℝ}
    (hH : 0 < H) (hτ : 0 < τ) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hA : 2 ≤ A) (hQ : 0 ≤ Q)
    (he : Q = H * max (l*τ^3) μ / r)
    (hm : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2))) :
    τ * √M ≤ A * √r * √(1+Q) := by
  have hr' : 0 < r := by linarith
  have hq : r*Q = H*max (l*τ^3) μ := by rw [he,mul_div_cancel₀ _ hr'.ne']
  have h₁ : τ^2 * (1/τ^2) ≤ r*(1+Q) := by
    rw [mul_div_cancel₀ _ (by positivity : τ^2 ≠ 0)]
    exact one_le_mul_of_one_le_of_one_le hr (le_add_of_nonneg_right hQ)
  have h₂ : τ^2 * (H*l*τ) ≤ r*(1+Q) := by
    have h := mul_le_mul_of_nonneg_left (le_max_left (l*τ^3) μ) hH.le
    rw [← hq] at h
    linarith only [h, hr]
  have h₃ : τ^2 * (H*μ/τ^2) ≤ r*(1+Q) := by
    rw [mul_div_cancel₀ _ (by positivity : τ^2 ≠ 0)]
    have h := mul_le_mul_of_nonneg_left (le_max_right (l*τ^3) μ) hH.le
    rw [← hq] at h
    linarith only [h, hr]
  have h₄ : τ^2 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)) ≤ r*(1+Q) := by
    rcases le_total (1/τ^2) (max (H*l*τ) (H*μ/τ^2)) with h | h
    · rw [max_eq_right h]
      rcases le_total (H*l*τ) (H*μ/τ^2) with g|g
      · rwa [max_eq_right g]
      · rwa [max_eq_left g]
    · rwa [max_eq_left h]
  have h₅ : τ^2 * M ≤ 4 * r * (1+Q) := by
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg τ),h₄]
  suffices hs : τ * √M ≤ 2 * √r * √(1+Q) by
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hm' : 0 < M := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hm'.le,Real.sq_sqrt hr'.le,
    Real.sq_sqrt (by positivity : 0 ≤ 1+Q)]
  norm_num
  exact h₅

/-- Coordinate scale in the right hand side of (10). -/
def spatial (H τ X Y : ℝ) : ℝ := 1+|X|/H+|Y|/(H*τ)

def curvature (H l μ r τ : ℝ) : ℝ := H * max (l*τ^3) μ / r

/-- The normalized longitudinal integral, including its chart volume. -/
def kernel (H r a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ) : ℂ :=
  (↑(r^2/H^2) : ℂ) * ∫ x in a..b, Complex.exp (↑(φ x) * Complex.I) * f x

/-- Formula (10), conditional only on the explicit smooth quantitative
bounds for a critical arc and the curvature cancellation of the amplitude.
The size r²√r denotes the factor r^(5/2). -/
theorem criticalKernel {H l μ X Y d : ℝ}
    (hH : 0 < H) (hV : 0 ≤ V) (hM : 1 ≤ M) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hA : 2 ≤ A) (hr : 1 ≤ r) (hμ : 0 ≤ μ)
    (hm : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)))
    (hw : W = spatial H τ X Y)
    (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ 1)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv₀ : ∀ x ∈ Set.Icc (u 0) (u n), |v x - 2*(τ*d)| ≤ A*W*M)
    (hv' : Jet false (u 0) (u n) (A*W*M) 2 (fun x => (v' x : ℂ)))
    (hmono : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (hf : Jet true (u 0) (u n) (V/W^7) 3 f)
    (hc : 1 ≤ curvature H l μ r τ → ∀ x ∈ Set.Icc (u 0) (u n),
      curvature H l μ r τ * ‖f x‖ ≤ (V/W^7) * |v' x|) :
    ‖kernel H r (u 0) (u n) φ f‖ ≤
      constant n A * V * (r^2*√r) / (H^2*τ*√M) /
        (1+|X|/H+|Y|/(H*τ))^5 / (1+τ*|d|/M)^2 := by
  have hq : 0 ≤ curvature H l μ r τ :=
    div_nonneg (mul_nonneg hH.le (hμ.trans (le_max_right _ _))) (by linarith)
  have hs := scaleFromParameters hH hτ hr hM hA hq rfl hm
  have hW : 1 ≤ W := by
    rw [hw,spatial]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ |X|/H)).trans
      (le_add_of_nonneg_right (by positivity))
  have hb := criticalArc hV hq hW hM hτ hτ' (by linarith) hr hs u n hu hlen hφ hv
    hv₀ hv' hmono hf hc
  rw [kernel,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ r^2/H^2)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ r^2/H^2)).trans
  rw [tailFactor,abs_mul,abs_of_pos hτ,hw,spatial]
  apply le_of_eq
  generalize (1+|X|/H+|Y|/(H*τ))^5 = w
  generalize (1+τ*|d|/M)^2 = z
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-! ## Recovering the amplitude bounds from transverse profiles -/

open Oscillatory

def axis (ω η : ℝ) : ℝ := max 1 (max |ω| |η|)

theorem axisGe (ω η : ℝ) : 1 ≤ axis ω η := le_max_left _ _

/-- An orthogonal change in the transverse variables leaves the required
spatial decay unchanged up to a factor of three. -/
theorem spatialAxis {ω η H X Y : ℝ} (hr : 1 ≤ r)
    (h : ω^2 + η^2 = r^2 * ((X/H)^2 + (Y/(H*τ))^2))
    (hH : 0 < H) (hτ : 0 < τ) :
    spatial H τ X Y ≤ 3 * axis ω η := by
  have h₁ := axisGe ω η
  have h₂ : ω^2 ≤ (axis ω η)^2 := sq_le_sq.mpr
    ((le_max_left |ω| |η|).trans ((le_max_right _ _).trans (le_abs_self _)))
  have h₃ : η^2 ≤ (axis ω η)^2 := sq_le_sq.mpr
    ((le_max_right |ω| |η|).trans ((le_max_right _ _).trans (le_abs_self _)))
  have h₄ : (X/H)^2 + (Y/(H*τ))^2 ≤ ω^2 + η^2 := by
    rw [h]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr)
  have he : |X/H| + |Y/(H*τ)| ≤ 2*axis ω η := by
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [sq_nonneg (|X/H| - |Y/(H*τ)|), sq_abs (X/H), sq_abs (Y/(H*τ)),
      h₂,h₃,h₄]
  rw [abs_div,abs_div,abs_of_pos hH,abs_of_pos (mul_pos hH hτ)] at he
  unfold spatial
  linarith only [h₁, he]

/-- Successive derivatives are supplied before transverse integration.
The order k derivative may grow like axis^k from rotating coordinates.
Only the original profile, at k = 0, needs slice cancellation. -/
structure ProfileData (a b V W Q : ℝ) (z ω η : ℝ → ℝ)
    (G : ℕ → ℝ → ℝ → ℝ → ℂ) : Prop where
  axes : ∀ x ∈ Set.Icc a b, W ≤ 3*axis (ω x) (η x)
  motion : ∀ k < 3, ∀ x ∈ Set.Icc a b, PlaneMotion (G k) (G (k+1)) ω η x
  zero : ∀ k ≤ 3, G k a = 0 ∧ G k b = 0
  profiles : ∀ k ≤ 3, ∀ x ∈ Set.Icc a b,
    RapidControl (G k x) (ω x) 1 (V * (axis (ω x) (η x))^k)
      (if k=0 then Q else 0) (z x) (7+k)

def amplitude (G : ℕ → ℝ → ℝ → ℝ → ℂ) (ω η : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  plane (G k x) (ω x) (η x)

variable {G : ℕ → ℝ → ℝ → ℝ → ℂ} {z ω η : ℝ → ℝ}

private theorem factorBound {U : ℝ} (k : ℕ) (hU : 0 < U) (hV : 0 ≤ V)
    (hW : 0 < W) (hw : W ≤ 3*U) :
    V * U^k / U^(7+k) ≤ (3^7*V) / W^7 := by
  rw [pow_add,mul_div_mul_right _ _ (by positivity : U^k ≠ 0)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := pow_le_pow_left₀ hW.le hw 7
  rw [mul_pow] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hV]

theorem ProfileData.jet (h : ProfileData a b V W Q z ω η G) (hV : 0 ≤ V) (hW : 0 < W) :
    Jet true a b (3^7*V/W^7) 3 (amplitude G ω η 0) := by
  have d : ∀ k < 3, Diff a b (amplitude G ω η k) (amplitude G ω η (k+1)) :=
    fun k hk x hx => (h.motion k hk x hx).derivative.1
  have lev (k : ℕ) (hk : k ≤ 3) :
      Level true a b (3^7*V/W^7) (amplitude G ω η k) := by
    constructor
    · cases k with
      | zero => exact fun x hx => (d 0 (by decide) x hx).continuousAt.continuousWithinAt
      | succ k => exact fun x hx =>
          (h.motion k hk x hx).derivative.2.continuousWithinAt
    · intro x hx
      have hu : 0 < axis (ω x) (η x) := zero_lt_one.trans_le (axisGe _ _)
      have e := ((h.profiles k hk x hx).bounds hu le_rfl zero_lt_one (by positivity)).1
      rw [div_one] at e
      exact e.trans (factorBound k hu hV hW (h.axes x hx))
    · intro _
      obtain ⟨ha,hb⟩ := h.zero k hk
      simp [amplitude,ha,hb,plane]
  exact ⟨lev 0 (by decide),_,d 0 (by decide),lev 1 (by decide),_,d 1 (by decide),
    lev 2 (by decide),_,d 2 (by decide),lev 3 (by decide)⟩

theorem ProfileData.cancel (h : ProfileData a b V W Q z ω η G) (hV : 0 ≤ V)
    (hW : 0 < W) (hq : 1 ≤ Q) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    Q * ‖amplitude G ω η 0 x‖ ≤ (3^7*V/W^7) * |z x| := by
  have hu : 0 < axis (ω x) (η x) := zero_lt_one.trans_le (axisGe _ _)
  have e := ((h.profiles 0 (by decide) x hx).bounds hu le_rfl zero_lt_one
    (by positivity)).2 hq
  rw [mul_one] at e
  exact e.trans (mul_le_mul_of_nonneg_right (factorBound 0 hu hV hW (h.axes x hx))
    (abs_nonneg _))

/-- Equation (10) with no estimates assumed on the integrated amplitude.
Use spatialAxis to check the scale condition from the orthogonal transform.
The remaining inputs are the explicit smooth profile data, regularity
and derivative sizes of the phase, its monotonicity partition, and the
elementary upper inequality on the dyadic M. -/
theorem profileKernel {H l μ X Y d : ℝ}
    (hH : 0 < H) (hV : 0 ≤ V) (hM : 1 ≤ M) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hA : 2 ≤ A) (hr : 1 ≤ r) (hμ : 0 ≤ μ)
    (hm : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)))
    (hw : W = spatial H τ X Y)
    (u : ℕ → ℝ) (n : ℕ) (hu : Monotone u) (hlen : u n - u 0 ≤ 1)
    (hφ : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt φ (v x) x)
    (hv : ∀ x ∈ Set.Icc (u 0) (u n), HasDerivAt v (v' x) x)
    (hv₀ : ∀ x ∈ Set.Icc (u 0) (u n), |v x - 2*(τ*d)| ≤ A*W*M)
    (hv' : Jet false (u 0) (u n) (A*W*M) 2 (fun x => (v' x : ℂ)))
    (hmono : ∀ k < n, MonotoneOn v (Set.Icc (u k) (u (k+1))) ∨
      AntitoneOn v (Set.Icc (u k) (u (k+1))))
    (hp : ProfileData (u 0) (u n) V W (curvature H l μ r τ) v' ω η G) :
    ‖kernel H r (u 0) (u n) φ (amplitude G ω η 0)‖ ≤
      constant n A * (3^7 * V) * (r^2*√r) / (H^2*τ*√M) /
        (1+|X|/H+|Y|/(H*τ))^5 / (1+τ*|d|/M)^2 := by
  have hW : 0 < W := by rw [hw,spatial]; positivity
  exact criticalKernel hH (by positivity) hM hτ hτ' hA hr hμ hm hw u n hu hlen hφ hv
    hv₀ hv' hmono (hp.jet hV hW) (hp.cancel hV hW)

end Longitudinal
