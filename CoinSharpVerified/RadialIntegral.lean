import Centered
import Annuli
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
Change of variables on a lifted regular frequency chart. The physical order
is (T,z,w) and the normalized order is (θ,Y,X). Transverse integration is on
the real line, longitudinal integration on an oriented interval.
-/
noncomputable section
namespace RadialIntegral
open MeasureTheory

abbrev Profile := ℝ → ℝ → ℝ → ℂ

variable {τ k H r : ℝ}

/-- Translation and dilation along one complete real line. -/
theorem line (g : ℝ → ℂ) (c : ℝ) (hk : 0 < k) :
    (∫ x : ℝ, g ((x-c)/k)) = (k:ℂ) * ∫ y : ℝ, g y := by
  rw [integral_sub_right_eq_self (fun x => g (x/k)) c,Measure.integral_comp_div,
    abs_of_pos hk,Complex.real_smul]

/-- Triangular change of the transverse variables for each fixed angle. -/
theorem plane (g : ℝ → ℝ → ℂ) (W Z : ℝ) (ht : 0 < τ) (hk : 0 < k) :
    (∫ z : ℝ, ∫ w : ℝ, g ((z-Z)*τ/k) ((w-W)/k)) =
      (↑(k^2/τ):ℂ) * ∫ y : ℝ, ∫ x : ℝ, g y x := by
  have he (z : ℝ) : (z-Z)*τ/k = (z-Z)/(k/τ) := by field_simp
  simp_rw [line _ W hk,he]
  rw [integral_const_mul,line (fun y => ∫ x : ℝ, g y x) Z (div_pos hk ht)]
  push_cast
  ring

theorem angle (g : ℝ → ℂ) (a b : ℝ) (ht : 0 < τ) :
    (∫ T in τ*a..τ*b, g (T/τ)) = (τ:ℂ) * ∫ θ in a..b, g θ := by
  rw [intervalIntegral.integral_comp_div g ht.ne',mul_div_cancel_left₀ _ ht.ne',
    mul_div_cancel_left₀ _ ht.ne',Complex.real_smul]

/-- Iterated identity for arbitrary functions. No change of integration
    order is used. As usual the Bochner integral is zero on a nonintegrable
    integrand. -/
theorem pull (F : Profile) (W Z : ℝ → ℝ) (a b : ℝ) (ht : 0 < τ) (hk : 0 < k) :
    (∫ T in τ*a..τ*b, ∫ z : ℝ, ∫ w : ℝ,
      F (T/τ) ((z-Z (T/τ))*τ/k) ((w-W (T/τ))/k)) =
      (↑(k^2):ℂ) * ∫ θ in a..b, ∫ y : ℝ, ∫ x : ℝ, F θ y x := by
  simp_rw [plane _ _ _ ht hk]
  rw [intervalIntegral.integral_const_mul,
    angle (fun θ => ∫ y : ℝ, ∫ x : ℝ, F θ y x) a b ht,← mul_assoc,← Complex.ofReal_mul,
    div_mul_cancel₀ _ ht.ne']

theorem window (F : Profile) (W Z : ℝ → ℝ) (ht : 0 < τ) (hk : 0 < k) :
    (∫ T in τ/2..6*τ/5, ∫ z : ℝ, ∫ w : ℝ,
      F (T/τ) ((z-Z (T/τ))*τ/k) ((w-W (T/τ))/k)) =
      (↑(k^2):ℂ) * ∫ θ in (1/2:ℝ)..6/5, ∫ y : ℝ, ∫ x : ℝ, F θ y x := by
  rw [show τ/2 = τ*(1/2) by ring,show 6*τ/5 = τ*(6/5) by ring]
  exact pull F W Z _ _ ht hk

/-- A multiplier or source factor in physical variables can be carried
    through the same change of variables. -/
theorem weighted (F A : Profile) (W Z : ℝ → ℝ) (a b : ℝ) (ht : 0 < τ) (hk : 0 < k) :
    (∫ T in τ*a..τ*b, ∫ z : ℝ, ∫ w : ℝ,
      A T z w * F (T/τ) ((z-Z (T/τ))*τ/k) ((w-W (T/τ))/k)) =
      (↑(k^2):ℂ) * ∫ θ in a..b, ∫ y : ℝ, ∫ x : ℝ,
        A (τ*θ) (Z θ+k*(y/τ)) (W θ+k*x) * F θ y x := by
  let G : Profile := fun θ y x => A (τ*θ) (Z θ+k*(y/τ)) (W θ+k*x) * F θ y x
  refine Eq.trans ?_ (pull G W Z a b ht hk)
  have he (T z : ℝ) : Z (T/τ) + k*((((z-Z (T/τ))*τ/k))/τ) = z := by
    field_simp
    ring
  have hw (T w : ℝ) : W (T/τ) + k*((w-W (T/τ))/k) = w := by
    rw [mul_div_cancel₀ _ hk.ne']; ring
  simp only [G,mul_div_cancel₀ _ ht.ne',he,hw]

/-- Fourier integral of a lifted frequency chart in physical variables.
    X multiplies w and Y multiplies z. -/
def fourier (F : Profile) (W Z : ℝ → ℝ) (τ k a b d X Y : ℝ) : ℂ :=
  ∫ T in τ*a..τ*b, ∫ z : ℝ, ∫ w : ℝ,
    Rotation.expi (2*T*d+X*w+Y*z) * F (T/τ) ((z-Z (T/τ))*τ/k) ((w-W (T/τ))/k)

theorem phase_split (τ k d X Y W Z θ x y : ℝ) :
    Rotation.expi (2*(τ*θ)*d+X*(W+k*x)+Y*(Z+k*(y/τ))) =
      Rotation.expi (2*τ*d*θ + X*W + Y*Z) *
        (Rotation.expi (k*(Y/τ)*y) * Rotation.expi (k*X*x)) := by
  rw [Rotation.expi_add, Rotation.expi_add]
  congr 1
  ring

theorem transverse (g : ℝ → ℝ → ℂ) (τ k d X Y W Z θ : ℝ) :
    (∫ y : ℝ, ∫ x : ℝ,
      Rotation.expi (2*(τ*θ)*d+X*(W+k*x)+Y*(Z+k*(y/τ))) * g y x) =
      Rotation.expi (2*τ*d*θ+X*W+Y*Z) * Oscillatory.plane g (k*X) (k*(Y/τ)) := by
  simp_rw [phase_split,mul_assoc (Rotation.expi _),integral_const_mul]
  simp only [Oscillatory.plane,Rotation.expi]

/-- The Jacobian is k², and the two frequencies are kX and kY/τ. -/
theorem fourier_eq (F : Profile) (W Z : ℝ → ℝ) (a b d X Y : ℝ)
    (ht : 0 < τ) (hk : 0 < k) :
    fourier F W Z τ k a b d X Y =
      (↑(k^2):ℂ) * ∫ θ in a..b,
        Rotation.expi (2*τ*d*θ + X*W θ + Y*Z θ) *
          Oscillatory.plane (F θ) (k*X) (k*(Y/τ)) := by
  unfold fourier
  rw [weighted F (fun T z w => Rotation.expi (2*T*d+X*w+Y*z)) W Z a b ht hk]
  simp_rw [transverse]

/-- Exact phase of the regular graph in the fixed transverse axes. -/
theorem graph (F : Profile) (a b l μ d X Y : ℝ) (ht : 0 < τ) (hk : 0 < k) :
    fourier F (GraphPhase.w τ l) (GraphPhase.z τ μ) τ k a b d X Y =
      (↑(k^2):ℂ) * ∫ θ in a..b,
        Rotation.expi (GraphPhase.phase τ l μ X Y d θ) *
          Oscillatory.plane (F θ) (k*X) (k*(Y/τ)) :=
  fourier_eq F _ _ a b d X Y ht hk

/-- This matches the normalization of Longitudinal.kernel exactly. -/
theorem kernel (F : Profile) (a b l μ d X Y : ℝ)
    (ht : 0 < τ) (hH : 0 < H) (hr : 0 < r) :
    fourier F (GraphPhase.w τ l) (GraphPhase.z τ μ) τ (r/H) a b d X Y =
      Longitudinal.kernel H r a b (GraphPhase.phase τ l μ X Y d)
        (fun θ => Oscillatory.plane (F θ) ((r/H)*X) ((r/H)*(Y/τ))) := by
  rw [graph F a b l μ d X Y ht (div_pos hr hH),div_pow]
  rfl

/-- Direct version on the normalized regular angular interval. -/
theorem kernel_window (F : Profile) (l μ d X Y : ℝ)
    (ht : 0 < τ) (hH : 0 < H) (hr : 0 < r) :
    (∫ T in τ/2..6*τ/5, ∫ z : ℝ, ∫ w : ℝ,
      Rotation.expi (2*T*d+X*w+Y*z) *
        F (T/τ) ((z-GraphPhase.z τ μ (T/τ))*τ/(r/H)) ((w-GraphPhase.w τ l (T/τ))/(r/H))) =
      Longitudinal.kernel H r (1/2) (6/5) (GraphPhase.phase τ l μ X Y d)
        (fun θ => Oscillatory.plane (F θ) ((r/H)*X) ((r/H)*(Y/τ))) := by
  rw [show τ/2 = τ*(1/2) by ring, show 6*τ/5 = τ*(6/5) by ring]
  exact kernel F _ _ l μ d X Y ht hH hr

/-- The directional profile whose Fourier transform is the kernel
    amplitude of FixedKernel. The two scalar basis directions may vary
    with the angular coordinate. -/
def field (S T : ℕ → ℕ → ℝ → FixedKernel.Fn) (e₁ e₂ : ℝ → ℝ) : Profile :=
  fun θ y x => (e₁ θ : ℂ) * S 0 1 θ y x + (e₂ θ : ℂ) * T 0 1 θ y x

theorem fixed (S T : ℕ → ℕ → ℝ → FixedKernel.Fn) (e₁ e₂ : ℝ → ℝ)
    (a b l μ d X Y : ℝ) (ht : 0 < τ) (hH : 0 < H) (hr : 0 < r) :
    fourier (field S T e₁ e₂) (GraphPhase.w τ l) (GraphPhase.z τ μ) τ (r/H) a b d X Y =
      Longitudinal.kernel H r a b (GraphPhase.phase τ l μ X Y d)
        (FixedKernel.directional S T e₁ e₂ ((r/H)*X) ((r/H)*(Y/τ))) :=
  kernel _ a b l μ d X Y ht hH hr

open FixedKernel Longitudinal

/-- Direct bound for the lifted integral on a regular dyadic chart. -/
theorem envelope {i j : ℕ} {l μ B R E : ℝ} {G : ℕ → ℝ → Fn}
    {S T : ℕ → ℕ → ℝ → Fn} (X Y d : ℝ)
    (hH : 0 < H) (hr : 1 ≤ r) (hl : 0 ≤ l) (hl' : l ≤ 9/10)
    (hm : 0 ≤ μ) (hm₉ : μ ≤ 9/10) (ht : τ = AngularCount.tau j)
    (hm' : μ ≤ τ) (h : AngularCount.scale H l μ j = i)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hE : 1250 ≤ E)
    (hp : FixedKernel.Input (1/2) (6/5) B R G S T)
    (he₁ : Jet false (1/2) (6/5) E 3 (fun x => (dirS τ l μ x : ℂ)))
    (he₂ : Jet false (1/2) (6/5) E 3 (fun x => (dirT τ l μ x : ℂ))) :
    ‖fourier (field S T (dirS τ l μ) (dirT τ l μ)) (GraphPhase.w τ l) (GraphPhase.z τ μ)
      τ (r/H) (1/2) (6/5) d X Y‖ ≤
      ((constant 2 PhaseBounds.sizeConstant * coeff B R E * (r^2*Real.sqrt r)) *
        AtomSum.ker ((2^i)^2/τ) d / (H^2*τ*2^i)) /
        (1+|X|/H+|Y|/(H*τ))^5 := by
  subst τ
  obtain ⟨ha,hb,hs,hs',hc⟩ := SmoothPartition.dyadic_chart j
  rw [fixed _ _ _ _ _ _ _ _ _ _ _ (SmoothPartition.tau_pos j) hH (zero_lt_one.trans_le hr)]
  exact FixedKernel.envelope ha hb hH hr hl hl' hm hm₉ rfl hm' h hs hs' hc hB hR hE hp he₁ he₂

/-! ## Concrete lift through the centered torus cover -/

open Real Reconstruction
open scoped ContDiff
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def corner : Centered.Angles := fun _ => -(1/2)
def radians (t : Torus) : Centered.Angles :=
  (2*π) • (UnitAddTorus.measurableEquivPiIoc corner t).val

def lift (f : Centered.Angles → ℂ) (t : Torus) := f (radians t)

theorem radians_measurable : Measurable radians := by
  have h := measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc corner).measurable
  exact (show Measurable (fun _ : Torus => 2*π) from measurable_const).smul h

theorem radians_turns (u : Centered.Angles) (hu : u ∈ Centered.cube corner) :
    radians (turns u) = (2*π) • u := by
  let E := UnitAddTorus.measurableEquivPiIoc corner
  have e : E (turns u) = ⟨u,hu⟩ := E.apply_symm_apply ⟨u,hu⟩
  change (2*π) • (E (turns u)).val = _
  rw [e]

def Inside (f : Centered.Angles → ℂ) : Prop := ∀ u, f u ≠ 0 → ∀ i, |u i| < π

variable {f : Centered.Angles → ℂ}

theorem Inside.compact (h : Inside f) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (fun _ => -π) (fun _ => π)) isCompact_Icc
  intro u hu
  exact ⟨fun i => (abs_lt.mp (h _ hu i)).1.le, fun i => (abs_lt.mp (h _ hu i)).2.le⟩

theorem Inside.lifted (h : Inside f) : Centered.Lift corner (lift f) f := by
  intro u
  by_cases hu : u ∈ Centered.cube corner
  · rw [Set.indicator_of_mem hu,lift,radians_turns u hu]
  rw [Set.indicator_of_notMem hu]
  by_contra he
  apply hu
  intro i
  have hp := abs_lt.mp (h _ (Ne.symm he) i)
  simp only [Pi.smul_apply,smul_eq_mul] at hp
  change -(1/2) < u i ∧ u i ≤ -(1/2)+1
  exact ⟨lt_of_mul_lt_mul_left (by linarith [hp.1] : π*(-(1/2)) < π*u i) pi_pos.le,
    le_of_mul_le_mul_left (by linarith [hp.2] : π*u i ≤ π*(-(1/2)+1)) pi_pos⟩

theorem Inside.integrable (h : Inside f) (hc : Continuous f) : Integrable (lift f) := by
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuous hc
  exact Integrable.of_bound (hc.measurable.comp radians_measurable).aestronglyMeasurable B
    (Filter.Eventually.of_forall (fun t => hB (radians t)))

/-- The actual fixed-axis derivative field used in a normalized annulus. -/
def raw (p : Parameters.Param) (j : ℕ) (g : Bool) : Profile :=
  fun θ Y X => ProfilesFixed.value j g (p,θ,Y,X)

variable {p : Parameters.Param} {j : ℕ} {g : Bool} {θ Y X : ℝ}

theorem raw_support (hp : p ∈ Parameters.compactBox) (hn : raw p j g θ Y X ≠ 0) :
    21/40 ≤ θ ∧ θ ≤ 23/20 ∧ |X| ≤ 2 ∧ |Y| ≤ 2 := by
  have hs : UniformBox.Support (ProfilesFixed.profile j g) :=
    fun _ _ _ _ _ h => ProfilesFixed.support h
  have hd : UniformBox.Smooth (ProfilesFixed.profile j g) :=
    fun _ h => ProfilesFixed.smooth h j g
  exact hs.next hd (0,Parameters.e₂ p θ,Parameters.e₁ p θ) p hp θ Y X hn

theorem raw_window (hp : p ∈ Parameters.compactBox) (hn : raw p j g θ Y X ≠ 0) :
    θ ∈ Parameters.window := by
  obtain ⟨hl,hr,_⟩ := raw_support hp hn
  exact ⟨by linarith,by linarith⟩

theorem value_continuous (hp : p ∈ Parameters.compactBox) (hθ : θ ∈ Parameters.window)
    (j : ℕ) (g : Bool) (Y X : ℝ) :
    ContinuousAt (ProfilesFixed.value j g) (p,θ,Y,X) := by
  have hd := ProfilesFixed.smooth hp j g θ Y X
  have hf := hd.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))
  exact hf.continuousAt.clm_apply (ProfilesFixed.e_smooth hp hθ X Y).continuousAt

/-- Physical patch before the constant normalizing factor r^{-m}. -/
def physical (t x y H : ℝ) (j : ℕ) (g : Bool) :=
  Centered.patch t x y (Annuli.r j/H) (1/2) (6/5)
    (raw (Annuli.chart t x y H j) j g)

variable {t x y : ℝ}

theorem physical_eq (h : Annuli.Valid t x y H j) (g : Bool) (u : Centered.Angles) :
    physical t x y H j g u =
      Centered.ambient t x y (Annuli.r j/H) (raw (Annuli.chart t x y H j) j g)
        (u 0) (u 2) (u 1) := by
  unfold physical Centered.patch
  by_cases hu : u 0 ∈ Set.Ioc (t*(1/2)) (t*(6/5))
  · rw [Set.indicator_of_mem hu]
  rw [Set.indicator_of_notMem hu]
  by_contra he
  obtain ⟨hl,hr,_⟩ := raw_support h.frame.1 (Ne.symm he)
  rw [le_div_iff₀ h.ht] at hl
  rw [div_le_iff₀ h.ht] at hr
  exact hu ⟨by linarith [h.ht],by linarith [h.ht]⟩

theorem physical_continuous (h : Annuli.Valid t x y H j) (g : Bool) :
    Continuous (physical t x y H j g) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have ha : Continuous (fun v : Centered.Angles => v 0/t) := by fun_prop
  have hp := h.frame.1
  by_cases hu : u 0/t ∈ Parameters.window
  · obtain ⟨hs,_,hc⟩ := Parameters.trig ⟨h.ht.le,h.ht'⟩ hu
    have hw := (GraphPhase.w' (l := x) (show 0 < cos (t*(u 0/t)) by linarith)).continuousAt
    have hz := (GraphPhase.z' (μ := y) (show 0 < sin (t*(u 0/t)) by linarith [h.ht])).continuousAt
    let A : Centered.Angles → ProfilesFixed.Point := fun v =>
      (Annuli.chart t x y H j, v 0/t, (v 2-GraphPhase.z t y (v 0/t))/(Annuli.r j/H/t),
       (v 1-GraphPhase.w t x (v 0/t))/(Annuli.r j/H))
    have hA : ContinuousAt A u := by
      refine continuousAt_const.prodMk (ha.continuousAt.prodMk (ContinuousAt.prodMk ?_ ?_))
      · exact ((continuous_apply 2).continuousAt.sub
          (hz.comp (f := fun v : Centered.Angles => v 0/t) ha.continuousAt)).div_const _
      · exact ((continuous_apply 1).continuousAt.sub
          (hw.comp (f := fun v : Centered.Angles => v 0/t) ha.continuousAt)).div_const _
    have he : physical t x y H j g = ProfilesFixed.value j g ∘ A := by
      funext v
      exact physical_eq h g v
    rw [he]
    exact (value_continuous hp hu j g (A u).2.2.1 (A u).2.2.2).comp (f := A) hA
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  have he : Parameters.windowᶜ ∈ nhds (u 0/t) := isClosed_Icc.isOpen_compl.mem_nhds hu
  filter_upwards [ha.continuousAt (x := u) he] with v hv
  rw [physical_eq h]
  exact not_ne_iff.mp (fun hn => hv (raw_window hp hn))

theorem thin (h : Annuli.Valid t x y H j) :
    Annuli.r j/H/t ≤ 1/4 ∧ Annuli.r j/H ≤ 1/4 := by
  have hs := h.small
  rw [div_le_iff₀ (pow_pos h.ht 2)] at hs
  have h₁ := mul_le_mul_of_nonneg_left h.ht' h.ht.le
  exact ⟨(div_le_iff₀ h.ht).mpr (by linarith only [hs,h₁,h.ht]), by linarith [h.ht']⟩

theorem within {s c q : ℝ} (hs : |(s-c)/q| ≤ 2) (hq : 0 < q)
    (hq' : q ≤ 1/4) (hc : |c| < π/2) : |s| < π := by
  rw [abs_div,abs_of_pos hq,div_le_iff₀ hq] at hs
  have h := abs_add_le (s-c) c
  rw [sub_add_cancel] at h
  linarith only [hs,hq',hc,h,pi_gt_three]

/-- The nonzero patch stays strictly inside the fundamental cube in radians. -/
theorem physical_inside (h : Annuli.Valid t x y H j) (g : Bool) :
    Inside (physical t x y H j g) := by
  intro u hu i
  rw [physical_eq h] at hu
  obtain ⟨hl,hr,hX,hY⟩ := raw_support h.frame.1 hu
  have hk := div_pos (Annuli.r_pos j) h.hH
  fin_cases i
  · rw [le_div_iff₀ h.ht] at hl
    rw [div_le_iff₀ h.ht] at hr
    change |u 0| < π
    rw [abs_lt]
    constructor <;> linarith only [hl,hr,h.ht,h.ht',pi_gt_three]
  · apply within hX hk (thin h).2
    exact abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  · apply within hY (div_pos hk h.ht) (thin h).1
    rw [GraphPhase.z,abs_neg]
    exact abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩

/-- A concrete integrable torus multiplier for one annulus and one of
    the two consecutive powers. -/
def mult (t x y H : ℝ) (j : ℕ) (g : Bool) (s : Torus) : ℂ :=
  lift (physical t x y H j g) s / (Annuli.r j:ℂ)^Annuli.m j g

theorem mult_integrable (h : Annuli.Valid t x y H j) (g : Bool) :
    Integrable (mult t x y H j g) :=
  ((physical_inside h g).integrable (physical_continuous h g)).div_const _

theorem mult_bound (h : Annuli.Valid t x y H j) (g : Bool) :
    ∃ B : ℝ, ∀ s, ‖mult t x y H j g s‖ ≤ B := by
  obtain ⟨B,hB⟩ := (physical_inside h g).compact.exists_bound_of_continuous
    (physical_continuous h g)
  refine ⟨B/‖(Annuli.r j:ℂ)^Annuli.m j g‖,fun s => ?_⟩
  rw [mult,norm_div]
  exact div_le_div_of_nonneg_right (hB (radians s)) (norm_nonneg _)

/-- The normalized Haar kernel is exactly the counted annular kernel,
    up to the parity factor and the constant (2π)⁻³. -/
theorem mult_kernel (h : Annuli.Valid t x y H j) (g : Bool) (q : Localization.Point) :
    Reconstruction.kernel centered (mult t x y H j g) q =
      (↑(((2*π)^3:ℝ)⁻¹):ℂ) * (Centered.parity q *
        Annuli.K t x y H (Centered.X q) (Centered.Y q) (Centered.d q) j g) := by
  have hc := physical_continuous h g
  have hi := (physical_inside h g).compact
  have hh := Centered.torus_kernel h.ht h.hH (Annuli.r_pos j)
    (show (1/2:ℝ) ≤ 6/5 by norm_num) (l := x) (μ := y)
    (g := raw (Annuli.chart t x y H j) j g) (physical_inside h g).lifted
    (hc.integrable_of_hasCompactSupport hi) q
  have hraw : Reconstruction.kernel centered (lift (physical t x y H j g)) q =
      (↑(((2*π)^3:ℝ)⁻¹):ℂ) * (Centered.parity q *
        Concrete.K (Annuli.chart t x y H j) j g H (Annuli.r j)
          (Centered.X q) (Centered.Y q) (Centered.d q)) := by
    unfold Concrete.K
    rw [h.frame.2.2.2.2.2.1]
    exact hh
  have e (s : Torus) : mult t x y H j g s * character centered s q =
      (lift (physical t x y H j g) s * character centered s q) /
        (Annuli.r j:ℂ)^Annuli.m j g := by rw [mult,div_mul_eq_mul_div]
  unfold Reconstruction.kernel
  simp_rw [e]
  rw [integral_div]
  change Reconstruction.kernel centered (lift (physical t x y H j g)) q / _ = _
  rw [hraw,Annuli.K]
  ring

theorem mult_norm (h : Annuli.Valid t x y H j) (g : Bool) (q : Localization.Point) :
    ‖Reconstruction.kernel centered (mult t x y H j g) q‖ =
      ((2*π)^3)⁻¹ * ‖Annuli.K t x y H (Centered.X q) (Centered.Y q) (Centered.d q) j g‖ := by
  rw [mult_kernel h, norm_mul, norm_mul,Centered.parity_norm,one_mul,
    Complex.norm_of_nonneg (by positivity)]

/-- The full annular sum, now expressed in the Haar kernels of explicit
    integrable multipliers on the centered torus. -/
theorem summed :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x y H : ℝ} {J : ℕ}, Annuli.Valid t x y H J →
      ∀ i b : ℕ, t = AngularCount.tau b → AngularCount.scale H x y b = i →
      ∀ q : Localization.Point,
      (∑ j ∈ Finset.range (J+1),
        (‖Reconstruction.kernel centered (mult t x y H j false) q‖ +
         ‖Reconstruction.kernel centered (mult t x y H j true) q‖)) ≤
        ((2*π)^3)⁻¹ * Annuli.cost C H t (2^i) (Centered.X q) (Centered.Y q) (Centered.d q) := by
  obtain ⟨C,hC,h⟩ := Annuli.summed
  refine ⟨C,hC,?_⟩
  intro t x y H J hv i b ht hi q
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h hv i b ht hi (Centered.X q) (Centered.Y q) (Centered.d q)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hvj := hv.sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [mult_norm hvj,mult_norm hvj,mul_add]

/-- Coordinates of a torus point relative to the regular graph. -/
def theta (t : ℝ) (s : Torus) := radians s 0/t

def U (t x H : ℝ) (s : Torus) :=
  H * (radians s 1 - GraphPhase.w t x (theta t s))

def V (t y H : ℝ) (s : Torus) :=
  (H*t) * (radians s 2 - GraphPhase.z t y (theta t s))

theorem radian_radians (s : Torus) : Centered.radian (radians s) = s := by
  rw [radians,Centered.radian_scale]
  exact (UnitAddTorus.measurableEquivPiIoc corner).symm_apply_apply s

theorem mult_eval (h : Annuli.Valid t x y H j) (g : Bool) (s : Torus) :
    mult t x y H j g s =
      Annuli.multiplier t x y (theta t s) H (U t x H s) (V t y H s) j g := by
  rw [mult,lift,physical_eq h,Centered.ambient,raw,Annuli.multiplier,theta,U,V,theta]
  have hY (z : ℝ) : z/(Annuli.r j/H/t) = H*t*z/Annuli.r j := by
    rw [div_div_eq_mul_div,div_div_eq_mul_div]; ring
  have hX (w : ℝ) : w/(Annuli.r j/H) = H*w/Annuli.r j := by
    rw [div_div_eq_mul_div]; ring
  rw [hY,hX]

def term (t x y H a b : ℝ) (j : ℕ) (g : Bool) (s : Torus) :=
  mult t x y H j g s * ((H:ℂ) *
    Localization.symbol (character centered s) (Localization.weights a b))^Annuli.m j g

theorem term_eval (h : Annuli.Valid t x y H j) (g : Bool) (a b : ℝ) (s : Torus) :
    term t x y H a b j g s =
      Annuli.term t x y (theta t s) H a b (U t x H s) (V t y H s) j g := by
  have hz : Localization.symbol (character centered s) (Localization.weights a b) =
      Annuli.sym t x y (theta t s) H a b (U t x H s) (V t y H s) := by
    have e := Centered.symbol_eq a b (radians s 0) (radians s 1) (radians s 2)
    change Localization.symbol (character centered (Centered.radian (radians s)))
      (Localization.weights a b) = _ at e
    rw [radian_radians] at e
    rw [e,Annuli.sym,U,V,theta, mul_div_cancel₀ _ h.ht.ne',
      mul_div_cancel_left₀ _ h.hH.ne',mul_div_cancel_left₀ _ (mul_pos h.hH h.ht).ne',
      add_sub_cancel,add_sub_cancel]
  rw [term,hz,mult_eval h,Annuli.term]

def band (t x y H a b : ℝ) (J : ℕ) (s : Torus) : ℂ :=
  ∑ j ∈ Finset.range (J+1), (term t x y H a b j false s - term t x y H a b j true s)

/-- The annular identity holds on the whole torus, including outside the
    angular window. Each summand uses the *same* deletion symbol. -/
theorem telescope {J : ℕ} {a b : ℝ} (h : Annuli.Valid t x y H J)
    (hd : 1-a-b = CriticalGeometry.D x y) (he : b-a = CriticalGeometry.E x y)
    (s : Torus) :
    band t x y H a b J s = ↑(SectorGate.cut t (theta t s) *
      SmoothPartition.disk (U t x H s/Annuli.r J) (V t y H s/Annuli.r J)) := by
  by_cases ht : theta t s ∈ Parameters.window
  · refine Eq.trans ?_ (Annuli.telescope h ht hd he (U t x H s) (V t y H s))
    apply Finset.sum_congr rfl
    intro j hj
    have hv := h.sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [term_eval hv,term_eval hv]
  have hz : SectorGate.cut t (theta t s) = 0 := by
    by_contra hn
    obtain ⟨hl,hr⟩ := SectorGate.cut_support hn
    exact ht ⟨by linarith,by linarith⟩
  rw [hz,zero_mul,Complex.ofReal_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have hv := h.sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have h0 (g : Bool) : term t x y H a b j g s = 0 := by
    rw [term,mult_eval hv,Annuli.multiplier]
    have hn : raw (Annuli.chart t x y H j) j g (theta t s)
        (V t y H s/Annuli.r j) (U t x H s/Annuli.r j) = 0 :=
      not_ne_iff.mp fun he => ht (raw_window hv.frame.1 he)
    rw [raw] at hn
    rw [hn,zero_div,zero_mul]
  rw [h0,h0,sub_self]

theorem term_integrable (h : Annuli.Valid t x y H j) (g : Bool) (a b : ℝ) :
    Integrable (term t x y H a b j g) := by
  have hc : Continuous (fun s =>
      ((H:ℂ)*Localization.symbol (character centered s) (Localization.weights a b))^Annuli.m j g) := by
    simp_rw [symbol_formula]
    apply Continuous.pow
    apply Continuous.mul continuous_const
    exact (continuous_const.add (continuous_const.mul (continuous_character _ _))).sub
      ((continuous_character _ _).mul
        (continuous_const.add (continuous_const.mul (continuous_character _ _))))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (mult_integrable h g).mul_bdd hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s => hB s (Set.mem_univ _)))

theorem band_integrable {J : ℕ} (h : Annuli.Valid t x y H J) (a b : ℝ) :
    Integrable (band t x y H a b J) := by
  unfold band
  apply integrable_finsetSum
  intro j hj
  have hv := h.sub (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact (term_integrable hv false a b).sub (term_integrable hv true a b)

theorem band_norm {J : ℕ} {a b : ℝ} (h : Annuli.Valid t x y H J)
    (hd : 1-a-b = CriticalGeometry.D x y) (he : b-a = CriticalGeometry.E x y)
    (s : Torus) : ‖band t x y H a b J s‖ ≤ SectorGate.cut t (theta t s) := by
  obtain ⟨ha,_⟩ := SectorGate.cut_bounds t (theta t s)
  obtain ⟨hl,hr⟩ := SmoothPartition.disk_bounds (U t x H s/Annuli.r J) (V t y H s/Annuli.r J)
  rw [telescope h hd he,Complex.norm_of_nonneg (mul_nonneg ha hl)]
  exact mul_le_of_le_one_right ha hr

theorem band_plateau {J : ℕ} {a b : ℝ} (h : Annuli.Valid t x y H J)
    (hd : 1-a-b = CriticalGeometry.D x y) (he : b-a = CriticalGeometry.E x y)
    (s : Torus) (hu : U t x H s ^ 2 + V t y H s ^ 2 ≤ Annuli.r J ^ 2) :
    band t x y H a b J s = ↑(SectorGate.cut t (theta t s)) := by
  have hr := Annuli.r_pos J
  rw [telescope h hd he,SmoothPartition.disk_one,mul_one]
  rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity),one_mul]
  exact hu

end RadialIntegral
