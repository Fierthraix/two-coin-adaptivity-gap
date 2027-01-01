import Reconstruction
import CriticalGeometry
import GraphPhase
import Oscillatory
import Longitudinal

/-! The centered torus chart in radians, the critical graph coordinates,
and the two transverse Fourier factors. The displacement is target minus
source, as in Reconstruction.convolution. -/
noncomputable section
namespace Centered
open Real Localization Reconstruction MeasureTheory

/-- T,w,z are angles in radians. Torus coordinates use turns. -/
def angle (T w z : ℝ) : Torus := turns ![T/(2*π),w/(2*π),z/(2*π)]
def d (y : Point) : ℝ := y.1
def X (y : Point) : ℝ := 2*((y.2.1:ℝ)-y.2.2-y.1)
def Y (y : Point) : ℝ := 2*((y.2.1:ℝ)+y.2.2)
def parity (y : Point) : ℂ := Rotation.expi (((y.2.1:ℝ)+y.2.2)*π)

theorem parity_norm (y : Point) : ‖parity y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem character_eq (T w z : ℝ) (y : Point) :
    character centered (angle T w z) y =
      parity y * Rotation.expi (2*T*d y+X y*w+Y y*z) := by
  rw [angle,character_centered,parity,Rotation.expi_add,Rotation.expi]
  congr 1
  simp [d,X,Y]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- The deletion symbol on the centered cover, with the translation
by half turns included in the two spatial coordinates. -/
theorem symbol_eq (a b T w z : ℝ) :
    Localization.symbol (character centered (angle T w z)) (weights a b) =
      CriticalGeometry.pulled a b T w z := by
  have h₁ : character centered (angle T w z) (0,1,0) =
      Rotation.expi (2*(z+w+π/2)) := by
    rw [character_eq,parity,Rotation.expi_add]
    apply congrArg Rotation.expi
    norm_num [d,X,Y]
    ring
  have h₂ : character centered (angle T w z) (-1,0,0) =
      Rotation.expi (-(2*T-(z+w+π/2)+(z-w+π/2))) := by
    rw [character_eq,parity,Rotation.expi_add]
    apply congrArg Rotation.expi
    norm_num [d,X,Y]
    ring
  have h₃ : character centered (angle T w z) (0,0,1) =
      Rotation.expi (2*(z-w+π/2)) := by
    rw [character_eq,parity,Rotation.expi_add]
    apply congrArg Rotation.expi
    norm_num [d,X,Y]
    ring
  rw [symbol_formula,h₁,h₂,h₃]
  rfl

/-- Graph coordinates. The variables are in the same order as the nested
integrals in Oscillatory.plane, namely the z direction then the w direction. -/
def graph (τ l μ k θ t s : ℝ) : Torus :=
  angle (τ*θ) (GraphPhase.w τ l θ+k*s) (GraphPhase.z τ μ θ+k*(t/τ))

def φ (τ l μ : ℝ) (y : Point) := GraphPhase.phase τ l μ (X y) (Y y) (d y)

theorem graph_character (τ l μ k θ t s : ℝ) (y : Point) :
    character centered (graph τ l μ k θ t s) y =
      parity y * Rotation.expi (φ τ l μ y θ) *
        Rotation.expi (k*(Y y/τ)*t) * Rotation.expi (k*X y*s) := by
  rw [graph,character_eq,mul_assoc (parity y),mul_assoc (parity y),
    Rotation.expi_add,Rotation.expi_add]
  congr 2
  unfold φ GraphPhase.phase
  ring

theorem graph_symbol {k : ℝ} (hk : k ≠ 0) (a b τ l μ θ t s : ℝ) :
    Localization.symbol (character centered (graph τ l μ k θ t s)) (weights a b) =
      (k:ℂ) * CriticalGeometry.scaled a b (τ*θ) τ l μ k s t 0 0 0 := by
  rw [graph,symbol_eq,CriticalGeometry.scaled,mul_div_cancel₀ _ (by exact_mod_cast hk)]
  simp only [zero_mul,add_zero]
  rfl

theorem parity_eq (y : Point) : parity y = (-1:ℂ)^(y.2.1+y.2.2) := by
  rw [parity,Rotation.expi,show (((((y.2.1:ℝ)+y.2.2)*π):ℝ):ℂ)*Complex.I =
      (((y.2.1+y.2.2:ℤ):ℂ))*((π:ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem graph_wave (τ l μ k θ t s : ℝ) (y : Point) (g : ℝ → ℝ → ℂ) :
    g t s * character centered (graph τ l μ k θ t s) y =
      parity y * Rotation.expi (φ τ l μ y θ) *
        Oscillatory.wave g (k*X y) (k*(Y y/τ)) (t,s) := by
  rw [graph_character]
  simp only [Oscillatory.wave,Rotation.expi]
  ring

theorem graph_plane (τ l μ k θ : ℝ) (y : Point) (g : ℝ → ℝ → ℂ) :
    (∫ t : ℝ, ∫ s : ℝ, g t s * character centered (graph τ l μ k θ t s) y) =
      parity y * Rotation.expi (φ τ l μ y θ) * Oscillatory.plane g (k*X y) (k*(Y y/τ)) := by
  simp_rw [graph_wave]
  rw [Oscillatory.plane,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [Oscillatory.wave]
  rw [integral_const_mul,integral_const_mul]

abbrev Profile := ℝ → ℝ → ℝ → ℂ

/-- Integrating the oscillation in the graph variables gives the standard
kernel including the factor (r/H)². -/
theorem graph_kernel (τ l μ H r a b : ℝ) (y : Point) (g : Profile) :
    ((r^2/H^2:ℝ):ℂ) * (∫ θ in a..b, ∫ t : ℝ, ∫ s : ℝ,
      g θ t s * character centered (graph τ l μ (r/H) θ t s) y) =
    parity y * Longitudinal.kernel H r a b (GraphPhase.phase τ l μ (X y) (Y y) (d y))
      (fun θ => Oscillatory.plane (g θ) ((r/H)*X y) ((r/H)*(Y y/τ))) := by
  simp_rw [graph_plane, mul_assoc (parity y)]
  rw [intervalIntegral.integral_const_mul,Longitudinal.kernel,mul_left_comm]
  rfl

private theorem translate_scale {k : ℝ} (hk : 0 < k) (c : ℝ) (f : ℝ → ℂ) :
    (∫ x : ℝ, f x) = (k:ℂ) * ∫ t : ℝ, f (c+k*t) := by
  have h := Measure.integral_comp_mul_left (fun x => f (c+x)) k
  simp only [integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hk),Complex.real_smul] at h
  rw [h, Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hk.ne'),one_mul]

/-- The triangular change in the order T,z,w. Its absolute Jacobian is
τ times k/τ times k, exactly k². This is an identity of iterated integrals. -/
theorem change {τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k)
    (l μ a b : ℝ) (f : Profile) :
    (∫ T in τ*a..τ*b, ∫ z : ℝ, ∫ w : ℝ, f T z w) =
    ((k^2:ℝ):ℂ) * ∫ θ in a..b, ∫ t : ℝ, ∫ s : ℝ, f (τ*θ)
      (GraphPhase.z τ μ θ + k*(t/τ)) (GraphPhase.w τ l θ + k*s) := by
  have e := intervalIntegral.integral_comp_mul_left (a:=a) (b:=b)
    (fun T => ∫ z : ℝ, ∫ w : ℝ, f T z w) hτ.ne'
  rw [Complex.real_smul,Complex.ofReal_inv] at e
  have ht : (τ:ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  replace e := congrArg (fun z : ℂ => (τ:ℂ)*z) e
  rw [mul_inv_cancel_left₀ ht] at e
  rw [← e]
  have hθ (θ : ℝ) :
      (∫ z : ℝ, ∫ w : ℝ, f (τ*θ) z w) =
      ((k/τ:ℝ):ℂ) * ((k:ℂ) * ∫ t : ℝ, ∫ s : ℝ, f (τ*θ)
        (GraphPhase.z τ μ θ + k*(t/τ)) (GraphPhase.w τ l θ + k*s)) := by
    rw [translate_scale (div_pos hk hτ) (GraphPhase.z τ μ θ)
      (fun z => ∫ w : ℝ, f (τ*θ) z w), ← integral_const_mul (k:ℂ)]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [show k/τ*t = k*(t/τ) by ring]
    exact translate_scale hk (GraphPhase.w τ l θ) _
  simp_rw [hθ]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  push_cast
  field_simp

/-- Evaluate a graph-local profile at ambient real angles. -/
def ambient (τ l μ k : ℝ) (g : Profile) : Profile := fun T z w =>
  g (T/τ) ((z-GraphPhase.z τ μ (T/τ))/(k/τ)) ((w-GraphPhase.w τ l (T/τ))/k)

theorem ambient_graph {τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k)
    (l μ θ t s : ℝ) (g : Profile) :
    ambient τ l μ k g (τ*θ) (GraphPhase.z τ μ θ + k*(t/τ))
      (GraphPhase.w τ l θ + k*s) = g θ t s := by
  rw [ambient,mul_div_cancel_left₀ _ hτ.ne',add_sub_cancel_left,add_sub_cancel_left,
    mul_div_cancel_left₀ _ hk.ne',show k*(t/τ)/(k/τ) = t by field_simp]

theorem ambient_kernel {τ H r : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hr : 0 < r)
    (l μ a b : ℝ) (y : Point) (g : Profile) :
    (∫ T in τ*a..τ*b, ∫ z : ℝ, ∫ w : ℝ, ambient τ l μ (r/H) g T z w *
      character centered (angle T w z) y) =
    parity y * Longitudinal.kernel H r a b (GraphPhase.phase τ l μ (X y) (Y y) (d y))
      (fun θ => Oscillatory.plane (g θ) ((r/H)*X y) ((r/H)*(Y y/τ))) := by
  rw [change hτ (div_pos hr hH) l μ a b,div_pow]
  simp_rw [ambient_graph hτ (div_pos hr hH)]
  exact graph_kernel τ l μ H r a b y g

abbrev Angles := Fin 3 → ℝ

/-- In coordinates T,w,z a product-volume integral may be taken in the
order T,z,w matching the transverse plane integral. -/
theorem iterated {f : Angles → ℂ} (hf : Integrable f) :
    (∫ u, f u) = ∫ T : ℝ, ∫ z : ℝ, ∫ w : ℝ, f ![T,w,z] := by
  let m := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have hm : MeasurePreserving m volume volume :=
    MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove _ _)
  have he : MeasurePreserving e volume volume :=
    MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ)
  have h1 : Integrable (f ∘ m) (volume.prod volume) :=
    (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← hm.integral_comp' f]
  refine (integral_prod (f ∘ m) h1).trans ?_
  apply integral_congr_ae
  filter_upwards [h1.prod_right_ae] with T hT
  let g := fun v : Fin 2 → ℝ => f (m (T,v))
  have h2 : Integrable (g ∘ e) (volume.prod volume) :=
    (he.integrable_comp hT.aestronglyMeasurable).mpr hT
  change (∫ v, g v) = _
  rw [← he.integral_comp' g]
  refine (integral_prod_symm (g ∘ e) h2).trans ?_
  have eq (w z : ℝ) : m (T,e (w,z)) = ![T,w,z] := by
    funext i
    fin_cases i <;> rfl
  simp only [Function.comp_apply,g,eq]

def cube (α : Angles) : Set Angles :=
  {x | ∀ i, x i ∈ Set.Ioc (α i) (α i + 1)}

/-- A multiplier represented by a single real patch supported in a translated
fundamental cube. α is the corner in turns and f is expressed in radians. -/
def Lift (α : Angles) (M : Torus → ℂ) (f : Angles → ℂ) : Prop :=
  ∀ u : Angles, (cube α).indicator (fun t => M (turns t)) u = f ((2*π) • u)

def radian (u : Angles) := angle (u 0) (u 1) (u 2)

theorem radian_scale (u : Angles) : radian ((2*π) • u) = turns u := by
  have hπ : 2*π ≠ 0 := by positivity
  unfold radian angle
  apply congrArg turns
  funext i
  fin_cases i <;> simp [mul_div_cancel_left₀ _ hπ]

theorem radian_continuous : Continuous radian := by
  apply continuous_pi
  intro i
  unfold radian angle turns
  fin_cases i <;> simp <;> fun_prop

theorem Lift.kernel {α : Angles} {M : Torus → ℂ} {f : Angles → ℂ} (h : Lift α M f)
    (y : Point) :
    Reconstruction.kernel centered M y =
      ((((2*π)^3:ℝ)⁻¹:ℝ):ℂ) *
        ∫ u : Angles, f u * character centered (radian u) y := by
  let G (t : Torus) := M t * character centered t y
  have hcube : MeasurableSet (cube α) := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have h1 (u) : (cube α).indicator (fun t => G (turns t)) u =
      f ((2*π) • u) * character centered (radian ((2*π) • u)) y := by
    rw [radian_scale,← h]
    by_cases hu : u ∈ cube α
    · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,zero_mul]
  have hc := UnitAddTorus.integral_preimage G α
  change _ = ∫ u in cube α, G (turns u) at hc
  rw [← integral_indicator hcube] at hc
  have he := Measure.integral_comp_smul (volume : Measure Angles)
    (fun u => f u * character centered (radian u) y) (2*π)
  rw [Module.finrank_pi,Fintype.card_fin,abs_of_pos (by positivity),Complex.real_smul] at he
  simp_rw [h1] at hc
  exact hc.trans he

/-- The angular support in T is stated as a half-open interval for exact
agreement with the interval integral. -/
def patch (τ l μ k a b : ℝ) (g : Profile) (u : Angles) : ℂ :=
  (Set.Ioc (τ*a) (τ*b)).indicator
    (fun T => ambient τ l μ k g T (u 2) (u 1)) (u 0)

/-- The torus coefficient equals the graph kernel times the parity phase
and the constant (2π)⁻³. There is no multiplicity factor for this cover. -/
theorem torus_kernel {τ H r a b : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hr : 0 < r)
    (hab : a ≤ b) {l μ : ℝ} {g : Profile} {α : Angles} {M : Torus → ℂ}
    (hl : Lift α M (patch τ l μ (r/H) a b g))
    (hi : Integrable (patch τ l μ (r/H) a b g)) (y : Point) :
    Reconstruction.kernel centered M y =
      ((((2*π)^3:ℝ)⁻¹:ℝ):ℂ) * (parity y *
        Longitudinal.kernel H r a b (GraphPhase.phase τ l μ (X y) (Y y) (d y))
        (fun θ => Oscillatory.plane (g θ) ((r/H)*X y) ((r/H)*(Y y/τ)))) := by
  have hw := hi.mul_bdd ((continuous_character centered y).comp
    radian_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (character_unit centered (radian u) y).le)
  rw [hl.kernel,← ambient_kernel hτ hH hr,intervalIntegral.integral_of_le
    (mul_le_mul_of_nonneg_left hab hτ.le),← integral_indicator measurableSet_Ioc]
  congr 1
  refine (iterated hw).trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro T
  dsimp only [patch,Function.comp_apply,radian]
  by_cases h : T ∈ Set.Ioc (τ*a) (τ*b)
  · simp [h]
  · simp [h]

theorem torus_norm {τ H r a b : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hr : 0 < r)
    (hab : a ≤ b) {l μ : ℝ} {g : Profile} {α : Angles} {M : Torus → ℂ}
    (hl : Lift α M (patch τ l μ (r/H) a b g))
    (hi : Integrable (patch τ l μ (r/H) a b g)) (y : Point) :
    ‖Reconstruction.kernel centered M y‖ =
      ((2*π)^3)⁻¹ *
        ‖Longitudinal.kernel H r a b (GraphPhase.phase τ l μ (X y) (Y y) (d y))
          (fun θ => Oscillatory.plane (g θ) ((r/H)*X y) ((r/H)*(Y y/τ)))‖ := by
  rw [torus_kernel hτ hH hr hab hl hi, norm_mul, norm_mul,parity_norm,one_mul,
    Complex.norm_of_nonneg (by positivity)]

end Centered

