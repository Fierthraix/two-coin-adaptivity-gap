import EndGeometry

/-! Uniform Fourier estimates for angular end boxes in §4.1.
A smooth partition into two half-turn translates converts each transverse
strip to a single compact profile. Its rescaling extends smoothly to width
zero. Integration by parts on the line gives arbitrary fixed-order decay. -/
noncomputable section
namespace EndKernel
open Real MeasureTheory Reconstruction Localization RadialIntegral
open SmoothPartition EndGeometry SwapRestore Finset
open AngularCount (tau)
open scoped ContDiff Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

def line (g : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ x : ℝ, Rotation.expi (ξ*x) * g x

structure Profile (F : ℝ → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  supp : ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ x : ℝ, 8 < |x| → F r x = 0

variable {F : ℝ → ℝ → ℂ} {r t x : ℝ}

theorem Profile.int (h : Profile F) (hr : r ∈ Set.Ioc (0:ℝ) 1) : Integrable (F r) := by
  have hc : Continuous (F r) := h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (-8) 8) isCompact_Icc
  exact fun x hx => abs_le.mp (le_of_not_gt (fun hh => hx (h.supp _ hr x hh)))

def nextF (F : ℝ → ℝ → ℂ) (r x : ℝ) :=
  fderiv ℝ (Function.uncurry F) (r,x) ((0:ℝ),(1:ℝ))

theorem Profile.deriv (h : Profile F) (r x : ℝ) :
    HasDerivAt (F r) (nextF F r x) x := by
  have hi := (hasDerivAt_const x r).prodMk (hasDerivAt_id' x)
  have hd := h.smooth.differentiable (by simp) (r,x)
  exact HasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (r,t)) x hd.hasFDerivAt hi

theorem Profile.next (h : Profile F) : Profile (nextF F) := by
  refine ⟨?_,?_⟩
  · exact (h.smooth.fderiv_right (by simp : ∞+1 ≤ (∞ : WithTop ℕ∞))).clm_apply
      (contDiff_const (c:=((0:ℝ),(1:ℝ))))
  intro r hr x hx
  have hz : F r =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact h.supp _ hr y hy
  exact (h.deriv r x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hz)

theorem Profile.mass (h : Profile F) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ ξ : ℝ, ‖line (F r) ξ‖ ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod
    (isCompact_Icc (a:=(-8:ℝ)) (b:=8))).exists_bound_of_continuousOn
    h.smooth.continuous.continuousOn
  let H := (Set.Icc (-8:ℝ) 8).indicator (fun _ => B)
  have hi : Integrable H := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine ⟨16*|B|+1,by positivity,?_⟩
  intro r hr ξ
  have he (y : ℝ) : ‖F r y‖ ≤ H y := by
    unfold H
    by_cases hy : y ∈ Set.Icc (-8:ℝ) 8
    · rw [Set.indicator_of_mem hy]
      exact hB (r,y) ⟨Set.Ioc_subset_Icc_self hr,hy⟩
    · rw [Set.indicator_of_notMem hy,h.supp r hr y (lt_of_not_ge (fun hp => hy (abs_le.mp hp))),
        norm_zero]
  unfold line
  apply (norm_integral_le_integral_norm _).trans
  simp only [Rotation.expi,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  apply (integral_mono (h.int hr).norm hi he).trans
  unfold H
  rw [integral_indicator measurableSet_Icc,setIntegral_const,
    Real.volume_real_Icc,smul_eq_mul]
  norm_num
  linarith [le_abs_self B]

theorem Profile.ibp (h : Profile F) (hr : r ∈ Set.Ioc (0:ℝ) 1) (ξ : ℝ) :
    line (nextF F r) ξ = -((ξ:ℂ) * Complex.I) * line (F r) ξ := by
  let E (x : ℝ) := Rotation.expi (ξ*x)
  let c : ℂ := ↑ξ * Complex.I
  have de (x : ℝ) : HasDerivAt E (c * E x) x := by
    have hξ : HasDerivAt (fun y : ℝ => ξ*y) ξ x := by
      simpa using (hasDerivAt_id' x).const_mul ξ
    exact (hξ.ofReal_comp.mul_const Complex.I).cexp.congr_deriv (mul_comm _ _)
  have hm : AEStronglyMeasurable E volume :=
    (continuous_iff_continuousAt.mpr fun x => (de x).continuousAt).aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume, ‖E x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (ξ*x)).le
  have hi := (h.int hr).bdd_mul hm hb
  have hi' : Integrable ((fun x => c * E x) * F r) := by
    simpa only [Pi.mul_def,mul_assoc] using hi.const_mul c
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=E) (u':=fun x => c * E x) (v:=F r) (v':=nextF F r)
    (fun x _ => de x) (fun x _ => h.deriv r x) ((h.next.int hr).bdd_mul hm hb) hi' hi
  simp only [mul_assoc,integral_const_mul] at he
  rw [neg_mul]
  exact he

theorem Profile.decay (h : Profile F) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ ξ : ℝ, |ξ|^k * ‖line (F r) ξ‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    simpa only [pow_zero,one_mul] using h.mass
  | succ k ih =>
    obtain ⟨C,hC,he⟩ := ih h.next
    refine ⟨C,hC,fun r hr ξ => ?_⟩
    have hi := he r hr ξ
    rw [h.ibp hr,norm_mul,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,← mul_assoc,← pow_succ] at hi
    exact hi

theorem Profile.rapid (h : Profile F) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ ξ : ℝ, ‖line (F r) ξ‖ ≤ C/(1+|ξ|)^k := by
  obtain ⟨A,hA,ha⟩ := h.mass
  obtain ⟨B,hB,hb⟩ := h.decay k
  refine ⟨2^k * max A B,by positivity,?_⟩
  intro r hr ξ
  rw [le_div_iff₀ (by positivity),mul_comm]
  rcases le_total |ξ| 1 with ht|ht
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [ht]) k)
      ((ha r hr ξ).trans (le_max_left A B)) (norm_nonneg _) (by positivity)
  · apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [ht] : 1+|ξ| ≤ 2*|ξ|) k)
      (norm_nonneg _)).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hb r hr ξ).trans (le_max_right _ _)) (by positivity)

/-- A partition into a half-turn pair. -/
def W (x : ℝ) := SectorGate.h (x/2) + SectorGate.h (-x/2) - 1

theorem W_eq (x : ℝ) : W x = SectorGate.h (|x|/2) := by
  rcases le_total 0 x with hx|hx
  · rw [W,abs_of_nonneg hx,SectorGate.h_one (show -x/2 ≤ 23/40 by linarith)]
    ring
  · rw [W,abs_of_nonpos hx,SectorGate.h_one (show x/2 ≤ 23/40 by linarith)]
    ring

theorem W_zero (hx : 21/10 ≤ |x|) : W x = 0 := by
  rw [W_eq,SectorGate.h_zero (by linarith only [hx])]

theorem W_smooth : ContDiff ℝ ∞ W :=
  ((SectorGate.h_smooth.comp (contDiff_id.div_const 2)).add
    (SectorGate.h_smooth.comp (contDiff_id.neg.div_const 2))).sub contDiff_const

def sliced (r x : ℝ) := W x * strip r (sin x)

def scaled (r x : ℝ) : ℂ := ↑(W (r*x) * disk (SymbolFamily.S r x) 0)

def longitudinal (_r x : ℝ) : ℂ := ↑(χ x)

theorem sliced_eq (hr : 0 < r) (x : ℝ) : (sliced r (r*x):ℂ) = scaled r x := by
  rw [sliced,strip,scaled,← SymbolFamily.times_S r x,mul_div_cancel_left₀ _ hr.ne']

theorem sliced_inside (h : sliced r x ≠ 0) : |x| < π := by
  have hx : |x| < 21/10 := lt_of_not_ge (fun he => (left_ne_zero_of_mul h) (W_zero he))
  linarith only [hx,pi_gt_three]

theorem sliced_cont (r : ℝ) : Continuous (sliced r) := by
  have hg : ContDiff ℝ ∞ (fun x : ℝ => strip r (sin x)) :=
    disk_comp (contDiff_sin.div_const r) contDiff_const
  exact W_smooth.continuous.mul hg.continuous

theorem longitudinal_profile : Profile longitudinal := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (χ_smooth.comp contDiff_snd),?_⟩
  intro r _ x hx
  rw [longitudinal,χ_zero (show 23/20 ≤ |x| by linarith),Complex.ofReal_zero]

private theorem sine_lower (hx : |x| ≤ 21/10) : |x|/4 ≤ |sin x| := by
  have ht := abs_nonneg x
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hx 2) ht
  have he : |x|/4 ≤ sin |x| := by
    linarith only [ht,hp,sin_ge_sub_cube ht]
  rcases le_total 0 x with hl|hl
  · rw [abs_of_nonneg hl] at he ⊢
    exact he.trans (le_abs_self _)
  · rw [abs_of_nonpos hl,sin_neg] at he
    rw [abs_of_nonpos hl]
    exact he.trans (neg_le_abs _)

theorem scaled_profile : Profile scaled := by
  have hg : ContDiff ℝ ∞ (Function.uncurry SymbolFamily.S) :=
    contDiff_snd.mul (SymbolFamily.sinc_smooth.comp (contDiff_fst.mul contDiff_snd))
  refine ⟨Complex.ofRealCLM.contDiff.comp
    ((W_smooth.comp (contDiff_fst.mul contDiff_snd)).mul (disk_comp hg contDiff_const)),?_⟩
  intro r hr x hx
  rw [← sliced_eq hr.1,sliced]
  rcases le_total (21/10) |r*x| with hu|hu
  · rw [W_zero hu,zero_mul,Complex.ofReal_zero]
  · have hs : 2*r ≤ |sin (r*x)| := by
      apply le_trans _ (sine_lower hu)
      rw [abs_mul,abs_of_pos hr.1]
      linarith only [mul_lt_mul_of_pos_left hx hr.1]
    rw [strip_zero hr.1 hs,mul_zero,Complex.ofReal_zero]

open ParityPatch (wrap wrap_eq wrap_add wrap_sub principal radians_angle)

theorem strip_neg (r x : ℝ) : strip r (-x) = strip r x := by
  rw [strip,strip,neg_div,disk,disk,neg_sq]

private theorem half_wrap (hx : x ∈ Set.Ioc (-π) π) :
    |wrap (x+π)| = π-|x| ∧ sin (wrap (x+π)) = -sin x := by
  obtain ⟨hl,hu⟩ := hx
  rcases le_total x 0 with hes|hes
  · rw [wrap_eq (by constructor <;> linarith [pi_pos]),abs_of_nonneg (by linarith : 0 ≤ x+π),
      abs_of_nonpos hes,sin_add_pi]
    exact ⟨by ring,rfl⟩
  rcases eq_or_lt_of_le hes with he|he
  · rw [← he,zero_add,wrap_eq ⟨by linarith [pi_pos],le_rfl⟩,
      abs_of_pos pi_pos,abs_zero,sub_zero,sin_pi,sin_zero,neg_zero]
    exact ⟨rfl,rfl⟩
  rw [← wrap_sub,show x+π-2*π = x-π by ring,
    wrap_eq (by constructor <;> linarith [pi_pos]),abs_of_nonpos (sub_nonpos.mpr hu),
    abs_of_pos he,sin_sub_pi]
  exact ⟨by ring,rfl⟩

theorem sliced_sum (r : ℝ) (hx : x ∈ Set.Ioc (-π) π) :
    (∑ i ∈ range 2, sliced r (wrap (x+i*π))) = strip r (sin x) := by
  obtain ⟨h₁,h₂⟩ := half_wrap hx
  have he : W x + W (wrap (x+π)) = 1 := by
    rw [W_eq,W_eq,h₁,sub_div,SectorGate.h_symm]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,zero_mul,add_zero,
    Nat.cast_one,one_mul,wrap_eq hx]
  rw [sliced,sliced,h₂,strip_neg,← add_mul,he,one_mul]

/-- The local compact product before the two transverse periodizations. -/
def raw (n : ℕ) (r t : ℝ) (a : Centered.Angles) : ℂ :=
  ↑(edge n (a 0) * sliced r (a 1) * sliced t (a 2))

theorem raw_inside (n : ℕ) (r t : ℝ) : Inside (raw n r t) := by
  intro a ha i
  have hh : edge n (a 0) * sliced r (a 1) * sliced t (a 2) ≠ 0 := by
    intro h
    exact ha (by rw [raw,h,Complex.ofReal_zero])
  fin_cases i
  · have hz := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
    have he : |a 0| < 23/20*tau n := lt_of_not_ge (fun h => hz (edge_zero h))
    exact he.trans (by linarith only [tau_le_one n,pi_gt_three])
  · exact sliced_inside (left_ne_zero_of_mul hh |> right_ne_zero_of_mul)
  · exact sliced_inside (right_ne_zero_of_mul hh)

theorem raw_cont (n : ℕ) (r t : ℝ) : Continuous (raw n r t) :=
  Complex.continuous_ofReal.comp ((((edge_smooth n).continuous.comp (continuous_apply 0)).mul
    ((sliced_cont r).comp (continuous_apply 1))).mul ((sliced_cont t).comp (continuous_apply 2)))

theorem raw_four (n : ℕ) (r t : ℝ) (s : Torus) :
    four (lift (raw n r t)) s =
    ↑(edge n (radians s 0) * strip r (sin (radians s 1)) * strip t (sin (radians s 2))) := by
  have hh (i j : ℕ) :
      radians (shift 0 i j s) = ![radians s 0,wrap (radians s 1+i*π),wrap (radians s 2+j*π)] := by
    have he : Centered.angle (radians s 0) (radians s 1) (radians s 2) = s := radian_radians s
    rw [← he,shift_angle,radians_angle,he,Int.cast_zero,zero_mul,add_zero,
      wrap_eq (principal s 0),Int.cast_natCast,Int.cast_natCast]
  rw [← sliced_sum r (principal s 1),← sliced_sum t (principal s 2),
    mul_sum (a:=edge n _),sum_mul]
  simp only [four,lift,raw,hh,mul_sum,Complex.ofReal_sum]
  rfl

/-- Turn the second sine strip into a cosine strip. -/
def translate (s : Torus) := s + Centered.angle 0 0 (π/2)

theorem translate_mp : MeasurePreserving translate volume volume :=
  measurePreserving_add_right volume _

theorem translate_angle (T w z : ℝ) :
    translate (Centered.angle T w z) = Centered.angle T w (z+π/2) := by
  rw [translate,add_angle,add_zero,add_zero]

theorem translate_char (s : Torus) (q : Point) :
    character centered (translate s) q =
      Rotation.expi (Centered.Y q*(π/2)) * character centered s q := by
  obtain ⟨T,w,z,rfl⟩ := angle_onto s
  rw [translate_angle,Centered.character_eq,Centered.character_eq,mul_left_comm,
    Rotation.expi_add,show 2*T*Centered.d q+Centered.X q*w+Centered.Y q*(z+π/2) =
      Centered.Y q*(π/2)+(2*T*Centered.d q+Centered.X q*w+Centered.Y q*z) by ring]

private theorem sin_wrap (hx : x ∈ Set.Ioc (-π) π) : sin (wrap (x+π/2)) = cos x := by
  rcases le_or_gt (x+π/2) π with h|h
  · rw [wrap_eq ⟨by linarith only [hx.1,pi_pos],h⟩,sin_add_pi_div_two]
  rw [← wrap_sub,wrap_eq (by constructor <;> linarith only [hx.2,h,pi_pos]),
    sin_sub_two_pi,sin_add_pi_div_two]

theorem rect_eq (n : ℕ) (r t : ℝ) :
    rect n r t = four (lift (raw n r t)) ∘ translate := by
  funext s
  have he : Centered.angle (radians s 0) (radians s 1) (radians s 2) = s := radian_radians s
  have h : radians (translate s) = ![radians s 0,radians s 1,wrap (radians s 2+π/2)] := by
    rw [← he,translate_angle,radians_angle,he,wrap_eq (principal s 0),wrap_eq (principal s 1)]
  rw [Function.comp_apply,raw_four,h]
  change _ = ((edge n (radians s 0) * strip r (sin (radians s 1)) *
    strip t (sin (wrap (radians s 2+π/2))) : ℝ):ℂ)
  rw [sin_wrap (principal s 2),rect,box,mul_assoc]

theorem rect_integrable (n : ℕ) (r t : ℝ) : Integrable (rect n r t) := by
  rw [rect_eq]
  exact translate_mp.integrable_comp_of_integrable
    (four_integrable ((raw_inside n r t).integrable (raw_cont n r t)))

theorem localEnd_integrable (n : ℕ) (a b : ℝ) : Integrable (localEnd n a b) := by
  rw [funext (localEnd_eq n a b)]
  exact ((rect_integrable _ _ _).add (rect_integrable _ _ _)).sub (rect_integrable _ _ _)

theorem ends_integrable (n : ℕ) (a b : ℝ) : Integrable (ends n a b) := by
  refine integrable_finsetSum (range 4)
    (f:=fun i => localEnd n a b ∘ Sectors.quarter (-(i:ℤ))) ?_
  intro i _
  exact (Sectors.quarter_transport (-(i:ℤ))).mp.integrable_comp_of_integrable
    (localEnd_integrable n a b)

theorem translate_norm (M : Torus → ℂ) (q : Point) :
    ‖Reconstruction.kernel centered (M ∘ translate) q‖ =
      ‖Reconstruction.kernel centered M q‖ := by
  have he := integral_add_right_eq_self (μ:=volume)
    (fun s => M s * character centered s q) (Centered.angle 0 0 (π/2))
  change (∫ s, M (translate s) * character centered (translate s) q) = _ at he
  simp_rw [translate_char,mul_left_comm (M (translate _))] at he
  rw [integral_const_mul] at he
  unfold Reconstruction.kernel
  rw [← he,norm_mul,Rotation.expi,Complex.norm_exp_ofReal_mul_I,one_mul]
  rfl

theorem four_kernel {M : Torus → ℂ} (hM : Integrable M) (q : Point) :
    Reconstruction.kernel centered (four M) q =
      4 * Reconstruction.kernel centered M q := by
  have he := four_restore hM {0} (fun _ => 1) q
  rw [convolution _ _ _ _ (four_integrable hM),convolution _ _ _ _ hM] at he
  simpa using he

theorem rect_norm (n : ℕ) (r t : ℝ) (q : Point) :
    ‖Reconstruction.kernel centered (rect n r t) q‖ =
      4 * ‖Reconstruction.kernel centered (lift (raw n r t)) q‖ := by
  rw [rect_eq,translate_norm,
    four_kernel ((raw_inside n r t).integrable (raw_cont n r t)),norm_mul,
    show ‖(4:ℂ)‖ = 4 from Complex.norm_ofNat _]

theorem line_rescale (g : ℝ → ℂ) (hr : 0 < r) (ξ : ℝ) :
    line g ξ = (r:ℂ) * line (fun x => g (r*x)) (r*ξ) := by
  have he := RadialIntegral.line (fun x => Rotation.expi ((r*ξ)*x)*g (r*x)) 0 hr
  simp only [sub_zero,mul_div_cancel₀ _ hr.ne',
    show ∀ x, r*ξ*(x/r) = ξ*x from fun x => by field_simp] at he
  exact he

theorem line_edge (n : ℕ) (ξ : ℝ) :
    line (fun x => (edge n x:ℂ)) ξ = (tau n:ℂ) * line (longitudinal (tau n)) (tau n*ξ) := by
  rw [line_rescale _ (tau_pos n)]
  simp only [edge_eq,mul_div_cancel_left₀ _ (tau_pos n).ne']
  rfl

theorem line_sliced (hr : 0 < r) (ξ : ℝ) :
    line (fun x => (sliced r x:ℂ)) ξ = (r:ℂ) * line (scaled r) (r*ξ) := by
  rw [line_rescale _ hr]
  simp only [sliced_eq hr]

theorem raw_kernel (n : ℕ) (r t : ℝ) (q : Point) :
    Reconstruction.kernel centered (lift (raw n r t)) q =
      (↑(((2*π)^3:ℝ)⁻¹):ℂ) * (Centered.parity q *
       line (fun x => (edge n x:ℂ)) (2*Centered.d q) *
       line (fun x => (sliced t x:ℂ)) (Centered.Y q) *
       line (fun x => (sliced r x:ℂ)) (Centered.X q)) := by
  have hu := raw_inside n r t
  have hi : Integrable (raw n r t) := (raw_cont n r t).integrable_of_hasCompactSupport hu.compact
  have hw := hi.mul_bdd ((continuous_character centered q).comp
    Centered.radian_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (character_unit centered (Centered.radian u) q).le)
  simp only [Function.comp_apply] at hw
  rw [hu.lifted.kernel,Centered.iterated hw]
  have he (T z w : ℝ) :
      raw n r t ![T,w,z] * character centered (Centered.radian ![T,w,z]) q =
        Centered.parity q * (Rotation.expi (2*Centered.d q*T) * ↑(edge n T)) *
        (Rotation.expi (Centered.Y q*z) * ↑(sliced t z)) *
        (Rotation.expi (Centered.X q*w) * ↑(sliced r w)) := by
    change ((edge n T * sliced r w * sliced t z:ℝ):ℂ) *
      character centered (Centered.angle T w z) q = _
    rw [Centered.character_eq,← Rotation.expi_add,← Rotation.expi_add,
      show 2*T*Centered.d q = 2*Centered.d q*T by ring]
    push_cast
    ring
  simp only [he,integral_const_mul,integral_mul_const,line]

theorem rect_formula (n : ℕ) (hr : 0 < r) (ht : 0 < t) (q : Point) :
    ‖Reconstruction.kernel centered (rect n r t) q‖ =
    4*((2*π)^3)⁻¹ * tau n * r * t *
      (‖line (longitudinal (tau n)) (tau n * (2*Centered.d q))‖ *
       ‖line (scaled r) (r*Centered.X q)‖ * ‖line (scaled t) (t*Centered.Y q)‖) := by
  rw [rect_norm,raw_kernel,line_edge,line_sliced ht,line_sliced hr]
  simp only [norm_mul,Centered.parity_norm,Complex.norm_of_nonneg (tau_pos n).le,
    Complex.norm_of_nonneg hr.le,Complex.norm_of_nonneg ht.le,
    Complex.norm_of_nonneg (show (0:ℝ) ≤ ((2*π)^3)⁻¹ by positivity)]
  ring

/-- Product decay at an arbitrary integer order. The constant is independent
of the longitudinal scale and both transverse widths. -/
theorem bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {r t : ℝ}, 0 < r → r ≤ 1 → 0 < t → t ≤ 1 →
      ∀ q : Point, ‖Reconstruction.kernel centered (rect n r t) q‖ ≤
        C * tau n * r * t / ((1+tau n*|Centered.d q|)^k *
          (1+r*|Centered.X q|)^k * (1+t*|Centered.Y q|)^k) := by
  obtain ⟨A,hA,ha⟩ := longitudinal_profile.rapid k
  obtain ⟨B,hB,hb⟩ := scaled_profile.rapid k
  refine ⟨4*((2*π)^3)⁻¹*A*B*B,by positivity,?_⟩
  intro n r t hr hr' ht ht' q
  have hh := tau_pos n
  have hl := ha (tau n) ⟨hh,tau_le_one n⟩ (tau n*(2*Centered.d q))
  have hx := hb r ⟨hr,hr'⟩ (r*Centered.X q)
  have hy := hb t ⟨ht,ht'⟩ (t*Centered.Y q)
  rw [abs_mul,abs_of_pos hr] at hx
  rw [abs_mul,abs_of_pos ht] at hy
  rw [abs_mul,abs_of_pos hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hl
  have hz := hl.trans (div_le_div_of_nonneg_left hA.le (by positivity)
    (pow_le_pow_left₀ (by positivity)
    (show 1+tau n*|Centered.d q| ≤ 1+tau n*(2*|Centered.d q|) by
      linarith only [mul_nonneg hh.le (abs_nonneg (Centered.d q))]) k))
  rw [rect_formula n hr ht]
  have hu := mul_le_mul (mul_le_mul hz hx (norm_nonneg _) (by positivity)) hy
    (norm_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 4*((2*π)^3)⁻¹ * tau n * r * t)).trans
  exact le_of_eq (by rw [div_mul_div_comm,div_mul_div_comm,← mul_div_assoc]; ring)

/-- All four angular translates give the same complex reconstruction. -/
theorem restore_ends (n : ℕ) (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (ends n a b) s f x = 4 * restore centered (localEnd n a b) s f x := by
  have hi (i : ℕ) := BandRestore.integrable_weighted
    ((Sectors.quarter_transport (-(i:ℤ))).mp.integrable_comp_of_integrable
      (localEnd_integrable n a b)) s f x
  calc
    _ = ∑ i ∈ range 4, restore centered (localEnd n a b ∘ Sectors.quarter (-(i:ℤ))) s f x := by
      unfold restore ends
      simp only [sum_mul]
      exact integral_finsetSum (range 4) (fun i _ => hi i)
    _ = _ := by
      simp only [Sectors.restore_quarter,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem decompose (n : ℕ) (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (ends n a b) s f x‖ ≤ 4 * (
      ‖restore centered (rect n (16*tau n) (width (tau n) (b-a))) s f x‖ +
      ‖restore centered (rect n (width (tau n) (1-a-b)) (16*tau n)) s f x‖ +
      ‖restore centered (rect n (16*tau n) (16*tau n)) s f x‖) := by
  rw [restore_ends,norm_mul,show ‖(4:ℂ)‖ = 4 from Complex.norm_ofNat _]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi (r t : ℝ) := BandRestore.integrable_weighted (rect_integrable n r t) s f x
  have h₁ := hi (16*tau n) (width (tau n) (b-a))
  have h₂ := hi (width (tau n) (1-a-b)) (16*tau n)
  have h₃ := hi (16*tau n) (16*tau n)
  unfold restore
  simp only [localEnd_eq,sub_mul,add_mul]
  have hsub := integral_sub (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hsub
  rw [hsub,integral_add h₁ h₂]
  exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

end EndKernel

