import SectorGate
import Centered
import MatchedRoot
import UniformBox
import UniformJet
import SymbolFamily

/-!
Noncritical regular graphs, §4.3. Replace the variable Jacobian coordinates
by a fixed shear on each arc. The two transverse coordinates at frequency
scale S are S*(ξ δw, p δw + y δz), where x = λ, y = μ, τ = ξ y,
and p = D y / E. Thus the determinant is S²τ and the dual frequencies
are constant along the arc. The shift direction is chosen using the
curvature in these coordinates.
-/
noncomputable section
namespace Noncritical
open Real CriticalGeometry Longitudinal Oscillatory
open scoped ContDiff


abbrev Param := ℝ × ℝ × ℝ

def box : Set Param :=
  Set.Icc 0 (9/10) ×ˢ Set.Icc 0 (9/10) ×ˢ Set.Icc 0 1

theorem boxCompact : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

def x (p : Param) := p.1
def y (p : Param) := p.2.1
def ξ (p : Param) := p.2.2
def τ (p : Param) := y p * ξ p
def shear (p : Param) := x p * (1-y p^2) / (1-x p^2)

def s (p : Param) (t : ℝ) := SymbolFamily.S (τ p) t
def c (p : Param) (t : ℝ) := cos (τ p*t)
def A (p : Param) (t : ℝ) := (c p t^2 + x p^2*(τ p*s p t)^2)^2
def B' (p : Param) (t : ℝ) := ((ξ p*s p t)^2 + c p t^2)^2

def U (p : Param) (t : ℝ) := ξ p*y p^2*x p*(1-x p^2)/A p t
def V (p : Param) (t : ℝ) := (1-y p^2)*(y p^2*x p^2/A p t - 1/B' p t)
def e₁ (p : Param) (t : ℝ) := U p t / length (U p t) (V p t)
def e₂ (p : Param) (t : ℝ) := V p t / length (U p t) (V p t)
def size (p : Param) (t : ℝ) := 2*s p t*c p t * length (U p t) (V p t)

variable {p : Param} {t : ℝ}

theorem rates (hp : p ∈ box) : x p ∈ Set.Icc 0 (9/10) ∧ y p ∈ Set.Icc 0 (9/10) ∧
    ξ p ∈ Set.Icc 0 1 ∧ τ p ∈ Set.Icc 0 1 := by
  have hy : y p ∈ Set.Icc 0 (9/10) := hp.2.1
  have hξ : ξ p ∈ Set.Icc 0 1 := hp.2.2
  exact ⟨hp.1,hy,hξ,mul_nonneg hy.1 hξ.1,
    (mul_le_of_le_one_right hy.1 hξ.2).trans (by linarith only [hy.2])⟩

theorem gaps (hp : p ∈ box) :
    0 < 1-x p^2 ∧ 0 < 1-y p^2 ∧ y p^2*x p^2 < 1 := by
  obtain ⟨hx,hy,_⟩ := rates hp
  have h₁ := pow_le_pow_left₀ hx.1 hx.2 2
  have h₂ := pow_le_pow_left₀ hy.1 hy.2 2
  exact ⟨by linarith,by linarith,by linarith only [mul_le_mul h₂ h₁ (sq_nonneg _) (by norm_num)]⟩

theorem positive (hp : p ∈ box) (ht : t ∈ Parameters.window) : 0 < s p t ∧ 0 < c p t := by
  obtain ⟨hs,_,hc⟩ := Parameters.trig (rates hp).2.2.2 ht
  refine ⟨?_,by unfold c; linarith⟩
  rcases eq_or_lt_of_le (rates hp).2.2.2.1 with he|hτ
  · simpa [s,SymbolFamily.S,← he] using (by linarith [ht.1] : 0 < t)
  rw [← SymbolFamily.times_S] at hs
  exact pos_of_mul_pos_right (by linarith : 0 < τ p * SymbolFamily.S (τ p) t) hτ.le

theorem normPos (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    0 < U p t ^ 2 + V p t ^ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := gaps hp
  obtain ⟨hx,hy,hξ,_⟩ := rates hp
  have hc := (positive hp ht).2
  have hb : 0 < B' p t := by unfold B'; positivity
  rcases eq_or_lt_of_le hξ.1 with he|hξ'
  · have hv : V p t < 0 := by
      have hv : τ p = 0 := by rw [τ,← he,mul_zero]
      have h : c p t = 1 := by simp [c,hv]
      simp only [V,A,B',← he,h,hv,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,mul_zero,add_zero,zero_add,one_pow,div_one]
      exact mul_neg_of_pos_of_neg h₂ (sub_neg.mpr h₃)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hv)
  by_cases hxy : y p = 0 ∨ x p = 0
  · have hv : V p t < 0 := by
      apply mul_neg_of_pos_of_neg h₂
      rcases hxy with he|he <;> simp [he,hb]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hv)
  push Not at hxy
  have hx' := lt_of_le_of_ne hx.1 (Ne.symm hxy.2)
  have hy' := lt_of_le_of_ne hy.1 (Ne.symm hxy.1)
  have hu : 0 < U p t := by unfold U A; positivity
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _)

theorem sizePos (hp : p ∈ box) (ht : t ∈ Parameters.window) : 0 < size p t := by
  obtain ⟨hs,hc⟩ := positive hp ht
  exact mul_pos (by positivity) (sqrt_pos.mpr (normPos hp ht))

theorem unit (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    e₁ p t^2 + e₂ p t^2 = 1 := by
  have hh := normPos hp ht
  rw [e₁,e₂,div_pow,div_pow,← add_div,length,sq_sqrt hh.le,div_self hh.ne']

theorem smooth (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    ContDiffAt ℝ ∞ (Function.uncurry e₁) (p,t) ∧
    ContDiffAt ℝ ∞ (Function.uncurry e₂) (p,t) ∧
    ContDiffAt ℝ ∞ (Function.uncurry size) (p,t) := by
  have hp₁ := (positive hp ht).2
  have ha : A p t ≠ 0 := by unfold A; positivity
  have hb : B' p t ≠ 0 := by unfold B'; positivity
  have hu : ContDiffAt ℝ ∞ (Function.uncurry U) (p,t) := by
    unfold Function.uncurry U
    unfold A c s τ x y ξ at *
    fun_prop (disch:=exact ha)
  have hv : ContDiffAt ℝ ∞ (Function.uncurry V) (p,t) := by
    unfold Function.uncurry V
    unfold A B' c s τ x y ξ at *
    fun_prop (disch:=first | exact ha | exact hb)
  have hn := normPos hp ht
  have hl := ((hu.pow 2).add (hv.pow 2)).sqrt hn.ne'
  have hr : length (U p t) (V p t) ≠ 0 := (sqrt_pos.mpr hn).ne'
  refine ⟨hu.fun_div hl hr,hv.fun_div hl hr,?_⟩
  have hf : ContDiffAt ℝ ∞ (fun q : Param × ℝ => 2*s q.1 q.2*c q.1 q.2) (p,t) := by
    unfold c s τ y ξ
    fun_prop
  exact hf.mul hl

theorem sizeBound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ p ∈ box, ∀ t ∈ Parameters.window, 1 ≤ C * size p t := by
  have h : ContinuousOn (fun q : Param × ℝ => (size q.1 q.2)⁻¹)
      (box ×ˢ Parameters.window) := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    exact ((smooth hp ht).2.2.continuousAt.inv₀ (sizePos hp ht).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := (boxCompact.prod isCompact_Icc).exists_bound_of_continuousOn h
  refine ⟨max 1 B,le_max_left _ _,fun p hp t ht => ?_⟩
  rw [← div_le_iff₀ (sizePos hp ht),one_div]
  exact (le_abs_self _).trans ((hB (p,t) ⟨hp,ht⟩).trans (le_max_right _ _))

theorem jetBound : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ box,
    Jet false (1/2) (6/5) C 3 (fun t => (e₁ p t:ℂ)) ∧
    Jet false (1/2) (6/5) C 3 (fun t => (e₂ p t:ℂ)) ∧
    ∀ t ∈ Parameters.window, 1 ≤ C * size p t := by
  have h (e : Param → ℝ → ℝ)
      (hs : ∀ p ∈ box, ∀ t ∈ Parameters.window,
        ContDiffAt ℝ ∞ (Function.uncurry e) (p,t)) :
      ∃ C : ℝ, ∀ p ∈ box, Jet false (1/2) (6/5) C 3 (fun t => (e p t:ℂ)) :=
    UniformJet.family boxCompact (fun p t => (e p t:ℂ))
      (fun p hp t ht => Complex.ofRealCLM.contDiff.contDiffAt.comp (p,t) (hs p hp t ht)) 3
  obtain ⟨C,hC,h₀⟩ := sizeBound
  obtain ⟨A,hA⟩ := h e₁ (fun _ hp _ ht => (smooth hp ht).1)
  obtain ⟨B,hB⟩ := h e₂ (fun _ hp _ ht => (smooth hp ht).2.1)
  refine ⟨max C (max A B),hC.trans (le_max_left _ _),fun p hp =>
    ⟨(hA p hp).mono ((le_max_left _ _).trans (le_max_right _ _)),
    (hB p hp).mono ((le_max_right _ _).trans (le_max_right _ _)),?_⟩⟩
  exact fun t ht => (h₀ p hp t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sizePos hp ht).le)

variable {S X Y d : ℝ}

/-- Fixed dual coordinates. The ratio shear/y equals D/E. -/
def freqW (p : Param) (S X Y : ℝ) := (X - shear p/y p * Y)/(S*ξ p)
def freqZ (p : Param) (S Y : ℝ) := Y/(S*y p)
def Q (p : Param) (S : ℝ) := S * τ p^3 / y p^2
def dot (p : Param) (S X Y t : ℝ) := freqW p S X Y*e₁ p t + freqZ p S Y*e₂ p t

theorem encode {l μ T : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) (9/10))
    (hm : μ ∈ Set.Icc (0 : ℝ) (9/10)) (hT : 0 < T) (h : T ≤ μ) :
    (l,μ,T/μ) ∈ box ∧ τ (l,μ,T/μ) = T := by
  have hy := hT.trans_le h
  exact ⟨⟨hl,hm,div_nonneg hT.le hy.le,(div_le_one hy).mpr h⟩,mul_div_cancel₀ _ hy.ne'⟩

theorem short (hp : p ∈ box) : τ p ≤ y p :=
  mul_le_of_le_one_right (rates hp).2.1.1 (rates hp).2.2.1.2

theorem paramPos (hp : p ∈ box) (hτ : 0 < τ p) : 0 < y p ∧ 0 < ξ p :=
  ⟨hτ.trans_le (short hp),pos_of_mul_pos_right hτ (rates hp).2.1.1⟩

theorem shear_eq (hp : p ∈ box) (hτ : 0 < τ p) :
    shear p / y p = D (x p) (y p) / E (x p) (y p) := by
  have hx := (gaps hp).1
  have hy := (paramPos hp hτ).1
  have hd : 0 < 1-x p^2*y p^2 := by rw [mul_comm]; linarith only [(gaps hp).2.2]
  unfold shear D E
  field_simp

theorem shear_bound (hp : p ∈ box) : |shear p| ≤ 5 := by
  obtain ⟨hx,_,_⟩ := rates hp
  obtain ⟨h₁,h₂,_⟩ := gaps hp
  have hn : 0 ≤ shear p := div_nonneg (mul_nonneg hx.1 h₂.le) h₁.le
  rw [abs_of_nonneg hn,shear,div_le_iff₀ h₁]
  linarith only [hx.2,pow_le_pow_left₀ hx.1 hx.2 2,mul_nonneg hx.1 (sq_nonneg (y p))]

theorem phaseDual (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S) (X Y r t : ℝ) :
    freqW p S X Y*(S*ξ p*r) + freqZ p S Y*(S*(shear p*r + y p*t)) = X*r + Y*t := by
  obtain ⟨hy,hξ⟩ := paramPos hp hτ
  unfold freqW freqZ
  field_simp
  ring

theorem acceleration (hp : p ∈ box) (ht : t ∈ Parameters.window)
    (hτ : 0 < τ p) (hS : 0 < S) (X Y : ℝ) :
    Q p S * size p t * dot p S X Y t =
      GraphPhase.accel (τ p) (x p) (y p) X Y t := by
  obtain ⟨hy,hξ⟩ := paramPos hp hτ
  have hc := (positive hp ht).2
  have hx := (gaps hp).1
  have hA : 0 < A p t := by unfold A; positivity
  have hB : 0 < B' p t := by unfold B'; positivity
  have hn : 0 < length (U p t) (V p t) := sqrt_pos.mpr (normPos hp ht)
  have he : sin (τ p*t) = τ p * s p t := (SymbolFamily.times_S _ _).symm
  have ha : GraphPhase.A (τ p) (x p) t ^ 2 = A p t := by rw [GraphPhase.A,he]; rfl
  have hb : GraphPhase.B (τ p) (y p) t ^ 2 = y p^4 * B' p t := by
    rw [GraphPhase.B,he,B',c,τ]
    ring
  have hl : size p t * dot p S X Y t =
      2*s p t*c p t * (freqW p S X Y * U p t + freqZ p S Y * V p t) := by
    rw [size,dot,e₁,e₂]
    field_simp
  have hd : freqW p S X Y * U p t + freqZ p S Y * V p t =
      (X*y p^2*x p*(1-x p^2)/A p t - Y*(1-y p^2)/(y p*B' p t))/S := by
    unfold freqW freqZ U V shear
    field_simp
    ring
  rw [mul_assoc,hl,hd,GraphPhase.accel,ha,hb,he,← show c p t = cos (τ p*t) from rfl,Q]
  field_simp

theorem projection {C : ℝ} (hp : p ∈ box) (ht : t ∈ Parameters.window)
    (hτ : 0 < τ p) (hS : 0 < S) (hb : 1 ≤ C * size p t) (X Y : ℝ) :
    Q p S * |dot p S X Y t| ≤ C * |GraphPhase.accel (τ p) (x p) (y p) X Y t| := by
  have hQ : 0 ≤ Q p S := by unfold Q; positivity
  rw [← acceleration hp ht hτ hS,abs_mul,abs_of_nonneg (mul_nonneg hQ (sizePos hp ht).le)]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hQ (abs_nonneg (dot p S X Y t)))]

open MeasureTheory FixedKernel

def translate (f : Fn) (a b : ℝ) : Fn := fun t s => f (t+b) (s+a)

def pair (f : Fn) (a b : ℝ) : Fn :=
  fun t s => f t s - (f (t+b) (s+a) + f (t-b) (s-a))/2

theorem planeTranslate (f : Fn) (a b u v : ℝ) :
    plane (translate f a b) u v =
    Complex.exp (-(↑(u*a+v*b):ℂ)*Complex.I) * plane f u v := by
  unfold plane translate
  rw [← integral_const_mul]
  conv =>
    rhs
    rw [← integral_add_right_eq_self _ b]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only
  conv =>
    rhs
    arg 2
    arg 2
    rw [← integral_add_right_eq_self _ a]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  simp only [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem planePair {f : Fn} (hf : Integrable (Function.uncurry f) (volume.prod volume))
    (a b u v : ℝ) :
    plane (pair f a b) u v =
    plane f u v * (1 - Complex.cos (↑(u*a+v*b))) := by
  have ha : Integrable (Function.uncurry (translate f a b)) (volume.prod volume) :=
    hf.comp_add_right (b,a)
  have hb : Integrable (Function.uncurry (translate f (-a) (-b))) (volume.prod volume) :=
    hf.comp_add_right (-b,-a)
  let g : Fn := fun t s => (1:ℂ)*translate f a b t s + 1*translate f (-a) (-b) t s
  have hg : Integrable (Function.uncurry g) (volume.prod volume) :=
    (ha.const_mul (1:ℂ)).add (hb.const_mul (1:ℂ))
  have he : pair f a b = (fun t s => 1*f t s + (-1/2)*g t s) := by
    funext t s
    unfold pair g translate
    rw [sub_eq_add_neg t,sub_eq_add_neg s]
    ring
  rw [he,planeLinear hf hg]
  unfold g
  rw [planeLinear ha hb,planeTranslate,planeTranslate,
    show u * -a + v * -b = -(u*a + v*b) by ring,Complex.ofReal_neg,neg_neg,Complex.cos]
  ring

def shift (p : Param) (t : ℝ) : ℂ := ↑(3*e₁ p t) + ↑(3*e₂ p t)*Complex.I

theorem shiftNorm (hp : p ∈ box) (ht : t ∈ Parameters.window) : ‖shift p t‖ = 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [shift]
  linarith only [unit hp ht]

def base (q t : ℝ) : Fn := fun v u =>
  ↑(SectorGate.cut q t * SmoothPartition.disk u v)

def profile (p : Param) (t : ℝ) : Fn := fun v u =>
  ↑(SectorGate.cut (τ p) t * MatchedRoot.shifted (shift p t) (↑u + ↑v*Complex.I))

theorem profileEq (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    profile p t = pair (base (τ p) t) (3*e₁ p t) (3*e₂ p t) := by
  have hs : shift p t ≠ 0 := norm_pos_iff.mp (by rw [shiftNorm hp ht]; norm_num)
  funext v u
  rw [profile,MatchedRoot.shifted,ite_eq_right hs]
  simp [MatchedRoot.radial,pair,base,shift]
  ring

private def diskFamily (q : UniformBox.Point) : ℂ := base (Parameters.τ q.1) q.2.1 q.2.2.1 q.2.2.2

private theorem diskSmooth : UniformBox.Smooth diskFamily := by
  intro p hp t v u
  let f := fun q : UniformBox.Point => (Parameters.τ q.1,q.2.1)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
  have ht := SectorGate.cut_smooth.comp hf
  have hu : ContDiff ℝ ∞ (fun q : UniformBox.Point =>
      SmoothPartition.disk q.2.2.2 q.2.2.1) :=
    SmoothPartition.disk_comp (by fun_prop) (by fun_prop)
  exact (Complex.ofRealCLM.contDiff.comp (ht.mul hu)).contDiffAt

private theorem diskSupport : UniformBox.Support diskFamily := by
  intro p hp t v u he
  have h : SectorGate.cut (Parameters.τ p) t ≠ 0 := fun hh => he (by simp [diskFamily,base,hh])
  have hd : u^2+v^2 < 4 := by
    by_contra! hh
    exact he (by simp [diskFamily,base,SmoothPartition.disk_zero hh])
  obtain ⟨hl,hr⟩ := SectorGate.cut_support h
  refine ⟨hl,hr,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by norm_num) <;> rw [sq_abs] <;>
    linarith only [hd,sq_nonneg u,sq_nonneg v]

private theorem diskParam {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (q,0,0,0,0) ∈ Parameters.compactBox := by
  norm_num [Parameters.compactBox,Parameters.μ,Parameters.τ,Parameters.u,Set.mem_prod,hq.1,hq.2]

theorem baseUniform :
    (∀ q ∈ Set.Icc (0:ℝ) 1, ∀ t, Integrable (Function.uncurry (base q t)) (volume.prod volume)) ∧
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ u v, Jet true (1/2) (6/5) (B/(axis u v)^8) 3
      (fun t => plane (base q t) u v) := by
  obtain ⟨B,hB,hi⟩ := UniformBox.uniform diskSmooth diskSupport
  refine ⟨fun _ hq t => ((hi _ (diskParam hq)).box (k:=0) (by decide) t).prodInt,
    (2*2)^2*B, by linarith,?_⟩
  exact fun _ hq u v => (hi _ (diskParam hq)).primitiveJet (by linarith) (by norm_num) u v

theorem profileEqAll (hp : p ∈ box) (t : ℝ) :
    profile p t = pair (base (τ p) t) (3*e₁ p t) (3*e₂ p t) := by
  by_cases ht : t ∈ Parameters.window
  · exact profileEq hp ht
  have hh : SmoothPartition.α t = 0 := by
    by_contra he
    obtain ⟨hl,hr⟩ := SmoothPartition.α_range he
    exact ht ⟨by linarith,by linarith⟩
  funext v u
  simp [pair,profile,base,SectorGate.cut,hh]

def factor (p : Param) (S X Y t : ℝ) : ℂ :=
  1 - Complex.cos (↑(3*dot p S X Y t))

def amplitude (p : Param) (S X Y t : ℝ) : ℂ :=
  plane (profile p t) (freqW p S X Y) (freqZ p S Y)

theorem amplitudeEq (hp : p ∈ box) (S X Y : ℝ) :
    amplitude p S X Y =
      (fun t => plane (base (τ p) t) (freqW p S X Y) (freqZ p S Y)) * factor p S X Y := by
  funext t
  rw [amplitude,profileEqAll hp,planePair (baseUniform.1 _ (rates hp).2.2.2 t),Pi.mul_apply,factor,dot]
  congr 4
  ring

theorem factorBound (p : Param) (S X Y t : ℝ) :
    ‖factor p S X Y t‖ ≤ 2 ∧ ‖factor p S X Y t‖ ≤ 3*|dot p S X Y t| := by
  rw [factor,← Complex.ofReal_cos,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have h := abs_cos_sub_cos_le 0 (3*dot p S X Y t)
  rw [cos_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  refine ⟨?_,h⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (abs_cos_le_one (3*dot p S X Y t))]

def width (p : Param) (S X Y : ℝ) := axis (freqW p S X Y) (freqZ p S Y)

theorem widthOne (p : Param) (S X Y : ℝ) : 1 ≤ width p S X Y := axisGe _ _

theorem factorJet {C : ℝ} (hC : 1 ≤ C)
    (h₁ : Jet false (1/2) (6/5) C 3 (fun t => (e₁ p t:ℂ)))
    (h₂ : Jet false (1/2) (6/5) C 3 (fun t => (e₂ p t:ℂ))) (S X Y : ℝ) :
    Jet false (1/2) (6/5) (6*width p S X Y*C) 1 (factor p S X Y) := by
  let a (t : ℝ) : ℂ := ↑(3*dot p S X Y t)
  let b := FixedKernel.symbol (e₁ p) (e₂ p) (freqW p S X Y) (freqZ p S Y)
  have he : a = fun t => 3*Complex.I*b t := by
    funext t
    simp only [a,b,FixedKernel.symbol,dot,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_ofNat]
    linear_combination (3*((↑(freqW p S X Y):ℂ)*↑(e₁ p t)+(↑(freqZ p S Y):ℂ)*↑(e₂ p t))) *
      Complex.I_sq
  obtain ⟨g,hd,hg⟩ := (FixedKernel.symbolJet (by linarith : 0 ≤ C) h₁ h₂
    (freqW p S X Y) (freqZ p S Y)).next
  have hx : Diff (1/2) (6/5) a (fun t => 3*Complex.I*g t) := by
    rw [he]
    exact fun t ht => (hd t ht).const_mul _
  have hf : Diff (1/2) (6/5) (factor p S X Y)
      (fun t => -(-Complex.sin (a t) * (3*Complex.I*g t))) :=
    fun t ht => ((Complex.hasDerivAt_cos (a t)).comp t (hx t ht)).const_sub 1
  have ha : ContinuousOn a (Set.Icc (1/2) (6/5)) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hw := widthOne p S X Y
  refine ⟨⟨fun t ht => (hf t ht).continuousAt.continuousWithinAt,?_,by simp⟩,_,hf,
    ⟨?_,?_,by simp⟩⟩
  · exact fun t _ => (factorBound _ _ _ _ t).1.trans
      (by nlinarith only [hC,hw,mul_le_mul hw hC zero_le_one (by linarith)])
  · exact ((Complex.continuous_sin.comp_continuousOn ha).neg.mul
      (continuousOn_const.mul hg.level.cont)).neg
  · intro t ht
    have hs : ‖Complex.sin (a t)‖ ≤ 1 := by
      unfold a
      rw [← Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
      exact abs_sin_le_one _
    simp only [norm_neg,norm_mul,Complex.norm_I,mul_one]
    apply (mul_le_of_le_one_left (by positivity) hs).trans
    rw [show ‖(3:ℂ)‖ = 3 by norm_num]
    unfold width
    linarith only [hg.level.bound t ht]

theorem amplitudeUniform : ∃ K : ℝ, 0 < K ∧
    ∀ p ∈ box, 0 < τ p → ∀ S : ℝ, 0 < S → ∀ X Y,
    Jet true (1/2) (6/5) (K/(width p S X Y)^7) 1 (amplitude p S X Y) ∧
    ∀ t ∈ Parameters.window, Q p S * ‖amplitude p S X Y t‖ ≤
      K/(width p S X Y)^7 * |GraphPhase.accel (τ p) (x p) (y p) X Y t| := by
  obtain ⟨B,hB,hb⟩ := baseUniform.2
  obtain ⟨C,hC,hc⟩ := jetBound
  have hb₀ : 0 < B := zero_lt_one.trans_le hB
  have hc₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨12*B*C,by positivity,?_⟩
  intro p hp hτ S hS X Y
  obtain ⟨h₁,h₂,h₃⟩ := hc p hp
  have hw := widthOne p S X Y
  have hw' := zero_lt_one.trans_le hw
  have h₀ : Jet true (1/2) (6/5) (B/(width p S X Y)^8) 3
      (fun t => plane (base (τ p) t) (freqW p S X Y) (freqZ p S Y)) := hb _ (rates hp).2.2.2 _ _
  rw [amplitudeEq hp]
  constructor
  · apply (h₀.lower.lower.mul (factorJet hC h₁ h₂ S X Y) (by positivity)
      (by positivity)).mono
    apply le_of_eq
    field_simp
    ring
  · intro t ht
    rw [Pi.mul_apply,norm_mul,mul_left_comm]
    have hQ : 0 ≤ Q p S := by unfold Q; positivity
    have h₄ : Q p S * ‖factor p S X Y t‖ ≤
        3*C*|GraphPhase.accel (τ p) (x p) (y p) X Y t| := by
      linarith only [mul_le_mul_of_nonneg_left (factorBound p S X Y t).2 hQ,
        projection hp ht hτ hS (h₃ t ht) X Y]
    apply (mul_le_mul (h₀.level.bound t ht) h₄ (by positivity) (by positivity)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    field_simp
    linarith only [hw]

/-- The scaled integral includes τ from dT, canceling the 1/τ
in the transverse Jacobian. -/
def integral (p : Param) (S X Y d : ℝ) : ℂ :=
  Longitudinal.kernel S 1 (1/2) (6/5) (GraphPhase.phase (τ p) (x p) (y p) X Y d)
    (amplitude p S X Y)

private theorem accelCont {a b c t : ℝ} (hs : 0 < sin (a*t)) (hc : 0 < cos (a*t))
    (X Y : ℝ) : ContinuousAt (GraphPhase.accel a b c X Y) t := by
  have hd : ContinuousAt (fun z : ℝ => a*z) t := continuousAt_const.mul continuousAt_id
  have hs' := Real.continuous_sin.continuousAt.comp hd
  have hc' := Real.continuous_cos.continuousAt.comp hd
  have ha : ContinuousAt (GraphPhase.A a b) t :=
    (hc'.pow 2).add (continuousAt_const.mul (hs'.pow 2))
  have hb : ContinuousAt (GraphPhase.B a c) t :=
    (hs'.pow 2).add (continuousAt_const.mul (hc'.pow 2))
  have hl : ContinuousAt (fun z : ℝ => 2*a^2*sin (a*z)*cos (a*z)) t :=
    (continuousAt_const.mul hs').mul hc'
  exact hl.mul ((continuousAt_const.div (ha.pow 2)
    (pow_ne_zero 2 (GraphPhase.Ap b hc).ne')).sub (continuousAt_const.div (hb.pow 2)
    (pow_ne_zero 2 (GraphPhase.Bp c hs).ne')))

/-- The full oscillatory estimate for the noncritical regular graph,
with a summable spatial weight. No regularity or variation hypotheses
on the integrated amplitude are assumed. -/
theorem graph : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ box, 0 < τ p → ∀ S : ℝ, 0 < S →
    ∀ X Y d, ‖integral p S X Y d‖ ≤ C/S^2/√(1+Q p S)/(width p S X Y)^7 := by
  obtain ⟨K,hK,hm⟩ := amplitudeUniform
  refine ⟨(4+2*(2:ℕ)*π)*K,by positivity,?_⟩
  intro p hp hτ S hS X Y d
  obtain ⟨hF,hc⟩ := hm p hp hτ S hS X Y
  obtain ⟨g,hg,hg'⟩ := hF.next
  have hs (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) : 0 < sin (τ p*t) := by
    rw [← SymbolFamily.times_S]
    exact mul_pos hτ (positive hp ht).1
  have hcos (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) : 0 < cos (τ p*t) :=
    (positive hp ht).2
  have hab : (1/2:ℝ) ≤ 6/5 := by norm_num
  have h₁ : x p^2 ≤ 1 := by linarith only [(gaps hp).1]
  have h₂ : y p^2 ≤ 1 := by linarith only [(gaps hp).2.1]
  obtain ⟨u,hu,hu₀,hu₂,hmono⟩ := GraphPhase.partition hab hτ h₁ h₂ hs hcos X Y d
  have hv' : ContinuousOn (GraphPhase.accel (τ p) (x p) (y p) X Y) (Set.Icc (1/2) (6/5)) := by
    exact fun t ht => (accelCont (hs t ht) (hcos t ht) X Y).continuousWithinAt
  have hφ (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      HasDerivAt (GraphPhase.phase (τ p) (x p) (y p) X Y d)
        (GraphPhase.v (τ p) (x p) (y p) X Y d t) t :=
    GraphPhase.phase' (hs t ht) (hcos t ht)
  have hv (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      HasDerivAt (GraphPhase.v (τ p) (x p) (y p) X Y d)
        (GraphPhase.accel (τ p) (x p) (y p) X Y t) t :=
    GraphPhase.v' (hs t ht) (hcos t ht)
  have hQ : 0 ≤ Q p S := by unfold Q; positivity
  have hV : 0 ≤ K/(width p S X Y)^7 := by
    have h := zero_lt_one.trans_le (widthOne p S X Y)
    positivity
  have htv : (∫ t in (1/2:ℝ)..(6/5:ℝ), ‖g t‖) ≤ K/(width p S X Y)^7 := by
    apply (intervalIntegral.integral_mono_on hab
      (hg'.level.cont.norm.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const hg'.level.bound).trans
    rw [intervalIntegral.integral_const,smul_eq_mul]
    linarith only [hV]
  have hi := chartBound (J:=1) zero_lt_one hV hQ u 2 hu
    (by rw [hu₀,hu₂]; norm_num)
    (φ:=GraphPhase.phase (τ p) (x p) (y p) X Y d)
    (v:=GraphPhase.v (τ p) (x p) (y p) X Y d)
    (v':=GraphPhase.accel (τ p) (x p) (y p) X Y) (f:=amplitude p S X Y) (f':=g)
    (by rwa [hu₀,hu₂]) (by rwa [hu₀,hu₂]) (by rwa [hu₀,hu₂]) hmono
    (by rw [hu₀,hu₂]; exact hg) (by rw [hu₀,hu₂]; exact hg'.level.cont)
    (by rw [hu₀,hu₂,div_one]; exact hF.level.bound) (by rwa [hu₀,hu₂,div_one])
    (by rw [hu₀,hu₂,mul_one]; exact fun _ => hc)
  rw [hu₀,hu₂] at hi
  rw [integral,Longitudinal.kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)^2/S^2)]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (1:ℝ)^2/S^2)).trans
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

/-! ## Comparison of the fixed shear with the matched-root neighborhood -/

variable {s₀ c₀ : ℝ}

private theorem rateArc (hp : p ∈ box) : Arc 1 (x p) (y p) (3/5) (4/5) := by
  obtain ⟨hx,hy,_⟩ := rates hp
  exact ⟨by norm_num,le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,
    hx.1,hx.2,hy.1,hy.2,by linarith only [hy.2]⟩

private theorem coefficients (hp : p ∈ box) (hτ : 0 < τ p) :
    shear p * E (x p) (y p) = D (x p) (y p)*y p ∧
    shear p * (1-D (x p) (y p)*x p) = D (x p) (y p) := by
  have hy := (paramPos hp hτ).1
  have hx := (gaps hp).1
  have hd : 0 < 1-x p^2*y p^2 := by rw [mul_comm]; linarith only [(gaps hp).2.2]
  have he : 0 < E (x p) (y p) := by unfold E; positivity
  have h₁ := (div_eq_div_iff hy.ne' he.ne').mp (shear_eq hp hτ)
  refine ⟨h₁,?_⟩
  apply mul_right_cancel₀ hy.ne'
  rw [← h₁,mul_assoc,mul_comm _ (y p),← (rateArc hp).Erel]

private theorem radii (hp : p ∈ box)
    (h : MatchedRoot.Regular (τ p) (x p) (y p) s₀ c₀) :
    c₀ ≤ L (x p) s₀ c₀ ∧ L (x p) s₀ c₀ ≤ 1 ∧
    s₀ ≤ B (y p) s₀ c₀ ∧ y p ≤ 4 * B (y p) s₀ c₀ ∧
    B (y p) s₀ c₀ ≤ 3*y p ∧ B (y p) s₀ c₀ ≤ 1 := by
  have hu : c₀^2 ≤ 1 := by linarith only [h.circle,sq_nonneg s₀]
  have hv := mul_le_of_le_one_right (sq_nonneg (y p)) hu
  have hy := (paramPos hp h.t0).1
  have hb : y p*c₀ ≤ B (y p) s₀ c₀ := by
    apply le_of_sq_le_sq _ h.Bpos.le
    rw [Bsq,mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hx := (gaps hp).1
  have hy' := (gaps hp).2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ h.Lpos.le
    rw [Lsq]
    exact le_add_of_nonneg_right (by positivity)
  · apply le_of_sq_le_sq _ zero_le_one
    rw [Lsq]
    linarith only [h.circle,mul_le_of_le_one_left (sq_nonneg s₀)
      (by linarith only [hx] : x p^2 ≤ 1)]
  · apply le_of_sq_le_sq _ h.Bpos.le
    rw [Bsq]
    exact le_add_of_nonneg_right (by positivity)
  · linarith only [hb,mul_le_mul_of_nonneg_left h.c0 hy.le]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Bsq]
    have hs : s₀ ≤ 2*y p := by linarith only [h.s1,short hp]
    linarith only [hv,pow_le_pow_left₀ h.sp.le hs 2,sq_nonneg (y p)]
  · apply le_of_sq_le_sq _ zero_le_one
    rw [Bsq]
    linarith only [h.circle,mul_le_of_le_one_left (sq_nonneg c₀)
      (by linarith only [hy'] : y p^2 ≤ 1)]

private theorem smallProd {r t : ℝ} (hr : |r| ≤ 1) (ht : |t| ≤ 1) : |r*t| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hr

private theorem cols (hp : p ∈ box)
    (h : MatchedRoot.Regular (τ p) (x p) (y p) s₀ c₀) :
    let m := J 1 (x p) (y p) s₀ c₀
    |ξ p*m.e| ≤ 12*τ p ∧ |ξ p*m.b| ≤ 12*τ p ∧
    |shear p*m.e-y p*m.d| ≤ 8*τ p ∧ |y p*m.a-shear p*m.b| ≤ 16*τ p := by
  let l := L (x p) s₀ c₀
  let b := B (y p) s₀ c₀
  let d := D (x p) (y p)
  let e := E (x p) (y p)
  obtain ⟨hl,hL,hs,hyb,hb,hB⟩ := radii hp h
  have hl' : 1/4 ≤ l := h.c0.trans hl
  have h₀ : 0 < b := h.Bpos
  have h₁ : 0 < l := h.Lpos
  have h₂ := h.sp
  obtain ⟨hx,hy,hξ,_⟩ := rates hp
  obtain ⟨hd,he⟩ := coefficients hp h.t0
  have hu : |1-d*x p| ≤ 1 := by
    have hn : 0 ≤ d*x p := mul_nonneg (rateArc hp).Dnonneg hx.1
    have hv : d*x p ≤ 1 := by
      linarith only [mul_le_mul (rateArc hp).Dle hx.2 hx.1
        (by linarith only [hx.1]),hx.2,show d = D (x p) (y p) from rfl]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : |1-e*y p| ≤ 1 := by
    have hn : 0 ≤ e*y p := mul_nonneg (rateArc hp).Enonneg hy.1
    have hz : e*y p ≤ 1 := by
      unfold e
      linarith only [mul_le_mul (rateArc hp).Ele hy.2 hy.1
        (by linarith only [hy.1]),hy.2]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hc,hs'⟩ := RootSelect.unit_bounds h.circle
  have hx' : |x p| ≤ 1 := by rw [abs_of_nonneg hx.1]; linarith only [hx.2]
  have hy' : |y p| ≤ 1 := by rw [abs_of_nonneg hy.1]; linarith only [hy.2]
  have hcol (u : ℝ) (hu : |u| ≤ 1) : |ξ p*(u*b/l)| ≤ 12*τ p := by
    rw [abs_mul,abs_of_nonneg hξ.1,abs_div,abs_mul,abs_of_pos h₀,abs_of_pos h₁,
      τ,mul_comm (y p),← mul_assoc, mul_comm (12:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hξ.1
    rw [div_le_iff₀ h₁]
    have hy' := mul_le_of_le_one_left h₀.le hu
    change b ≤ 3*y p at hb
    linarith only [hy',hb,mul_le_mul_of_nonneg_left hl' hy.1]
  simp only [J,div_one]
  refine ⟨hcol _ (smallProd hu hc),hcol _ (smallProd (smallProd h.eBound hx') hs'),?_,?_⟩
  · have eq : shear p*((1-d*x p)*c₀*b/l)-y p*(d*y p*c₀*l/b) =
        d*c₀*(1-x p^2*y p^2)*s₀^2/(l*b) := by
      have hrel : b^2-y p^2*l^2 = (1-x p^2*y p^2)*s₀^2 := by
        rw [show b^2 = _ from Bsq (y p) s₀ c₀,show l^2 = _ from Lsq (x p) s₀ c₀]
        ring
      rw [← mul_div_assoc,← mul_assoc,← mul_assoc,he]
      field_simp
      linear_combination d*c₀*hrel
    rw [eq,abs_div,abs_of_pos (mul_pos h₁ h₀),div_le_iff₀ (mul_pos h₁ h₀)]
    have hh : |1-x p^2*y p^2| ≤ 1 := by
      have hg := (gaps hp).2.2
      rw [mul_comm] at hg
      rw [abs_of_nonneg (by linarith only [hg])]
      exact sub_le_self _ (by positivity)
    rw [abs_mul,abs_of_nonneg (sq_nonneg s₀)]
    apply (mul_le_of_le_one_left (sq_nonneg _) (smallProd (smallProd h.dBound hc) hh)).trans
    have hu := mul_le_mul h.s1 hs h₂.le (by linarith only [h.t0])
    change s₀*s₀ ≤ 2*τ p*b at hu
    have hn := mul_le_mul_of_nonneg_left hl' (mul_nonneg h.t0.le h₀.le)
    linarith only [hn,hu]
  · have eq : y p*((1-e*y p)*l*s₀/b)-shear p*(e*x p*s₀*b/l) =
        ((1-e*y p)*l)*s₀*(y p/b) - ((d*y p)*x p*b)*s₀/l := by
      rw [← mul_div_assoc (shear p),← mul_assoc,← mul_assoc,← mul_assoc,hd]
      ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_div,abs_of_pos h₀,abs_of_nonneg hy.1,abs_of_pos h₂,
      abs_div,abs_mul _ s₀,abs_of_pos h₂,abs_of_pos h₁]
    have hA := mul_le_of_le_one_left h₂.le
      (smallProd hv (show |l| ≤ 1 by rw [abs_of_pos h₁]; exact hL))
    have hC := mul_le_of_le_one_left h₂.le (smallProd
      (smallProd (smallProd h.dBound hy') hx') (show |b| ≤ 1 by rw [abs_of_pos h₀]; exact hB))
    have hD : y p/b ≤ 4 := (div_le_iff₀ h₀).mpr hyb
    have hE := mul_le_mul hA hD (div_nonneg hy.1 h₀.le) h₂.le
    have hF : |d*y p*x p*b| * s₀/l ≤ 4*s₀ := by
      rw [div_le_iff₀ h₁]
      linarith only [hC,mul_le_mul_of_nonneg_left hl' h₂.le]
    linarith only [hE,hF,h.s1]

def frame (p : Param) (S r t : ℝ) : ℂ :=
  ↑(S*ξ p*r) + ↑(S*(shear p*r + y p*t))*Complex.I

theorem matchedDisk (hp : p ∈ box)
    (h : MatchedRoot.Regular (τ p) (x p) (y p) s₀ c₀) (hS : 0 < S)
    {r t : ℝ} (hm : ‖(J 1 (x p) (y p) s₀ c₀).act r t‖ ≤ 2*(1/(200000*S))) :
    ‖frame p S r t‖ ≤ 1 := by
  let m := J 1 (x p) (y p) s₀ c₀
  let u := m.a*r + m.b*t
  let v := m.d*r + m.e*t
  obtain ⟨ha,hb,hc,hd⟩ := cols hp h
  have hu : |u| ≤ ‖m.act r t‖ := by simpa [Block.act,u] using Complex.abs_re_le_norm (m.act r t)
  have hv : |v| ≤ ‖m.act r t‖ := by simpa [Block.act,v] using Complex.abs_im_le_norm (m.act r t)
  have hτ := h.t0
  have hl : τ p/480 ≤ m.det := h.det
  have hk {X a b : ℝ} (he : m.det*X = a*u-b*v) (h₁ : |a| ≤ 16*τ p) (h₂ : |b| ≤ 16*τ p) :
      |S*X| ≤ 1/2 := by
    have hA : |m.det*X| ≤ 32*τ p * ‖m.act r t‖ := by
      rw [he]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul h₁ hu (abs_nonneg _) (by positivity),
        mul_le_mul h₂ hv (abs_nonneg _) (by positivity)]
    rw [abs_mul,abs_of_nonneg (by linarith only [hl,hτ] : 0 ≤ m.det)] at hA
    have hB := (mul_le_mul_of_nonneg_right hl (abs_nonneg X)).trans hA
    have hC : |X| ≤ 15360 * ‖m.act r t‖ := by
      apply le_of_mul_le_mul_left _ hτ
      linarith only [hB]
    rw [abs_mul,abs_of_pos hS]
    have he' := hC.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)] at he'
    linarith only [he']
  have h₁ : |S*(ξ p*r)| ≤ 1/2 := hk
    (a:=ξ p*m.e) (b:=ξ p*m.b) (by unfold u v Block.det; ring)
    (ha.trans (by linarith)) (hb.trans (by linarith))
  have h₂ : |S*(shear p*r+y p*t)| ≤ 1/2 := hk
    (a:=shear p*m.e-y p*m.d) (b:=shear p*m.b-y p*m.a)
    (by unfold u v Block.det; ring) (hc.trans (by linarith)) (by rw [abs_sub_comm]; exact hd)
  unfold frame
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc]
  linarith only [h₁,h₂]

theorem shearedTest {d : ℂ} (hp : p ∈ box)
    (h : MatchedRoot.Regular (τ p) (x p) (y p) s₀ c₀) (hS : 0 < S)
    (hs : MatchedRoot.Scale (τ p) S) (hd : d = 0 ∨ ‖d‖ = 3) :
    MatchedRoot.Test (τ p) (x p) (y p) s₀ c₀ S
      (fun r t => MatchedRoot.shifted d (frame p S r t)) := by
  constructor
  · rintro w z ⟨m,n,r,t,hw,hz,_,_,hm,_⟩
    exact ⟨m,n,r,t,hw,hz,MatchedRoot.shiftedOne hd _ (matchedDisk hp h hS hm)⟩
  · intro r t hn
    have hB := MatchedRoot.shiftedSupp hd _ hn
    have h₁ := (Complex.abs_re_le_norm _).trans hB
    have h₂ := (Complex.abs_im_le_norm _).trans hB
    simp only [frame,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,
      add_zero,zero_add,mul_one,sub_zero] at h₁ h₂
    have hτ := h.t0
    obtain ⟨hy,hξ⟩ := paramPos hp hτ
    have hw : y p ≤ 1 := by linarith only [(rates hp).2.1.2]
    rw [abs_mul,abs_of_pos (mul_pos hS hξ)] at h₁
    rw [abs_mul,abs_of_pos hS] at h₂
    have hr : S * τ p * |r| ≤ 5 := by
      rw [τ]
      linarith only [mul_le_mul_of_nonneg_left h₁ hy.le,hw]
    have ht : S * τ p * |t| ≤ 30 := by
      have hu := abs_sub (shear p*r + y p*t) (shear p*r)
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hy,abs_mul] at hu
      have hv := hu.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (shear_bound hp) (abs_nonneg r)) _)
      have hx := mul_le_mul_of_nonneg_left hv (mul_pos hS hξ).le
      have hz := mul_le_mul_of_nonneg_left h₂ hξ.le
      unfold τ
      linarith only [hx,hz,h₁,(rates hp).2.2.1.2]
    unfold MatchedRoot.Scale at hs
    constructor <;> apply le_of_mul_le_mul_left _ (mul_pos hS hτ) <;>
      linarith only [hr,ht,hs]

/-! ## Exact conversion to the unscaled chart integral -/

def ambientProfile (p : Param) (t : ℝ) : Fn :=
  fun v u => profile p t (shear p*u + v/ξ p) (ξ p*u)

theorem ambientEq (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (t r l : ℝ) :
    ambientProfile p t (S*τ p*l) (S*r) =
      ↑(SectorGate.cut (τ p) t * MatchedRoot.shifted (shift p t) (frame p S r l)) := by
  obtain ⟨_,hξ⟩ := paramPos hp hτ
  rw [ambientProfile,profile,frame,show ξ p*(S*r) = S*ξ p*r by ring,
    show shear p*(S*r)+S*τ p*l/ξ p = S*(shear p*r+y p*l) by rw [τ]; field_simp]

private theorem profileRegular (hp : p ∈ box) (t : ℝ) :
    Continuous (Function.uncurry (profile p t)) ∧
    HasCompactSupport (Function.uncurry (profile p t)) := by
  obtain ⟨_,_,hi⟩ := UniformBox.uniform diskSmooth diskSupport
  have h := hi _ (diskParam (rates hp).2.2.2)
  have hc : Continuous (Function.uncurry (base (τ p) t)) := (h.box (k:=0) (by decide) t).cont
  have hs : HasCompactSupport (Function.uncurry (base (τ p) t)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K:=Set.Icc (-2:ℝ) 2 ×ˢ Set.Icc (-2:ℝ) 2) (isCompact_Icc.prod isCompact_Icc)
    intro q hq
    obtain ⟨h₁,h₂⟩ := (h.box (k:=0) (by decide) t).supp q.1 q.2 hq
    exact ⟨abs_le.mp h₁,abs_le.mp h₂⟩
  let e := (3*e₂ p t,3*e₁ p t)
  let f := Function.uncurry (base (τ p) t)
  let a := Homeomorph.addRight e
  let b := Homeomorph.addRight (-e)
  have he : Function.uncurry (profile p t) =
      f - (f ∘ a + f ∘ b) * (fun _ => (2:ℂ)⁻¹) := by
    rw [profileEqAll hp]
    funext q
    simp only [Function.uncurry,pair,f,a,b,e,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,
      Function.comp_apply,sub_eq_add_neg,div_eq_mul_inv]
    rfl
  rw [he]
  exact ⟨hc.sub (((hc.comp a.continuous).add (hc.comp b.continuous)).mul continuous_const),
    hs.sub ((hs.comp_homeomorph a).add (hs.comp_homeomorph b)).mul_right⟩

private def shearHomeo (p : Param) (hξ : 0 < ξ p) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (shear p*q.2 + q.1/ξ p,ξ p*q.2)
  invFun q := (ξ p*(q.1-shear p*(q.2/ξ p)),q.2/ξ p)
  left_inv := by
    intro q
    simp only [mul_div_cancel_left₀ _ hξ.ne',add_sub_cancel_left,mul_div_cancel₀ _ hξ.ne']
  right_inv := by
    intro q
    simp only [mul_div_cancel_left₀ _ hξ.ne',add_sub_cancel,mul_div_cancel₀ _ hξ.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem swappedShear {f : Fn} {q : ℝ} (hq : 0 < q) (p a b : ℝ) :
    plane (fun u v => f (p*u+v/q) (q*u)) b a =
    plane (fun u v => f v u) (b*q) ((a-p*(b*q))/q) := by
  have he (u : ℝ) :
      (∫ v : ℝ, Complex.exp (↑(b*v)*Complex.I) * f (p*u+v/q) (q*u)) =
      (q:ℂ) * (Complex.exp (↑(-(b*q)*(p*u))*Complex.I) *
      ∫ v : ℝ, Complex.exp (↑(b*q*v)*Complex.I) * f v (q*u)) := by
    let h (v : ℝ) := Complex.exp (↑(b*q*v)*Complex.I) * f v (q*u)
    have hd := Measure.integral_comp_div (fun v => h (p*u+v)) q
    rw [integral_add_left_eq_self,abs_of_pos hq,Complex.real_smul] at hd
    rw [mul_left_comm,← show (∫ v : ℝ, h (p*u+v/q)) = _ from hd,← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    dsimp only [h]
    rw [← mul_assoc (Complex.exp _),← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rw [show -(b*q)*(p*u) + b*q*(p*u+v/q) = b*v by field_simp; ring]
  unfold plane
  simp_rw [he]
  let g (u : ℝ) := Complex.exp (↑((a-p*(b*q))/q*u)*Complex.I) *
    ∫ v : ℝ, Complex.exp (↑(b*q*v)*Complex.I) * f v u
  have hg := Measure.integral_comp_mul_left g q
  rw [abs_of_pos (inv_pos.mpr hq),Complex.real_smul,Complex.ofReal_inv] at hg
  have hh : (∫ u : ℝ, g u) = (q:ℂ) * ∫ u : ℝ, g (q*u) := by
    rw [hg,mul_inv_cancel_left₀ (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)]
  rw [hh,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  dsimp only [g]
  rw [mul_left_comm (Complex.exp _),← mul_assoc (Complex.exp _),← Complex.exp_add,← add_mul,← Complex.ofReal_add,
    show a*u + -(b*q)*(p*u) = (a-p*(b*q))/q*(q*u) by field_simp; ring]

theorem ambientPlane (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S) (X Y t : ℝ) :
    plane (ambientProfile p t) ((1/S)*X) ((1/S)*(Y/τ p)) = amplitude p S X Y t := by
  obtain ⟨hy,hξ⟩ := paramPos hp hτ
  obtain ⟨hc,hk⟩ := profileRegular hp t
  have hf : Integrable (Function.uncurry (profile p t)) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport hk
  let e := shearHomeo p hξ
  have hg : Integrable (Function.uncurry (ambientProfile p t)) (volume.prod volume) :=
    (hc.comp e.continuous).integrable_of_hasCompactSupport (hk.comp_homeomorph e)
  rw [planeSwap _ _ _ hg,amplitude,planeSwap _ _ _ hf]
  simp only [ambientProfile]
  rw [swappedShear (f:=profile p t) hξ]
  have h₁ : 1/S*(Y/τ p)*ξ p = freqZ p S Y := by
    rw [τ,freqZ]
    field_simp
  have h₂ : (1/S*X - shear p*freqZ p S Y)/ξ p = freqW p S X Y := by
    rw [freqZ,freqW]
    field_simp
  rw [h₁,h₂]

theorem torusBound :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ box, 0 < τ p → ∀ S : ℝ, 0 < S →
      ∀ (α : Centered.Angles) (M : Reconstruction.Torus → ℂ),
      Centered.Lift α M (Centered.patch (τ p) (x p) (y p) (1/S) (1/2) (6/5) (ambientProfile p)) →
      Integrable (Centered.patch (τ p) (x p) (y p) (1/S) (1/2) (6/5) (ambientProfile p)) →
      ∀ q : Localization.Point, ‖Reconstruction.kernel Reconstruction.centered M q‖ ≤
        C/S^2/√(1+Q p S)/(width p S (Centered.X q) (Centered.Y q))^7 := by
  obtain ⟨C,hC,h⟩ := graph
  refine ⟨((2*π)^3)⁻¹*C,by positivity,?_⟩
  intro p hp hτ S hS α M hl hi q
  rw [Centered.torus_norm hτ hS zero_lt_one (by norm_num) hl hi]
  simp_rw [ambientPlane hp hτ hS]
  apply (mul_le_mul_of_nonneg_left (h p hp hτ S hS (Centered.X q) (Centered.Y q)
    (Centered.d q)) (by positivity : 0 ≤ ((2*π)^3)⁻¹)).trans
  exact le_of_eq (by ring)

/-! ## Integration with the regular partition -/

def branch (l μ T q S H : ℝ) (N : ℕ) : ℝ → ℝ → ℝ :=
  if μ ≤ q then MatchedRoot.shells q H N
  else
    let p : Param := (l,μ,q/μ)
    fun r t => MatchedRoot.shifted (shift p (T/q)) (frame p S r t)

theorem branchTest {l μ T q H : ℝ} {N : ℕ}
    (h : MatchedRoot.Regular q l μ (sin T) (cos T))
    (ht : T/q ∈ Parameters.window) (hS : 0 < S) (hs : MatchedRoot.Scale q S)
    (hH : S = H/2^N) :
    MatchedRoot.Test q l μ (sin T) (cos T) S (branch l μ T q S H N) := by
  unfold branch
  split
  next hy => exact MatchedRoot.criticalTest (h.arc hy) hS hs hH
  next hy =>
    have hu : q ≤ μ := le_of_not_ge hy
    obtain ⟨hp,hτ⟩ := encode ⟨h.x0,h.x1⟩ ⟨h.y0,h.y1⟩ h.t0 hu
    let p : Param := (l,μ,q/μ)
    have h' : MatchedRoot.Regular (τ p) (x p) (y p) (sin T) (cos T) := by
      rw [show τ p = q from hτ]; exact h
    have hs' : MatchedRoot.Scale (τ p) S := by rw [show τ p = q from hτ]; exact hs
    have he := shearedTest hp h' hS hs' (Or.inr (shiftNorm hp ht))
    rw [hτ] at he
    exact he

theorem branchBound {l μ T q H : ℝ} {N : ℕ} (S r t : ℝ) :
    |branch l μ T q S H N r t| ≤ 1 := by
  unfold branch
  split
  · rw [MatchedRoot.shells,SmoothPartition.psi_sum,abs_of_nonneg
      (SmoothPartition.disk_bounds _ _).1]
    exact (SmoothPartition.disk_bounds _ _).2
  next =>
    let p : Param := (l,μ,q/μ)
    have hr (u : ℂ) : 0 ≤ MatchedRoot.radial u ∧ MatchedRoot.radial u ≤ 1 :=
      SmoothPartition.disk_bounds _ _
    let d := shift p (T/q)
    let u := frame p S r t
    change |MatchedRoot.shifted d u| ≤ 1
    rw [MatchedRoot.shifted,abs_le]
    split
    · constructor <;> linarith only [hr u]
    · constructor <;> linarith only [hr u,hr (u+d),hr (u-d)]

open AngularCount (tau)
open SmoothPartition (edge)

def both (l μ T w z q S H : ℝ) (N : ℕ) : ℝ :=
  MatchedRoot.patch l μ (sin T) (cos T) w z (branch l μ T q S H N) +
  MatchedRoot.patch μ l (sin T) (cos T) (z-π/2) (w-π/2) (branch μ l T q S H N)

def windows (l μ T w z S H : ℝ) (N n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, SectorGate.alpha j (T/tau j) * both l μ T w z (tau j) S H N

/-- Combined regular multiplier with the actual noncritical shears.
The scalar edge term designates the separate small-angle piece. -/
theorem assembly {l μ T w z H a b : ℝ} {N n : ℕ}
    (hx : l ∈ Set.Icc (0 : ℝ) (9/10)) (hy : μ ∈ Set.Icc (0 : ℝ) (9/10))
    (hd : 1-a-b = D l μ) (he : b-a = E l μ)
    (hS : 0 < S) (hs : 1700/√S ≤ tau n) (hH : S = H/2^N)
    (hT : 0 ≤ T) (hn : 1 ≤ n) (hw : |w| ≤ π) (hz : |z| ≤ π) :
    |windows l μ T w z S H N n| + edge n T ≤ SectorGate.h T ∧
    (‖pulled a b T w z‖ ≤ 1/(100000*S) → windows l μ T w z S H N n + edge n T = SectorGate.h T) := by
  have hi (j : ℕ) (hj : j ∈ Finset.range n) :
      |SectorGate.alpha j (T/tau j) * both l μ T w z (tau j) S H N| ≤ SectorGate.alpha j (T/tau j) ∧
      (‖pulled a b T w z‖ ≤ 1/(100000*S) →
        SectorGate.alpha j (T/tau j) * both l μ T w z (tau j) S H N = SectorGate.alpha j (T/tau j)) := by
    by_cases hj' : SectorGate.alpha j (T/tau j) = 0
    · simp [hj']
    have h := MatchedRoot.angularRegular (T:=T) (j:=j) hx hy (SectorGate.alpha_ne hj')
    have hu := SectorGate.alpha_range hj'
    have hθ : T/tau j ∈ Parameters.window := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    have hh : MatchedRoot.Scale (tau j) S := by
      unfold MatchedRoot.Scale
      linarith only [MatchedRoot.scaleAt hS hs (Finset.mem_range.mp hj).le]
    have hf := branchTest h hθ hS hh hH
    have hg := branchTest h.swap hθ hS hh hH
    constructor
    · have ha : 0 ≤ SectorGate.alpha j (T/tau j) := (SectorGate.alpha_bounds _ _).1
      rw [abs_mul,abs_of_nonneg ha]
      apply mul_le_of_le_one_right ha
      unfold both
      rcases MatchedRoot.disjoint h hf hg w z with h₁|h₂
      · rw [h₁,zero_add]
        exact hg.patchBound h.t1 (branchBound S) _ _
      · rw [h₂,add_zero]
        exact hf.patchBound h.t1 (branchBound S) _ _
    · intro hp
      rw [both,MatchedRoot.plateau h hd he hS hh hp hw hz hf hg,mul_one]
  constructor
  · rw [← SectorGate.cover hn hT]
    apply add_le_add_left
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => (hi j hj).1)
  · intro hp
    apply Eq.trans _ (SectorGate.cover hn hT)
    congr 1
    exact Finset.sum_congr rfl fun j hj => (hi j hj).2 hp

end Noncritical
