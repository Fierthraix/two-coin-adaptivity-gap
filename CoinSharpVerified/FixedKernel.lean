import Profiles

/-!
SharpUpper (10) in fixed transverse coordinates. All analytic assumptions
on the primitive are pointwise regularity, support and derivative bounds.
The order of the variables is (x,t,s), with frequencies (η,ω) on (t,s).
-/
noncomputable section
namespace FixedKernel
open Real MeasureTheory Longitudinal Oscillatory

abbrev Fn := ℝ → ℝ → ℂ

/-- A single transverse slice. -/
structure Box (g : Fn) (B R : ℝ) : Prop where
  cont : Continuous (Function.uncurry g)
  bound : ∀ t s, ‖g t s‖ ≤ B
  supp : ∀ t s, g t s ≠ 0 → |t| ≤ R ∧ |s| ≤ R

variable {g : Fn} {a b B R E W Q : ℝ}

def major (B R : ℝ) : ℝ × ℝ → ℝ :=
  (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).indicator (fun _ => B)

theorem majorInt (B R : ℝ) : Integrable (major B R) (volume.prod volume) := by
  apply (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
  exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem Box.dominates (h : Box g B R) (p : ℝ × ℝ) : ‖g p.1 p.2‖ ≤ major B R p := by
  unfold major
  by_cases hp : p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hp]
    exact h.bound _ _
  · have hz : g p.1 p.2 = 0 := by
      by_contra he
      obtain ⟨ht,hs⟩ := h.supp _ _ he
      exact hp ⟨abs_le.mp ht,abs_le.mp hs⟩
    rw [Set.indicator_of_notMem hp,hz,norm_zero]

theorem Box.swap (h : Box g B R) : Box (fun t s => g s t) B R :=
  ⟨h.cont.comp continuous_swap,fun t s => h.bound s t,fun t s e => (h.supp s t e).symm⟩

theorem Box.prodInt (h : Box g B R) :
    Integrable (Function.uncurry g) (volume.prod volume) :=
  (majorInt B R).mono' h.cont.aestronglyMeasurable (Filter.Eventually.of_forall h.dominates)

theorem Box.lineInt (h : Box g B R) (t : ℝ) : Integrable (g t) := by
  have hc : Continuous (g t) := h.cont.comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (-R) R) isCompact_Icc
  exact fun s hs => abs_le.mp (h.supp _ _ hs).2

theorem Box.mass (h : Box g B R) (hR : 0 ≤ R) :
    (∫ t : ℝ, ∫ s : ℝ, ‖g t s‖) ≤ (2*R)^2 * B := by
  have hm := integral_mono h.prodInt.norm (majorInt B R) h.dominates
  rw [integral_prod _ h.prodInt.norm,major,
    integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    setIntegral_const,measureReal_prod_prod,Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ R - -R),smul_eq_mul] at hm
  exact hm.trans (le_of_eq (by ring))

theorem Box.control (h : Box g B R) (hR : 0 ≤ R) (ω : ℝ) :
    PlaneControl g ω 1 ((2*R)^2*B) 0 0 :=
  ⟨h.prodInt.norm.integral_prod_left,by simpa using h.mass hR,fun h0 => by norm_num at h0⟩

/-- Mixed derivative data for the primitive G 0. The first index counts
longitudinal derivatives. The second index in S or T counts derivatives
in the corresponding transverse variable. No mixed s,t derivative is
needed. Assume a smooth extension in x, e.g. by a cutoff. -/
structure Input (a b B R : ℝ) (G : ℕ → ℝ → Fn) (S T : ℕ → ℕ → ℝ → Fn) : Prop where
  s0 : ∀ k ≤ 3, S k 0 = G k
  t0 : ∀ k ≤ 3, T k 0 = G k
  sBox : ∀ k ≤ 3, ∀ j ≤ 8, ∀ x, Box (S k j x) B R
  tBox : ∀ k ≤ 3, ∀ j ≤ 8, ∀ x, Box (T k j x) B R
  ds : ∀ k ≤ 3, ∀ j < 8, ∀ x t s, HasDerivAt (S k j x t) (S k (j+1) x t s) s
  dt : ∀ k ≤ 3, ∀ j < 8, ∀ x s t, HasDerivAt (fun y => T k j x y s) (T k (j+1) x t s) t
  dx : ∀ k < 3, ∀ x t s, HasDerivAt (fun y => G k y t s) (G (k+1) x t s) x
  cont : ∀ k ≤ 3, ∀ t s, Continuous (fun x => G k x t s)
  zero : ∀ k ≤ 3, G k a = 0 ∧ G k b = 0

variable {G : ℕ → ℝ → Fn} {S T : ℕ → ℕ → ℝ → Fn} {k : ℕ}

theorem Input.box (h : Input a b B R G S T) (hk : k ≤ 3) (x : ℝ) : Box (G k x) B R := by
  rw [← h.s0 k hk]
  exact h.sBox _ hk _ (Nat.zero_le _) _

theorem Input.rapid (h : Input a b B R G S T) (hk : k ≤ 3) (hR : 0 ≤ R) (x ω : ℝ) :
    RapidControl (G k x) ω 1 ((2*R)^2 * B) 0 0 8 := by
  refine ⟨(h.box hk x).control hR ω, ⟨fun j => S k j x,?_,?_,?_⟩,
    ⟨fun j t s => T k j x s t,?_,?_,?_⟩⟩
  · exact ⟨fun j hj => (h.sBox k hk j hj x).prodInt,
      fun j hj => (h.sBox k hk j hj x).lineInt,fun j hj => h.ds k hk j hj x⟩
  · simp only [h.s0 k hk]
  · exact (h.sBox k hk 8 le_rfl x).control hR ω
  · exact ⟨fun j hj => (h.tBox k hk j hj x).swap.prodInt,
      fun j hj => (h.tBox k hk j hj x).swap.lineInt,fun j hj => h.dt k hk j hj x⟩
  · simp only [h.t0 k hk]
  · exact (h.tBox k hk 8 le_rfl x).control hR ω

theorem Input.motion (h : Input a b B R G S T) (hk : k < 3) (x ω η : ℝ) :
    PlaneMotion (G k) (G (k+1)) (fun _ => ω) (fun _ => η) x := by
  refine ⟨Set.univ,major B R,Filter.univ_mem,majorInt _ _,
    fun y _ => (h.box hk.le y).prodInt,fun y _ => (h.box hk y).prodInt,
    fun p y _ => (h.box hk y).dominates p,?_,?_⟩
  · intro p r _
    unfold wave
    exact ((h.dx k hk r p.1 p.2).const_mul _).const_mul _
  · intro p
    unfold wave
    exact (continuous_const.mul (continuous_const.mul
      (h.cont (k+1) hk p.1 p.2))).continuousAt

private theorem planeIntegral {ω η : ℝ} (h : Integrable (wave g ω η) (volume.prod volume)) :
    (∫ p : ℝ × ℝ, wave g ω η p ∂volume.prod volume) = plane g ω η := by
  rw [integral_prod _ h]
  simp only [wave, plane, integral_const_mul]

theorem planeLinear {f : Fn} (hf : Integrable (Function.uncurry f) (volume.prod volume))
    (hg : Integrable (Function.uncurry g) (volume.prod volume)) (c d : ℂ) (ω η : ℝ) :
    plane (fun t s => c*f t s + d*g t s) ω η = c * plane f ω η + d * plane g ω η := by
  have i := waveIntegrable ω η hf
  have j := waveIntegrable ω η hg
  have l : Integrable (Function.uncurry (fun t s => c*f t s + d*g t s)) (volume.prod volume) :=
    (hf.const_mul c).add (hg.const_mul d)
  have he : wave (fun t s => c*f t s + d*g t s) ω η =
      fun p => c*wave f ω η p + d*wave g ω η p := by
    funext p
    unfold wave
    ring
  rw [← planeIntegral (waveIntegrable ω η l),he,integral_add (i.const_mul c) (j.const_mul d),
    integral_const_mul,integral_const_mul,planeIntegral i,planeIntegral j]

/-- Fourier transform of the directional derivative in fixed coordinates.
The frequencies do not depend on x. -/
def directional (S T : ℕ → ℕ → ℝ → Fn) (e₁ e₂ : ℝ → ℝ) (ω η x : ℝ) : ℂ :=
  plane (fun t s => ↑(e₁ x)*S 0 1 x t s + ↑(e₂ x)*T 0 1 x t s) ω η

def primitive (G : ℕ → ℝ → Fn) (ω η : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  plane (G k x) ω η

def symbol (e₁ e₂ : ℝ → ℝ) (ω η x : ℝ) : ℂ :=
  -(↑(ω*e₁ x + η*e₂ x)*Complex.I)

/-- The exact multiplier on the primitive, including its sign. -/
theorem Input.transform (h : Input a b B R G S T) (e₁ e₂ : ℝ → ℝ) (ω η : ℝ) :
    directional S T e₁ e₂ ω η = primitive G ω η 0 * symbol e₁ e₂ ω η := by
  funext x
  have b₁ := h.sBox 0 (by decide) 1 (by decide) x
  have b₂ := h.tBox 0 (by decide) 1 (by decide) x
  have b₀ := h.box (k:=0) (by decide) x
  have hs : ∀ t s, HasDerivAt (G 0 x t) (S 0 1 x t s) s := by
    rw [← h.s0 0 (by decide)]
    exact h.ds 0 (by decide) 0 (by decide) x
  have ht : ∀ s t, HasDerivAt (fun z => G 0 x z s) (T 0 1 x t s) t := by
    rw [← h.t0 0 (by decide)]
    exact h.dt 0 (by decide) 0 (by decide) x
  rw [directional,planeLinear b₁.prodInt b₂.prodInt,
    planeDeriv _ _ ω η hs b₀.lineInt b₁.lineInt,planeSwap _ ω η b₂.prodInt,
    planeDeriv (fun s t => G 0 x t s) _ η ω ht b₀.swap.lineInt b₂.swap.lineInt,
    ← planeSwap _ ω η b₀.prodInt,Pi.mul_apply,primitive,symbol]
  push_cast
  ring

theorem Input.primitiveJet (h : Input a b B R G S T) (hB : 0 ≤ B) (hR : 0 ≤ R) (ω η : ℝ) :
    Jet true a b ((2*R)^2*B/(axis ω η)^8) 3 (primitive G ω η 0) := by
  have d (k : ℕ) (hk : k < 3) : Diff a b (primitive G ω η k) (primitive G ω η (k+1)) :=
    fun x _ => (h.motion hk x ω η).derivative.1
  have lev (k : ℕ) (hk : k ≤ 3) :
      Level true a b ((2*R)^2*B/(axis ω η)^8) (primitive G ω η k) := by
    constructor
    · cases k with
      | zero => exact fun x hx => (d 0 (by decide) x hx).continuousAt.continuousWithinAt
      | succ k => exact fun x _ => (h.motion hk x ω η).derivative.2.continuousWithinAt
    · intro x _
      have hu : 0 < axis ω η := zero_lt_one.trans_le (axisGe _ _)
      have e := ((h.rapid hk hR x ω).bounds (η:=η) hu le_rfl zero_lt_one (by positivity)).1
      rw [div_one] at e
      exact e
    · intro _
      obtain ⟨ha,hb⟩ := h.zero k hk
      simp [primitive,ha,hb,plane]
  exact ⟨lev 0 (by decide),_,d 0 (by decide),lev 1 (by decide),_,d 1 (by decide),
    lev 2 (by decide),_,d 2 (by decide),lev 3 (by decide)⟩

private theorem scaleJet {m : ℕ} {f : ℝ → ℂ} {C : ℝ}
    (h : Jet false a b C m f) (c : ℂ) : Jet false a b (‖c‖*C) m (fun x => c*f x) := by
  induction m generalizing f with
  | zero =>
    refine ⟨continuousOn_const.mul h.level.cont,?_,by simp⟩
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.level.bound x hx) (norm_nonneg _)
  | succ m ih =>
    obtain ⟨g,hd,hg⟩ := h.next
    exact ⟨(ih h.lower).level,_,fun x hx => (hd x hx).const_mul c,ih hg⟩

variable {e₁ e₂ : ℝ → ℝ} {ω η : ℝ}

theorem symbolJet (hE : 0 ≤ E)
    (h₁ : Jet false a b E 3 (fun x => (e₁ x : ℂ)))
    (h₂ : Jet false a b E 3 (fun x => (e₂ x : ℂ))) (ω η : ℝ) :
    Jet false a b (2*axis ω η*E) 3 (symbol e₁ e₂ ω η) := by
  have hs := (scaleJet h₁ (-(↑ω*Complex.I))).add (scaleJet h₂ (-(↑η*Complex.I)))
  have he : symbol e₁ e₂ ω η =
      (fun x => -(↑ω*Complex.I)*↑(e₁ x)) + (fun x => -(↑η*Complex.I)*↑(e₂ x)) := by
    funext x
    rw [symbol,Pi.add_apply]
    push_cast
    ring
  rw [he]
  apply hs.mono
  simp only [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hE
  have h₁ : |ω| ≤ axis ω η := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : |η| ≤ axis ω η := (le_max_right _ _).trans (le_max_right _ _)
  linarith only [h₁,h₂]

/-- Resulting uniform constant before the longitudinal oscillatory estimate. -/
def coeff (B R E : ℝ) : ℝ := 16 * 3^7 * ((2*R)^2 * B) * E

theorem coeffNonneg (hB : 0 ≤ B) (hE : 0 ≤ E) (R : ℝ) : 0 ≤ coeff B R E := by
  unfold coeff
  positivity

private theorem weightBound (hB : 0 ≤ B) (hE : 0 ≤ E) (hW : 0 < W)
    (hw : W ≤ 3*axis ω η) (R : ℝ) :
    2^3 * ((2*R)^2*B/(axis ω η)^8) * (2*axis ω η*E) ≤ coeff B R E/W^7 := by
  have hU : 0 < axis ω η := zero_lt_one.trans_le (axisGe _ _)
  have he := pow_le_pow_left₀ hW.le hw 7
  rw [mul_pow] at he
  unfold coeff
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 2^3 * ((2*R)^2*B/(axis ω η)^8) * (2*axis ω η*E))).trans
  exact le_of_eq (by field_simp; ring)

theorem Input.jet (h : Input a b B R G S T) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hW : 0 < W) (hw : W ≤ 3*axis ω η)
    (h₁ : Jet false a b E 3 (fun x => (e₁ x : ℂ)))
    (h₂ : Jet false a b E 3 (fun x => (e₂ x : ℂ))) :
    Jet true a b (coeff B R E/W^7) 3 (directional S T e₁ e₂ ω η) := by
  have hU : 0 < axis ω η := zero_lt_one.trans_le (axisGe _ _)
  rw [h.transform]
  exact ((h.primitiveJet hB hR ω η).mul (symbolJet hE h₁ h₂ ω η)
    (by positivity) (by positivity)).mono (weightBound hB hE hW hw R)

theorem Input.cancel (h : Input a b B R G S T) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hW : 0 < W) (hw : W ≤ 3*axis ω η)
    (x : ℝ) (hx : x ∈ Set.Icc a b) {z : ℝ}
    (hp : Q * |ω*e₁ x + η*e₂ x| ≤ E*|z|) :
    Q * ‖directional S T e₁ e₂ ω η x‖ ≤ coeff B R E/W^7*|z| := by
  rw [h.transform,Pi.mul_apply,symbol,norm_mul,norm_neg,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real, Real.norm_eq_abs,mul_left_comm]
  have huv : 1 ≤ axis ω η := axisGe _ _
  have hU : 0 < axis ω η := zero_lt_one.trans_le huv
  apply (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_right ((h.primitiveJet hB hR ω η).level.bound x hx) hE).trans
  apply le_trans _ (weightBound hB hE hW hw R)
  rw [show 2^3 * ((2*R)^2*B/(axis ω η)^8) * (2*axis ω η*E) =
    ((2*R)^2*B/(axis ω η)^8)*E*(16*axis ω η) by ring]
  exact le_mul_of_one_le_right (by positivity) (by linarith only [huv])

variable {H τ l μ X Y d M r : ℝ}

theorem fixedAxis (hr : 1 ≤ r) (hH : 0 < H) (hτ : 0 < τ) (X Y : ℝ) :
    spatial H τ X Y ≤ 3*axis ((r/H)*X) ((r/H)*(Y/τ)) := by
  apply spatialAxis hr _ hH hτ
  field_simp

/-- Equation (10) with any smooth direction satisfying the pointwise
projection inequality where the curvature parameter reaches one. -/
theorem graphKernel
    (hab : a ≤ b) (hlen : b-a ≤ 1) (hH : 0 < H) (hM : 1 ≤ M)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hr : 1 ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ μ) (hm' : μ ≤ τ)
    (h₁ : H*l*τ ≤ M) (h₂ : H*μ/τ^2 ≤ M)
    (h₃ : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)))
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x))
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hp : Input a b B R G S T)
    (he₁ : Jet false a b E 3 (fun x => (e₁ x : ℂ)))
    (he₂ : Jet false a b E 3 (fun x => (e₂ x : ℂ)))
    (hproj : 1 ≤ curvature H l μ r τ → ∀ x ∈ Set.Icc a b,
      curvature H l μ r τ * |(r/H)*X*e₁ x + (r/H)*(Y/τ)*e₂ x| ≤
        E * |GraphPhase.accel τ l μ X Y x|) :
    ‖kernel H r a b (GraphPhase.phase τ l μ X Y d)
      (directional S T e₁ e₂ ((r/H)*X) ((r/H)*(Y/τ)))‖ ≤
      constant 2 PhaseBounds.sizeConstant * coeff B R E * (r^2*√r) / (H^2*τ*√M) /
        (1+|X|/H+|Y|/(H*τ))^5 / (1+τ*|d|/M)^2 := by
  have hs₀ (x) (hx : x ∈ Set.Icc a b) : 0 < sin (τ*x) := (by positivity : 0 < τ/4).trans_le (hs x hx)
  have hc₀ (x) (hx : x ∈ Set.Icc a b) : 0 < cos (τ*x) := (by norm_num : (0:ℝ) < 1/4).trans_le (hc x hx)
  have hl₂ : l^2 ≤ 1 := by nlinarith
  have hm₂ : μ^2 ≤ 1 := by nlinarith
  obtain ⟨u,hu,hu₀,hu₂,hmono⟩ := GraphPhase.partition hab hτ hl₂ hm₂ hs₀ hc₀ X Y d
  obtain ⟨hsl,hbe⟩ := PhaseBounds.sizes (d:=d) hH hτ ht hl hl' hm hm' h₁ h₂
    (le_refl PhaseBounds.sizeConstant) (Eq.refl (spatial H τ X Y)) hs hs' hc
  have hl' : u 2 - u 0 ≤ 1 := by rwa [hu₀,hu₂]
  have hφ (x) (hx : x ∈ Set.Icc (u 0) (u 2)) :
      HasDerivAt (GraphPhase.phase τ l μ X Y d) (GraphPhase.v τ l μ X Y d x) x := by
    rw [hu₀,hu₂] at hx
    exact GraphPhase.phase' (hs₀ _ hx) (hc₀ _ hx)
  have hv (x) (hx : x ∈ Set.Icc (u 0) (u 2)) :
      HasDerivAt (GraphPhase.v τ l μ X Y d) (GraphPhase.accel τ l μ X Y x) x := by
    rw [hu₀,hu₂] at hx
    exact GraphPhase.v' (hs₀ _ hx) (hc₀ _ hx)
  rw [← hu₀,← hu₂] at hsl hbe hp he₁ he₂ hproj ⊢
  have hW : 0 < spatial H τ X Y := by unfold spatial; positivity
  have hw := fixedAxis hr hH hτ X Y
  exact criticalKernel hH (coeffNonneg hB hE R) hM hτ ht PhaseBounds.sizeConstantGe hr hm h₃
    (Eq.refl (spatial H τ X Y)) u 2 hu hl' hφ hv hsl hbe hmono
    (hp.jet hB hR hE hW hw he₁ he₂)
    (fun hq x hx => hp.cancel hB hR hE hW hw x hx (hproj hq x hx))

def dirS (τ l μ x : ℝ) : ℝ :=
  CriticalGeometry.ex
    (CriticalGeometry.W τ l (sin (τ*x)) (cos (τ*x)))
    (CriticalGeometry.Z τ μ (sin (τ*x)) (cos (τ*x)))

def dirT (τ l μ x : ℝ) : ℝ :=
  CriticalGeometry.ey
    (CriticalGeometry.W τ l (sin (τ*x)) (cos (τ*x)))
    (CriticalGeometry.Z τ μ (sin (τ*x)) (cos (τ*x)))

theorem arcProjection {x : ℝ} (hH : 0 < H) (hr : 1 ≤ r) (hE : 1250 ≤ E)
    (h : CriticalGeometry.Arc τ l μ (sin (τ*x)) (cos (τ*x))) (X Y : ℝ) :
    curvature H l μ r τ *
      |(r/H)*X*dirS τ l μ x + (r/H)*(Y/τ)*dirT τ l μ x| ≤
      E * |GraphPhase.accel τ l μ X Y x| := by
  obtain ⟨D,hD,he⟩ := (h.fourier hH (zero_lt_one.trans_le hr) X Y).2
  change D * ((r/H)*(X*dirS τ l μ x+Y/τ*dirT τ l μ x)) =
    1250 * GraphPhase.accel τ l μ X Y x at he
  rw [mul_assoc,mul_assoc (r/H),← mul_add]
  apply (mul_le_mul_of_nonneg_right hD (abs_nonneg _)).trans
  rw [← abs_mul,he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1250)]
  exact mul_le_mul_of_nonneg_right hE (abs_nonneg _)

/-- The unit direction of the scaled graph acceleration. In the
identically flat case the chosen direction is (1,0). -/
theorem graph
    (hab : a ≤ b) (hlen : b-a ≤ 1) (hH : 0 < H) (hM : 1 ≤ M)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hr : 1 ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ 9/10) (hm : 0 ≤ μ) (hm' : μ ≤ τ) (hm₉ : μ ≤ 9/10)
    (h₁ : H*l*τ ≤ M) (h₂ : H*μ/τ^2 ≤ M)
    (h₃ : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)))
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x))
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hE : 1250 ≤ E)
    (hp : Input a b B R G S T)
    (he₁ : Jet false a b E 3 (fun x => (dirS τ l μ x : ℂ)))
    (he₂ : Jet false a b E 3 (fun x => (dirT τ l μ x : ℂ))) :
    ‖kernel H r a b (GraphPhase.phase τ l μ X Y d)
      (directional S T (dirS τ l μ) (dirT τ l μ) ((r/H)*X) ((r/H)*(Y/τ)))‖ ≤
      constant 2 PhaseBounds.sizeConstant * coeff B R E * (r^2*√r) / (H^2*τ*√M) /
        (1+|X|/H+|Y|/(H*τ))^5 / (1+τ*|d|/M)^2 := by
  apply graphKernel hab hlen hH hM hτ ht hr hl (by linarith) hm hm' h₁ h₂ h₃ hs hs' hc
    hB hR (by linarith : 0 ≤ E) hp he₁ he₂
  intro _ x hx
  exact arcProjection hH hr hE
    (CriticalGeometry.arc_trig hτ ht (hs x hx) (hs' x hx) (hc x hx) hl hl' hm hm₉ hm') X Y

/-- Put the actual dyadic scale from §4.5 into the pointwise form
    needed by Critical.Fit.kernel, with d the signed split displacement. -/
theorem envelope {i j : ℕ} (hab : a ≤ b) (hlen : b-a ≤ 1) (hH : 0 < H)
    (hr : 1 ≤ r) (hl : 0 ≤ l) (hl' : l ≤ 9/10) (hm : 0 ≤ μ) (hm₉ : μ ≤ 9/10)
    (ht : τ = AngularCount.tau j) (hm' : μ ≤ τ) (h : AngularCount.scale H l μ j = i)
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x))
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hE : 1250 ≤ E)
    (hp : Input a b B R G S T)
    (he₁ : Jet false a b E 3 (fun x => (dirS τ l μ x : ℂ)))
    (he₂ : Jet false a b E 3 (fun x => (dirT τ l μ x : ℂ))) :
    ‖kernel H r a b (GraphPhase.phase τ l μ X Y d)
      (directional S T (dirS τ l μ) (dirT τ l μ) ((r/H)*X) ((r/H)*(Y/τ)))‖ ≤
      ((constant 2 PhaseBounds.sizeConstant * coeff B R E * (r^2*√r)) *
        AtomSum.ker ((2^i)^2/τ) d / (H^2*τ*2^i)) /
        (1+|X|/H+|Y|/(H*τ))^5 := by
  have ht0 : 0 < τ := by rw [ht,AngularCount.tau]; positivity
  have ht1 : τ ≤ 1 := by
    rw [ht,AngularCount.tau]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  obtain ⟨ha,hb⟩ := AngularCount.band h
  rw [AngularCount.size_formula,← ht,max_assoc] at ha hb
  have hl1 := (max_le_iff.mp (max_le_iff.mp hb).2).1
  have hl2 := (max_le_iff.mp (max_le_iff.mp hb).2).2
  have he := graph (X:=X) (Y:=Y) (d:=d) hab hlen hH (one_le_pow₀ (by norm_num)) ht0 ht1 hr hl hl' hm hm' hm₉
    hl1 hl2 (by linarith only [ha]) hs hs' hc hB hR hE hp he₁ he₂
  rw [AngularCount.sqrt_scale] at he
  apply he.trans
  have hpow : ((2:ℝ)^i)^2 = 4^i := by
    rw [← AngularCount.sqrt_scale,Real.sq_sqrt (by positivity)]
  rw [AtomSum.ker,hpow,show |d|/(4^i/τ)=τ*|d|/4^i by rw [div_div_eq_mul_div,mul_comm]]
  exact le_of_eq (by ring)


end FixedKernel
