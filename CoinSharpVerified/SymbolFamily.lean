import CriticalGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
namespace SymbolFamily
open Real CriticalGeometry
open scoped ContDiff

/-! An exact extension of the critical symbol across τ = 0 and k = 0.
Write T = τ θ, μ = τ u, k = r/H = τ² v. The rotated symbol is bilinear
in the two unit vectors. Expand first in the w angle. In the remaining
z term the constant vanishes and the derivative column is divisible by τ.
The quotients are represented everywhere with the smooth sinc function. -/

@[fun_prop] theorem sinc_smooth : ContDiff ℝ ∞ sinc := by
  rw [sinc_eq_dslope]
  exact contDiff_iff_contDiffAt.mpr fun _ => (Real.analyticAt_sin.dslope 0).contDiffAt

theorem sinc_mul (x : ℝ) : x*sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

/-- Normalized sine, with limiting value θ. -/
def S (τ θ : ℝ) := θ*sinc (τ*θ)

theorem times_S (τ θ : ℝ) : τ*S τ θ = sin (τ*θ) := by
  rw [S,← mul_assoc,sinc_mul]

def w (τ x θ : ℝ) := w₀ x (sin (τ*θ)) (cos (τ*θ))
def z (τ u θ : ℝ) := z₀ u (S τ θ) (cos (τ*θ))

/-- Second normalized column in (8). B u b c here is B₀/τ on a positive arc. -/
def column (τ x u b c : ℝ) : ℂ :=
  let l := L x (τ*b) c
  let r := B u b c
  ((E x (τ*u)*x*(τ*b)*r/l:ℝ):ℂ) +
    (( (1-D x (τ*u)*x)*c*r/l:ℝ):ℂ)*Complex.I

def first (τ x u θ Y : ℝ) : ℂ :=
  reduced (D x (τ*u)) (E x (τ*u)) (sin (τ*θ)) (cos (τ*θ))
    (w τ x θ + π/2) (z τ u θ + Y)

/-- The original pulled symbol divided by k, with transverse offsets kX and kY/τ. -/
def Z (τ x u v θ X Y : ℝ) : ℂ :=
  let h := τ^2*v*X
  let j := τ*v*Y
  multiplier (τ*θ) (w τ x θ+h) (z τ u θ+j) *
  ((((X*sinc h):ℝ):ℂ) * first τ x u θ j +
    (((cos h*Y*sinc j):ℝ):ℂ) * column τ x u (S τ θ) (cos (τ*θ)))

variable {τ x u v θ X Y a b c s : ℝ}

private theorem rotate_w (d e s c w z h : ℝ) :
    reduced d e s c (w+h) z =
    (sin h:ℂ) * reduced d e s c (w+π/2) z + (cos h:ℂ) * reduced d e s c w z := by
  unfold reduced Chart.R Chart.I
  rw [cos_add_pi_div_two,sin_add_pi_div_two,cos_add,sin_add]
  push_cast
  ring

private theorem rotate_z (d e s c w z j : ℝ) :
    reduced d e s c w (z+j) =
    (sin j:ℂ) * reduced d e s c w (z+π/2) + (cos j:ℂ) * reduced d e s c w z := by
  unfold reduced Chart.R Chart.I
  rw [cos_add_pi_div_two,sin_add_pi_div_two,cos_add,sin_add]
  push_cast
  ring

theorem B_scale (hτ : 0 < τ) (u b c : ℝ) : B (τ*u) (τ*b) c = τ*B u b c := by
  unfold B
  rw [show (τ*b)^2+(τ*u)^2*c^2 = τ^2*(b^2+u^2*c^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq hτ.le]

theorem z_eq (hτ : 0 < τ) (u θ : ℝ) :
    z τ u θ = z₀ (τ*u) (sin (τ*θ)) (cos (τ*θ)) := by
  rw [z,z₀,z₀,← times_S, mul_assoc, mul_div_mul_left _ _ hτ.ne']

theorem column_eq (h : Arc τ x (τ*u) (τ*b) c) :
    reduced (D x (τ*u)) (E x (τ*u)) (τ*b) c (w₀ x (τ*b) c) (z₀ (τ*u) (τ*b) c + π/2)
      = (τ:ℂ) * column τ x u b c := by
  obtain ⟨h1,h2,h3,h4⟩ := h.trig
  obtain ⟨_,hr,_,hi⟩ := Rotation.entries _ _ _ _ _ _ _ _ h.Lpos.ne' h.Bpos.ne'
    (Lsq _ _ _) (Bsq _ _ _) h.Drel h.Erel
  rw [reduced,cos_add_pi_div_two,sin_add_pi_div_two,h1,h2,h3,h4,neg_div,neg_neg,
    hr,hi,B_scale h.t0,column]
  push_cast
  ring

/-- The identity without division, valid also at v = 0. -/
theorem times_Z (h : Arc τ x (τ*u) (sin (τ*θ)) (cos (τ*θ)))
    (hd : 1-a-b = D x (τ*u)) (he : b-a = E x (τ*u)) (v X Y : ℝ) :
    Z τ x u v θ X Y * ((τ^2*v:ℝ):ℂ) =
      pulled a b (τ*θ) (w τ x θ+τ^2*v*X) (z τ u θ+τ*v*Y) := by
  have hc : reduced (D x (τ*u)) (E x (τ*u)) (sin (τ*θ)) (cos (τ*θ))
      (w τ x θ) (z τ u θ + π/2) = (τ:ℂ) * column τ x u (S τ θ) (cos (τ*θ)) := by
    rw [w,z_eq h.t0,← times_S]
    exact column_eq (by rwa [times_S])
  have hz : reduced (D x (τ*u)) (E x (τ*u)) (sin (τ*θ)) (cos (τ*θ))
      (w τ x θ) (z τ u θ) = 0 := by rw [w,z_eq h.t0]; exact h.root
  rw [pulled_eq,hd,he,rotate_w,rotate_z _ _ _ _ (w τ x θ),hz,hc,mul_zero,add_zero]
  rw [← sinc_mul (τ^2*v*X),← sinc_mul (τ*v*Y)]
  unfold Z first
  dsimp only
  push_cast
  ring

/-- Exact identification with the existing scaled symbol in CriticalGeometry. -/
theorem Z_eq (h : Arc τ x (τ*u) (sin (τ*θ)) (cos (τ*θ)))
    (hd : 1-a-b = D x (τ*u)) (he : b-a = E x (τ*u)) (hv : 0 < v)
    (X Y d e t : ℝ) :
    Z τ x u v θ (X+t*d) (Y+t*e) =
      scaled a b (τ*θ) τ x (τ*u) (τ^2*v) X Y d e t := by
  have hτ := h.t0
  rw [scaled,eq_div_iff (by exact_mod_cast (by positivity : (τ^2*v:ℝ) ≠ 0)),
    times_Z h hd he, w, z_eq hτ, show τ^2*v*((Y+t*e)/τ) = τ*v*(Y+t*e) by field_simp]

/-- Explicit limiting transverse symbol. Neither v nor k occurs in it. -/
theorem boundary (x u v θ X Y : ℝ) :
    Z 0 x u v θ X Y = multiplier 0 0 (z₀ u θ 1) *
      ((X:ℂ) * reduced x 0 0 1 (π/2) (z₀ u θ 1) +
       (Y:ℂ) * column 0 x u θ 1) := by
  simp [Z,first,w,z,S,w₀,D,E]

section Smooth

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {t : G}
variable {τ x u v θ X Y : G → ℝ}

@[local fun_prop] private theorem coeSmooth {f : G → ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    ContDiffAt ℝ ∞ (fun r => (f r:ℂ)) t :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp t hf)

@[local fun_prop] private theorem atanSmooth {f : G → ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    ContDiffAt ℝ ∞ (fun r => arctan (f r)) t :=
  Real.contDiff_arctan.contDiffAt.comp t hf

@[fun_prop] theorem smooth_S (hτ : ContDiffAt ℝ ∞ τ t) (hθ : ContDiffAt ℝ ∞ θ t) :
    ContDiffAt ℝ ∞ (fun r => S (τ r) (θ r)) t := by
  unfold S
  fun_prop

private theorem smooth_column {b c : G → ℝ}
    (hτ : ContDiffAt ℝ ∞ τ t) (hx : ContDiffAt ℝ ∞ x t)
    (hu : ContDiffAt ℝ ∞ u t) (hb : ContDiffAt ℝ ∞ b t) (hc : ContDiffAt ℝ ∞ c t)
    (hb' : 0 < b t) (hc' : 0 < c t) (hd : 0 < 1-(x t)^2*(τ t*u t)^2) :
    ContDiffAt ℝ ∞ (fun r => column (τ r) (x r) (u r) (b r) (c r)) t := by
  have hL : 0 < L (x t) (τ t*b t) (c t) := by unfold L; positivity
  have hl : ContDiffAt ℝ ∞ (fun r => L (x r) (τ r*b r) (c r)) t := by
    unfold L
    exact ContDiffAt.sqrt (by fun_prop) (by positivity)
  have hr : ContDiffAt ℝ ∞ (fun r => B (u r) (b r) (c r)) t := by
    unfold B
    exact ContDiffAt.sqrt (by fun_prop) (by positivity)
  simp only [column,D,E]
  fun_prop (disch:=first | exact hL.ne' | exact hd.ne')

private theorem smooth_first
    (hτ : ContDiffAt ℝ ∞ τ t) (hx : ContDiffAt ℝ ∞ x t)
    (hu : ContDiffAt ℝ ∞ u t) (hθ : ContDiffAt ℝ ∞ θ t) (hY : ContDiffAt ℝ ∞ Y t)
    (hs : 0 < S (τ t) (θ t)) (hc : 0 < cos (τ t*θ t)) (hd : 0 < 1-(x t)^2*(τ t*u t)^2) :
    ContDiffAt ℝ ∞ (fun r => first (τ r) (x r) (u r) (θ r) (Y r)) t := by
  have hw : ContDiffAt ℝ ∞ (fun r => w (τ r) (x r) (θ r)) t := by
    unfold w w₀
    fun_prop (disch:=exact hc.ne')
  have hz : ContDiffAt ℝ ∞ (fun r => z (τ r) (u r) (θ r)) t := by
    unfold z z₀
    fun_prop (disch:=exact hs.ne')
  unfold first reduced Chart.R Chart.I D E
  fun_prop (disch:=exact hd.ne')

/-- Smooth composition through the normalized parameter family. No positivity
of τ or v is needed. In particular all derivatives extend at zero. -/
theorem smooth
    (hτ : ContDiffAt ℝ ∞ τ t) (hx : ContDiffAt ℝ ∞ x t)
    (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) (hθ : ContDiffAt ℝ ∞ θ t)
    (hX : ContDiffAt ℝ ∞ X t) (hY : ContDiffAt ℝ ∞ Y t)
    (hs : 0 < S (τ t) (θ t)) (hc : 0 < cos (τ t*θ t)) (hd : 0 < 1-(x t)^2*(τ t*u t)^2) :
    ContDiffAt ℝ ∞ (fun r => Z (τ r) (x r) (u r) (v r) (θ r) (X r) (Y r)) t := by
  have hcos : ContDiffAt ℝ ∞ (fun r => cos (τ r*θ r)) t := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun r => w (τ r) (x r) (θ r)) t := by
    unfold w w₀
    fun_prop (disch:=exact hc.ne')
  have hz : ContDiffAt ℝ ∞ (fun r => z (τ r) (u r) (θ r)) t := by
    unfold z z₀
    fun_prop (disch:=exact hs.ne')
  have hm := smooth_column hτ hx hu (smooth_S hτ hθ) hcos hs hc hd
  have hf := smooth_first hτ hx hu hθ (Y:=fun r => τ r*v r*Y r) (by fun_prop) hs hc hd
  have h₁ : ContDiffAt ℝ ∞ (fun r => (τ r)^2*v r*X r) t := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun r => τ r*v r*Y r) t := by fun_prop
  have hl : ContDiffAt ℝ ∞ (fun r =>
      multiplier (τ r*θ r) (w (τ r) (x r) (θ r)+(τ r)^2*v r*X r)
      (z (τ r) (u r) (θ r)+τ r*v r*Y r)) t := by
    have hα := (((hz.add h₂).add (hw.add h₁)).add
      (contDiffAt_const (c:=π/2))).sub (hτ.mul hθ)
    exact contDiffAt_const.mul (((coeSmooth hα).mul contDiffAt_const).cexp)
  have hw' : ContDiffAt ℝ ∞ (fun r => X r*sinc ((τ r)^2*v r*X r)) t :=
    hX.mul (sinc_smooth.contDiffAt.comp t h₁)
  have hz' : ContDiffAt ℝ ∞
      (fun r => cos ((τ r)^2*v r*X r)*Y r*sinc (τ r*v r*Y r)) t :=
    (h₁.cos.mul hY).mul (sinc_smooth.contDiffAt.comp t h₂)
  exact hl.mul (((coeSmooth hw').mul hf).add ((coeSmooth hz').mul hm))

/-- Uniform bounds on all ambient mixed derivatives of any compact
parametrization. The integer m can be chosen arbitrarily. -/
theorem bound {K : Set G} (hK : IsCompact K)
    (hτ : ∀ t ∈ K, ContDiffAt ℝ ∞ τ t) (hx : ∀ t ∈ K, ContDiffAt ℝ ∞ x t)
    (hu : ∀ t ∈ K, ContDiffAt ℝ ∞ u t) (hv : ∀ t ∈ K, ContDiffAt ℝ ∞ v t)
    (hθ : ∀ t ∈ K, ContDiffAt ℝ ∞ θ t)
    (hX : ∀ t ∈ K, ContDiffAt ℝ ∞ X t) (hY : ∀ t ∈ K, ContDiffAt ℝ ∞ Y t)
    (hs : ∀ t ∈ K, 0 < S (τ t) (θ t)) (hc : ∀ t ∈ K, 0 < cos (τ t*θ t))
    (hd : ∀ t ∈ K, 0 < 1-(x t)^2*(τ t*u t)^2) (m : ℕ) :
    ∃ C : ℝ, ∀ t ∈ K, ‖iteratedFDeriv ℝ m
      (fun r => Z (τ r) (x r) (u r) (v r) (θ r) (X r) (Y r)) t‖ ≤ C := by
  apply hK.exists_bound_of_continuousOn
  intro t ht
  have h := smooth (hτ t ht) (hx t ht) (hu t ht) (hv t ht) (hθ t ht)
    (hX t ht) (hY t ht) (hs t ht) (hc t ht) (hd t ht)
  exact (h.continuousAt_iteratedFDeriv (k:=m) (by simp)).continuousWithinAt

end Smooth

/-! Nondegeneracy on the original arcs. Values of the extension at boundary
parameters need no reciprocal estimate when a globally smooth cut inverse is used. -/

private theorem coefficients (h : Arc τ x (τ*u) (sin (τ*θ)) (cos (τ*θ))) :
    ∃ a b : ℝ, 1-a-b = D x (τ*u) ∧ b-a = E x (τ*u) ∧
      |a| ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 := by
  refine ⟨(1-D x (τ*u)-E x (τ*u))/2,(1-D x (τ*u)+E x (τ*u))/2,by ring,by ring,?_⟩
  rw [abs_le]
  constructor <;> constructor <;>
    linarith only [h.Dnonneg,h.Enonneg,h.Dle,h.Ele,h.x1,h.y1]

variable {A d e : ℝ}

theorem value_lower (h : Arc τ x (τ*u) (sin (τ*θ)) (cos (τ*θ)))
    (hv : 0 < v) (hA : 48*v*A ≤ 1/23040) (hX : |X| ≤ A) (hY : |Y| ≤ A) :
    CriticalGeometry.length X Y / 23040 ≤ ‖Z τ x u v θ X Y‖ := by
  obtain ⟨a,b,hd,he,ha,hb,hb'⟩ := coefficients h
  have hτ := h.t0
  have hh := scaled_lower h hd he ha hb hb' (k:=τ^2*v) (by positivity) hX hY
    (by rw [show 48*(τ^2*v)*A/τ^2 = 48*v*A by field_simp]; exact hA)
  simpa only [← Z_eq h hd he hv,one_mul,zero_add] using hh

/-- A directional derivative of any ambient realization. The defining line
only has to agree with the symbol along the single direction being tested. -/
theorem direction_lower {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : G → ℂ} {g w : G} (h : Arc τ x (τ*u) (sin (τ*θ)) (cos (τ*θ)))
    (hv : 0 < v) (hA : 48*v*A ≤ 1/23040) (hX : |X| ≤ A) (hY : |Y| ≤ A)
    (hu : d^2+e^2 = 1) (hF : DifferentiableAt ℝ F g)
    (hline : ∀ t : ℝ, F (g+t • w) = Z τ x u v θ (X+t*d) (Y+t*e)) :
    1/23040 ≤ ‖fderiv ℝ F g w‖ := by
  obtain ⟨a,b,hd,he,ha,hb,hb'⟩ := coefficients h
  have hτ := h.t0
  have hk : 0 < τ^2*v := by positivity
  have h₁ : |d| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]; linarith only [hu,sq_nonneg e]
  have h₂ : |e| ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]; linarith only [hu,sq_nonneg d]
  have hh := slope_near (k:=τ^2*v) (X:=X) (Y:=Y) (A:=A) h hd he ha hb hb' hk h₁ h₂ 0
    (by simpa only [zero_mul,add_zero] using hX) (by simpa only [zero_mul,add_zero] using hY)
  rw [show 48*(τ^2*v)*A*1/τ^2 = 48*v*A by field_simp] at hh
  have hw : HasDerivAt (fun t : ℝ => g+t • w) w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add g)
  have hf : HasDerivAt (scaled a b (τ*θ) τ x (τ*u) (τ^2*v) X Y d e)
      (fderiv ℝ F g w) 0 := by
    have heq : scaled a b (τ*θ) τ x (τ*u) (τ^2*v) X Y d e =
        F ∘ (fun t : ℝ => g+t • w) := by
      funext t
      rw [Function.comp_apply,hline,Z_eq h hd he hv]
    rw [heq]
    have hf' : HasFDerivAt F (fderiv ℝ F g) (g+(0:ℝ) • w) := by
      simpa only [zero_smul,add_zero] using hF.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => g+t • w) (f':=w) 0 hf' hw
  rw [hf.unique (scaled_derivative hk _ _ _ _ _ _ _ _ _ _ _)]
  have lower := (linear_bounds h hu).1
  linarith only [hh,hA,lower,norm_sub_norm_le (linear (τ*θ) τ x (τ*u) d e)
    (CriticalGeometry.slope a b (τ*θ) τ x (τ*u) (τ^2*v) X Y d e 0)]

end SymbolFamily

