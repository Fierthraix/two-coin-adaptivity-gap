import RareGraph
import RareSector

/-! Fourier transform for the fixed, non-orthogonal small-rate axes. -/
noncomputable section
namespace RareTransform
open RareCoords RareBend RareProfile RareDirection
open Real MeasureTheory FixedKernel Oscillatory

def shear (p q l : ℝ) (f : Fn) : Fn := fun v u => f (p*v) (q*u+l*v)

theorem shearPlane {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f : Fn) (l a b : ℝ) :
    plane (shear p q l f) a b =
    (↑((p*q)⁻¹):ℂ) * plane f (a/q) ((b-l*(a/q))/p) := by
  have he (v : ℝ) :
      (∫ u : ℝ, Complex.exp (↑(a*u)*Complex.I) * f (p*v) (q*u+l*v)) =
      (↑(q⁻¹):ℂ) * (Complex.exp (↑(-(a/q)*(l*v))*Complex.I) *
      ∫ u : ℝ, Complex.exp (↑(a/q*u)*Complex.I) * f (p*v) u) := by
    let h (u : ℝ) := Complex.exp (↑(a/q*u)*Complex.I) * f (p*v) u
    have hd := Measure.integral_comp_mul_left (fun u => h (u+l*v)) q
    rw [integral_add_right_eq_self,abs_of_pos (inv_pos.mpr hq),Complex.real_smul] at hd
    rw [mul_left_comm,← show (∫ u : ℝ, h (q*u+l*v)) = _ from hd,← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    dsimp only [h]
    rw [← mul_assoc (Complex.exp _),← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    rw [show -(a/q)*(l*v) + a/q*(q*u+l*v) = a*u by field_simp; ring]
  unfold plane shear
  simp_rw [he]
  let g (v : ℝ) := Complex.exp (↑((b-l*(a/q))/p*v)*Complex.I) *
    ∫ u : ℝ, Complex.exp (↑(a/q*u)*Complex.I) * f v u
  have hg := Measure.integral_comp_mul_left g p
  rw [abs_of_pos (inv_pos.mpr hp),Complex.real_smul] at hg
  rw [mul_inv_rev,Complex.ofReal_mul,mul_assoc,← hg,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only [g]
  rw [mul_left_comm (Complex.exp _),← mul_assoc (Complex.exp _),← Complex.exp_add,← add_mul,← Complex.ofReal_add,
    show b*v + -(a/q)*(l*v) = (b-l*(a/q))/p*(p*v) by field_simp; ring]

open Noncritical (pair base)
open scoped ContDiff
variable {p : Param}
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

private theorem profileRegular (hp : p ∈ box) (t : ℝ) :
    Continuous (Function.uncurry (profile p t)) ∧
    HasCompactSupport (Function.uncurry (profile p t)) := by
  obtain ⟨_,_,hi⟩ := UniformBox.uniform diskSmooth diskSupport
  have h := hi _ (diskParam (q:=τ p) hp.1.1.1)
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

def flipHomeo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (l : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (p*z.2,q*z.1+l*z.2)
  invFun z := ((z.2-l*(z.1/p))/q,z.1/p)
  left_inv := by
    intro z
    simp only [mul_div_cancel_left₀ _ hp.ne',add_sub_cancel_right,mul_div_cancel_left₀ _ hq.ne']
  right_inv := by
    intro z
    simp only [mul_div_cancel₀ _ hp.ne',sub_add_cancel,mul_div_cancel₀ _ hq.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem flipPlane {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f : Fn) (l a b : ℝ)
    (hc : Continuous (Function.uncurry f)) (hk : HasCompactSupport (Function.uncurry f)) :
    plane (fun v u => shear p q l f u v) a b =
    (↑((p*q)⁻¹):ℂ) * plane f (b/q) ((a-l*(b/q))/p) := by
  let e := flipHomeo hp hq l
  exact (planeSwap (fun v u => shear p q l f u v) a b ((hc.comp e.continuous).integrable_of_hasCompactSupport
    (hk.comp_homeomorph e))).trans (shearPlane hp hq f l b a)

open RareRoot (r Rates)
open CriticalGeometry (E D)

def surf (sw : Bool) (x y t : ℝ) (z : ℝ) : Fn :=
  let f := profile (encode sw x y t) z
  let l := E x y / D x y
  if sw then fun v u => shear (r x y*t) (1/t) l f u v
  else shear (r x y) 1 (l/t) f

variable {a b x y S t : ℝ}

theorem surfPlane (h : Rates a b x y) (ht : 0 < t) (hu : t ≤ 1) (hS : 0 < S)
    (sw : Bool) (X Y z : ℝ) :
    plane (surf sw x y t z) (1/S*X) (1/S*(Y/t)) =
      (↑((r x y)⁻¹):ℂ) * F sw x y S t X Y z := by
  have hr := h.rpos
  unfold surf F amplitude
  cases sw
  · simp only [Bool.false_eq_true,ite_false]
    rw [shearPlane hr zero_lt_one,mul_one]
    have he : 1/S*X/1 = RareBend.ω false S X Y := by simp [RareBend.ω,left]; ring
    rw [he]
    have he' : (1/S*(Y/t)- E x y / D x y / t * RareBend.ω false S X Y) / r x y =
        η false x y S t X Y := by
      simp only [η,RareBend.ω,left,right,ite_false,Bool.false_eq_true]
      field_simp
    rw [he']
  · obtain ⟨hc,hk⟩ := profileRegular (good h ht hu true) z
    simp only [ite_true]
    rw [flipPlane (mul_pos hr ht) (one_div_pos.mpr ht) _ _ _ _ hc hk,
      show r x y*t*(1/t) = r x y by field_simp]
    have he : 1/S*(Y/t)/(1/t) = RareBend.ω true S X Y := by
      simp only [RareBend.ω,left,ite_true]
      field_simp
    rw [he]
    have he' : (1/S*X-E x y/D x y * RareBend.ω true S X Y)/(r x y*t) =
        η true x y S t X Y := by
      simp only [η,RareBend.ω,left,right,ite_true]
      field_simp
    rw [he']

def d (sw : Bool) (x y t : ℝ) := shift (encode sw x y t)

theorem surfEq (ht : 0 < t) (sw : Bool) (x y S z u v : ℝ) :
    surf sw x y t z (S*t*v) (S*u) =
      ↑(SectorGate.cut t z * RareSector.oriented sw x y S t (d sw x y t) z u v) := by
  have h₁ : E x y / D x y / t * (S*t*v) = S*(E x y / D x y*v) := by field_simp
  have h₂ : 1/t*(S*t*v) = S*v := by field_simp
  cases sw <;>
    simp only [surf,shear,profile,RareSector.oriented,RareSector.raw,RareRoot.profile,
      RareSector.axis,RareRoot.frame,ite_true,ite_false,Bool.false_eq_true,one_mul,τ,
      encode,h₁,h₂,d] <;> push_cast <;> ring_nf

theorem patch (ht : 0 < t) (hS : 0 < S) (sw : Bool) (x y : ℝ) :
    RareSector.physical sw x y S t (d sw x y t) =
      Centered.patch t (left sw x y) (right sw x y) (1/S) (1/2) (6/5) (surf sw x y t) := by
  funext q
  unfold RareSector.physical Centered.patch
  by_cases h : q 0 ∈ Set.Ioc (t*(1/2)) (t*(6/5))
  · rw [Set.indicator_of_mem h,Centered.ambient]
    have h₁ (r : ℝ) : r/(1/S) = S*r := by field_simp
    have h₂ (r : ℝ) : r/(1/S/t) = S*t*r := by field_simp
    rw [h₁,h₂,surfEq ht]
    cases sw <;> rfl
  · rw [Set.indicator_of_notMem h]
    have hz : SectorGate.cut t (q 0/t) = 0 := by
      by_contra he
      obtain ⟨hl,hr⟩ := SectorGate.cut_support he
      rw [le_div_iff₀ ht] at hl
      rw [div_le_iff₀ ht] at hr
      exact h ⟨by linarith,by linarith⟩
    simp [hz]

end RareTransform
