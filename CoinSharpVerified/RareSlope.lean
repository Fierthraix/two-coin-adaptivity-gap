import RareGain

/-! Uniform first- and second-derivative bounds on both small-rate charts.
Use p=sin(τt), q=cos(τt) on the first chart and exchange them on the second.
The larger bias coordinate x always has a denominator bounded below by x².
Neither estimate divides by y or by a Fourier coordinate. -/
noncomputable section
namespace RareSlope
open Real RareRoot RareCoords RareBend
open CriticalGeometry (D E)
open Longitudinal (axis)

variable {a b x y S τ t p q U₀ V₀ M : ℝ}

private def A (x p q : ℝ) := q^2+x^2*p^2
private def B (y p q : ℝ) := p^2+y^2*q^2

private structure Window (τ p q : ℝ) : Prop where
  circle : p^2+q^2 = 1
  lo : τ/4 ≤ p
  pp : 0 < p
  qp : 0 < q
  prod : p*q ≤ 2*τ

private theorem windows (ht : 0 < τ) (ht' : τ ≤ 1) (hw : t ∈ Parameters.window) :
    Window τ (sin (τ*t)) (cos (τ*t)) ∧ Window τ (cos (τ*t)) (sin (τ*t)) := by
  obtain ⟨hs,hs',hc⟩ := Parameters.trig ⟨ht.le,ht'⟩ hw
  obtain ⟨h₁,h₂⟩ := trig ht ht' hw
  have hm := (mul_le_of_le_one_right h₁.le (cos_le_one (τ*t))).trans hs'
  exact ⟨⟨sin_sq_add_cos_sq _,hs,h₁,h₂,hm⟩,
    cos_sq_add_sin_sq _,by linarith only [hc,ht'],h₂,h₁,by rwa [mul_comm]⟩

private theorem Window.Alo (w : Window τ p q) (h : Rates a b x y) :
    1/5 ≤ A x p q := by
  have hx : 9/20 ≤ x := h.Dlo.trans h.Dx
  have h₁ : x^2 ≤ A x p q := by
    have h₂ := mul_le_of_le_one_left (sq_nonneg q) (pow_le_one₀ h.x0 h.x1.le (n:=2))
    unfold A
    linarith only [h₂,congrArg (fun z => x^2*z) w.circle]
  linarith only [h₁,pow_le_pow_left₀ (by norm_num) hx 2]

private theorem Window.Blo (w : Window τ p q) (h : Rates a b x y) (ht : 0 < τ) :
    0 < B y p q ∧ y^2 ≤ B y p q ∧ τ^2 ≤ 16 * B y p q ∧ τ*y ≤ 4 * B y p q := by
  have he : p^2 ≤ B y p q := le_add_of_nonneg_right (by positivity)
  have hp := (sq_pos_of_pos w.pp).trans_le he
  have hy : y^2 ≤ B y p q := by
    have h₂ := mul_le_of_le_one_left (sq_nonneg p) (pow_le_one₀ h.y0 h.y1.le (n:=2))
    unfold B
    linarith only [h₂,congrArg (fun z => y^2*z) w.circle]
  have ht₀ : τ^2 ≤ 16 * B y p q := by
    linarith only [he,pow_le_pow_left₀ (by positivity) w.lo 2]
  exact ⟨hp,hy,ht₀,by linarith only [ht₀,hy,sq_nonneg (τ-4*y)]⟩

private theorem coordinates (h : Rates a b x y) (ht : 0 < τ) (hS : 0 < S)
    (sw : Bool) (X Y : ℝ) :
    let L := axis (ω sw S X Y) (η sw x y S τ X Y)
    0 < L*S ∧ |left sw X Y| ≤ L*S ∧
      |right sw X Y - E x y/D x y*left sw X Y| ≤ L*S*r x y*τ := by
  intro L
  have hp := h.rpos
  have hl : 0 < L := zero_lt_one.trans_le (Longitudinal.axisGe _ _)
  have hx : |ω sw S X Y| ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hy : |η sw x y S τ X Y| ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [ω,abs_div,abs_of_pos hS,div_le_iff₀ hS] at hx
  rw [η,abs_div,abs_of_pos (show 0 < S*r x y*τ by positivity),div_le_iff₀ (by positivity),
    ← mul_assoc,← mul_assoc] at hy
  exact ⟨mul_pos hl hS,hx,hy⟩

/-- Cancellation on the tangent line. -/
private theorem identity (h : Rates a b x y) (w : Window τ p q) :
    A x p q * B y p q - D x y*x*B y p q - E x y*y*A x p q =
      (1-x^2)*(1-y^2)*p^2*q^2 := by
  have h₁ : D x y*x*B y p q + E x y*y*A x p q = x^2*p^2 + y^2*q^2 := by
    have := h.den
    unfold D E A B
    field_simp
    ring
  rw [sub_sub,h₁]
  unfold A B
  linear_combination (x^2*p^2 + y^2*q^2)*w.circle


private theorem defect (h : Rates a b x y) (ht : 0 < τ) (w : Window τ p q) :
    |(1-x^2)*(1-y^2)*p^2*q^2/(D x y*A x p q*B y p q)| ≤ 30*r x y := by
  have hr := h.rpos
  have hd : 0 < D x y := by linarith only [h.Dlo]
  have ha := w.Alo h
  have ha' : 0 < A x p q := by linarith only [ha]
  have hb := (w.Blo h ht).1
  have hx := h.dx
  have hy := h.dy
  have hc : 1/15 ≤ D x y*A x p q := (show (1:ℝ)/15 ≤ 9/20*(1/5) by norm_num).trans
    (mul_le_mul h.Dlo ha (by norm_num) hd.le)
  have h₁ : (1-x^2)*(1-y^2) ≤ 2*r x y :=
    (mul_le_of_le_one_right hx.le (sub_le_self _ (sq_nonneg y))).trans h.dx_le
  have h₂ : p^2*q^2 ≤ B y p q :=
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [w.circle,sq_nonneg p])).trans
      (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonneg (by positivity :
    0 ≤ (1-x^2)*(1-y^2)*p^2*q^2/(D x y*A x p q*B y p q)),
    div_le_iff₀ (by positivity),mul_assoc ((1-x^2)*(1-y^2))]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hr.le hb.le)]

private theorem first (h : Rates a b x y) (ht : 0 < τ) (w : Window τ p q)
    (hm : 0 < M) (hu : |U₀| ≤ M)
    (hv : |V₀-E x y/D x y*U₀| ≤ M*r x y*τ) (d : ℝ) :
    |2*τ*d + τ*(U₀*x/A x p q+V₀*y/B y p q) - τ*(U₀+2*D x y*d)/D x y| ≤
      5000*M*r x y*τ := by
  have hr := h.rpos
  have hd : 0 < D x y := by linarith only [h.Dlo]
  have ha : 0 < A x p q := by linarith only [w.Alo h]
  obtain ⟨hb,_,_,hy⟩ := w.Blo h ht
  have hy₀ := h.y0
  have he :
      2*τ*d + τ*(U₀*x/A x p q+V₀*y/B y p q) - τ*(U₀+2*D x y*d)/D x y =
      τ*((V₀-E x y/D x y*U₀)*y/B y p q -
        U₀*((1-x^2)*(1-y^2)*p^2*q^2/(D x y*A x p q*B y p q))) := by
    rw [← identity h w]
    field_simp
    ring
  have hv' : |(V₀-E x y/D x y*U₀)*y/B y p q| ≤ 4*M*r x y := by
    rw [abs_div,abs_mul,abs_of_nonneg hy₀,abs_of_pos hb,div_le_iff₀ hb]
    apply (mul_le_mul_of_nonneg_right hv hy₀).trans
    linarith only [mul_le_mul_of_nonneg_left hy (mul_nonneg hm.le hr.le)]
  rw [he,abs_mul,abs_of_pos ht]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le)
  rw [abs_mul U₀]
  apply (mul_le_mul_of_nonneg_left (add_le_add hv'
    (mul_le_mul hu (defect h ht w) (abs_nonneg _) hm.le)) ht.le).trans
  linarith only [mul_pos (mul_pos hm hr) ht]

theorem speed (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (hS : 0 < S)
    (hw : t ∈ Parameters.window) (sw : Bool) (X Y d : ℝ) :
    |GraphPhase.v τ (left sw x y) (right sw x y) X Y d t -
      τ*(left sw X Y + 2*D x y*d)/D x y| ≤
    5000*axis (ω sw S X Y) (η sw x y S τ X Y)*S*r x y*τ := by
  obtain ⟨hm,hu,hv⟩ := coordinates h ht hS sw X Y
  obtain ⟨w₁,w₂⟩ := windows ht ht' hw
  rw [mul_assoc 5000 _ S]
  cases sw
  · exact first h ht w₁ hm hu hv d
  · rw [GraphPhase.v,add_comm (X*left true x y/GraphPhase.A _ _ _)]
    exact first h ht w₂ hm hu hv d


private theorem minor (h : Rates a b x y) (ht : 0 < τ) (w : Window τ p q)
    (hm : 0 < M) (hu : |U₀| ≤ M)
    (hv : |V₀-E x y/D x y*U₀| ≤ M*r x y*τ) :
    |V₀| * y*(1-y^2) ≤ 9*M*r x y*B y p q := by
  have hr := h.rpos
  have hy := h.y0
  have hx := h.Dlo.trans h.Dx
  have hx₀ : 0 < x := by linarith only [hx]
  have hd : 0 < D x y := by linarith only [h.Dlo]
  have dy := h.dy
  have he : E x y/D x y*(1-y^2) ≤ 5*y*r x y := by
    rw [RareBend.shear h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hu₁ : 1-x^2 ≤ 5*r x y*x := by
      linarith only [h.dx_le,mul_le_mul_of_nonneg_left hx hr.le,hr]
    linarith only [mul_le_mul_of_nonneg_left hu₁ (mul_nonneg hy dy.le)]
  have hv₁ : |V₀| ≤ M*r x y*τ + E x y/D x y*M := by
    have hsum := abs_add_le (V₀-E x y/D x y*U₀) (E x y/D x y*U₀)
    rw [sub_add_cancel] at hsum
    apply hsum.trans
    rw [abs_mul,abs_of_nonneg (div_nonneg h.Elo hd.le)]
    exact add_le_add hv (mul_le_mul_of_nonneg_left hu (div_nonneg h.Elo hd.le))
  have hv₂ : |V₀| * (1-y^2) ≤ M*r x y*τ + 5*y*r x y*M := by
    apply (mul_le_mul_of_nonneg_right hv₁ dy.le).trans
    rw [add_mul,mul_right_comm (E x y/D x y) M]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg y)))
      (mul_le_mul_of_nonneg_right he hm.le)
  obtain ⟨_,hy₂,_,hτy⟩ := w.Blo h ht
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hv₂ hy).trans
  linarith only [mul_le_mul_of_nonneg_left hy₂ (mul_nonneg hm.le hr.le),
    mul_le_mul_of_nonneg_left hτy (mul_nonneg hm.le hr.le)]

private theorem second (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (w : Window τ p q)
    (hm : 0 < M) (hu : |U₀| ≤ M)
    (hv : |V₀-E x y/D x y*U₀| ≤ M*r x y*τ) :
    |2*τ^2*p*q*(U₀*x*(1-x^2)/(A x p q)^2 - V₀*y*(1-y^2)/(B y p q)^2)| ≤
      5000*M*r x y*τ := by
  have hr := h.rpos
  have ha := w.Alo h
  have ha₀ : 0 < A x p q := by linarith only [ha]
  obtain ⟨hb,_,hτ,_⟩ := w.Blo h ht
  have h₁ : τ^2*|U₀*x*(1-x^2)/(A x p q)^2| ≤ 50*M*r x y := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg h.x0,abs_of_pos h.dx,
      abs_of_nonneg (sq_nonneg (A x p q)),← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (abs_nonneg U₀) h.x0) h.dx.le)
      (pow_le_one₀ ht.le ht')).trans
    apply (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) h.x1.le).trans hu) h.dx_le
      h.dx.le hm.le).trans
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha 2)
      (mul_nonneg hm.le hr.le)]
  have h₂ : τ^2*|V₀*y*(1-y^2)/(B y p q)^2| ≤ 144*M*r x y := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg h.y0,abs_of_pos h.dy,
      abs_of_nonneg (sq_nonneg (B y p q)),← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (mul_le_mul hτ (minor h ht w hm hu hv)
      (mul_nonneg (mul_nonneg (abs_nonneg _) h.y0) h.dy.le) (by positivity)).trans
    exact le_of_eq (by ring)
  have h₃ : τ^2*|U₀*x*(1-x^2)/(A x p q)^2 - V₀*y*(1-y^2)/(B y p q)^2| ≤
      194*M*r x y := by
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans
    rw [mul_add]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  rw [abs_mul,abs_of_pos (mul_pos (mul_pos (by positivity : 0 < 2*τ^2) w.pp) w.qp)]
  linarith only [mul_le_mul w.prod h₃ (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (by positivity),mul_pos (mul_pos hm hr) ht]

theorem accel (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (hS : 0 < S)
    (hw : t ∈ Parameters.window) (sw : Bool) (X Y : ℝ) :
    |GraphPhase.accel τ (left sw x y) (right sw x y) X Y t| ≤
    5000*axis (ω sw S X Y) (η sw x y S τ X Y)*S*r x y*τ := by
  obtain ⟨hm,hu,hv⟩ := coordinates h ht hS sw X Y
  obtain ⟨w₁,w₂⟩ := windows ht ht' hw
  rw [mul_assoc 5000 _ S]
  cases sw
  · exact second h ht ht' w₁ hm hu hv
  · rw [GraphPhase.accel,mul_right_comm (2*τ^2),abs_mul,abs_sub_comm,← abs_mul]
    exact second h ht ht' w₂ hm hu hv


/-- At the off-tangent threshold the velocity dominates the acceleration
and retains at least half of its leading term. -/
theorem far (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (hS : 0 < S)
    (hw : t ∈ Parameters.window) (sw : Bool) (X Y d : ℝ)
    (hz : 10000*axis (ω sw S X Y) (η sw x y S τ X Y)*S*r x y <
      |left sw X Y + 2*D x y*d|) :
    let l := left sw x y
    let m := right sw x y
    τ*|left sw X Y + 2*D x y*d|/2 ≤ |GraphPhase.v τ l m X Y d t| ∧
    |GraphPhase.accel τ l m X Y t| ≤ |GraphPhase.v τ l m X Y d t| := by
  intro l m
  have hd : 0 < D x y := by linarith only [h.Dlo]
  have he := abs_sub (GraphPhase.v τ l m X Y d t)
    (GraphPhase.v τ l m X Y d t - τ*(left sw X Y + 2*D x y*d)/D x y)
  rw [sub_sub_cancel,abs_div,abs_mul τ,abs_of_pos ht,abs_of_pos hd] at he
  have hp := (le_div_self (by positivity) hd h.Dhi).trans he
  have hv := speed h ht ht' hS hw sw X Y d
  have ha := accel h ht ht' hS hw sw X Y
  unfold l m at hp ⊢
  constructor <;> linarith only [hp,hv,ha,mul_lt_mul_of_pos_right hz ht]

end RareSlope

