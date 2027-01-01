import RareRootNear

/-! Matched localization of both branches in the drift coordinates.
Smallness of the w displacement supplies the factor b in the mixed
error term of the exact trigonometric expansion. -/
noncomputable section
namespace RareRoot
open Real CriticalGeometry

variable {a b x y τ s c w z ε S u v : ℝ}

theorem Rates.r_b (h : Rates a b x y) : r x y ≤ 4*b := by
  have hq := h.b0
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h.r2_le,mul_le_mul_of_nonneg_right h.ab hq.le]

theorem Rates.small (h : Rates a b x y) (g : Arc τ s c)
    (he : (10:ℝ)^40*b*ε ≤ (r x y*τ)^2) : 10^35*ε ≤ r x y*τ := by
  have hu := (mul_le_of_le_one_right h.rpos.le g.t1).trans h.r_b
  apply le_of_mul_le_mul_left _ h.b0
  linarith only [mul_le_mul_of_nonneg_left hu (mul_pos h.rpos g.t0).le,he,sq_nonneg (r x y*τ)]

theorem Rates.norm (h : Rates a b x y) (g : Arc τ s c) (w z : ℝ) :
    ‖reduced (D x y) (E x y) s c w z‖ ≤ 6 := by
  obtain ⟨hu,hv⟩ := RootSelect.symbol_bounds g.circle (cos_sq_add_sin_sq w)
    (cos_sq_add_sin_sq z) h.dBound h.eOne
  unfold reduced
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [hu,hv]

theorem Root.entries (h : Rates a b x y) (g : Arc τ s c) (w z : ℝ) :
    let M := Joint.tangent (D x y) (E x y) s c 1 w z
    |M.a| ≤ 3 ∧ |M.d| ≤ 3 := by
  have hp : (-sin w)^2 + cos w^2 = 1 := by rw [neg_sq,sin_sq_add_cos_sq]
  exact RootSelect.symbol_bounds g.circle hp (cos_sq_add_sin_sq z) h.dBound h.eOne

private theorem row {p q t m V : ℝ} (hp : |p| ≤ V) (hq : |q| ≤ V)
    (ht : |t| ≤ m) {u : ℝ} (hu : |u| ≤ m) : |p*t-q*u| ≤ 2*V*m := by
  have hv := (abs_nonneg _).trans hp
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hp ht (abs_nonneg _) hv,mul_le_mul hq hu (abs_nonneg _) hv]

theorem Root.inverse (f : Root τ x y s c w z) (h : Rates a b x y) (g : Arc τ s c)
    (u v : ℝ) :
    let M := Joint.tangent (D x y) (E x y) s c 1 w z
    r x y*τ*|v| ≤ 96*‖M.act u v‖ ∧ |D x y*u+E x y*v| ≤ 64*‖M.act u v‖ := by
  let M := Joint.tangent (D x y) (E x y) s c 1 w z
  have h₁ : |M.a*u+M.b*v| ≤ ‖M.act u v‖ := by
    simpa [Block.act] using Complex.abs_re_le_norm (M.act u v)
  have h₂ : |M.d*u+M.e*v| ≤ ‖M.act u v‖ := by
    simpa [Block.act] using Complex.abs_im_le_norm (M.act u v)
  have hf : r x y*τ/16 ≤ |M.det| := f.det
  have ht := mul_pos h.rpos g.t0
  obtain ⟨ha,hd⟩ := entries h g w z
  change |M.a| ≤ 3 at ha
  change |M.d| ≤ 3 at hd
  constructor
  · have hb := row ha hd h₂ h₁
    rw [show M.a*(M.d*u+M.e*v)-M.d*(M.a*u+M.b*v) = M.det*v by unfold Block.det; ring,
      abs_mul] at hb
    change _ ≤ 96*‖M.act u v‖
    linarith only [hb,mul_le_mul_of_nonneg_right hf (abs_nonneg v)]
  · have hb := row f.fst f.snd h₂ h₁
    change |(M.a*E x y-M.b*D x y)*(M.d*u+M.e*v) -
      (M.d*E x y-M.e*D x y)*(M.a*u+M.b*v)| ≤ _ at hb
    rw [show (M.a*E x y-M.b*D x y)*(M.d*u+M.e*v) -
      (M.d*E x y-M.e*D x y)*(M.a*u+M.b*v) = M.det*(D x y*u+E x y*v) by unfold Block.det; ring,
      abs_mul] at hb
    change _ ≤ 64*‖M.act u v‖
    apply le_of_mul_le_mul_left _ ht
    linarith only [hb,mul_le_mul_of_nonneg_right hf (abs_nonneg (D x y*u+E x y*v))]

theorem Root.linear (f : Root τ x y s c w z) (h : Rates a b x y) (g : Arc τ s c)
    (hs : ‖reduced (D x y) (E x y) s c (w+u) (z+v)‖ ≤ ε) :
    ‖(Joint.tangent (D x y) (E x y) s c 1 w z).act (sin u*cos v) (cos u*sin v)‖ ≤
      ε + 6*(|sin u| * |sin v|) := by
  rw [Joint.expansion _ _ _ _ 1 _ _ _ _ zero_lt_one,f.zero,mul_zero,zero_add,one_mul] at hs
  have bound {A B : ℂ} (hA : ‖A+B‖ ≤ ε) : ‖A‖ ≤ ε + ‖B‖ := by
    simpa using (norm_sub_le (A+B) B).trans (add_le_add hA le_rfl)
  apply (bound hs).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_comm (6:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.norm g _ _) (by positivity))

theorem Root.sine (f : Root τ x y s c w z) (h : Rates a b x y) (g : Arc τ s c)
    (he : (10:ℝ)^40*b*ε ≤ (r x y*τ)^2)
    (hw : r x y*τ * |sin u| ≤ 896*b*ε)
    (hs : ‖reduced (D x y) (E x y) s c (w+u) (z+v)‖ ≤ ε) :
    r x y*τ * |sin v| ≤ 256*ε ∧
      |D x y * (sin u*cos v) + E x y * (cos u*sin v)| ≤ 128*ε := by
  have ht := mul_pos h.rpos g.t0
  have hu : 10000*|sin u| ≤ r x y*τ := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [he,hw,sq_nonneg (r x y*τ)]
  have hcos : 1/2 ≤ |cos u| := by
    have h₀ := hu.trans (g.t_le h)
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    have he' := pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h₀] : |sin u| ≤ 1/2) 2
    rw [sq_abs] at he'
    linarith only [he',sin_sq_add_cos_sq u]
  obtain ⟨h₁,h₂⟩ := f.inverse h g (sin u*cos v) (cos u*sin v)
  have hl := f.linear h g hs
  have hp := (norm_nonneg _).trans hs
  have hb := mul_le_mul_of_nonneg_right hu (abs_nonneg (sin v))
  have hv : r x y*τ * |sin v| ≤ 256*ε := by
    rw [abs_mul] at h₁
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcos (abs_nonneg (sin v))) ht.le
    linarith only [h₁,hl,hb,hh,hp]
  exact ⟨hv,by linarith only [hv,h₂,hl,hb,hp]⟩

private theorem chord {t u : ℝ} (ht : |t| ≤ 2*|sin t|) :
    |t - sin t*cos u| ≤ |t| * (|t|+|u|) := by
  have h₂ : |t| ≤ 2 := by linarith only [ht,abs_sin_le_one t]
  have hc : |1-cos u| ≤ |u| := by
    simpa only [cos_zero,zero_sub,abs_neg] using abs_cos_sub_cos_le 0 u
  rw [show t-sin t*cos u = (t-sin t) + sin t*(1-cos u) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [abs_sub_sin_le t,mul_le_mul_of_nonneg_right h₂ (sq_nonneg |t|),
    mul_le_mul abs_sin_le_abs hc (abs_nonneg _) (abs_nonneg t),sq_nonneg |t|]

private theorem chord_error {t u v : ℝ} (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hp : 0 ≤ ε) (he : 10^40*b*ε ≤ t^2)
    (hu : t * |u| ≤ 1792*b*ε) (hv : t * |v| ≤ 512*ε) :
    (|u|+b*|v|) * (|u|+|v|) ≤ ε := by
  have h₁ : t*(|u|+b*|v|) ≤ 2304*b*ε := by
    linarith only [hu,mul_le_mul_of_nonneg_left hv hb.le]
  have h₂ : t*(|u|+|v|) ≤ 1408*ε := by
    linarith only [hu,hv,mul_le_mul_of_nonneg_right hb' hp]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [mul_le_mul h₁ h₂ (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right he hp,mul_nonneg hb.le (sq_nonneg ε)]

theorem Root.affine (f : Root τ x y s c w z) (h : Rates a b x y) (g : Arc τ s c)
    (he : (10:ℝ)^40*b*ε ≤ (r x y*τ)^2)
    (hu : |u| ≤ 2*|sin u|) (hv : |v| ≤ 2*|sin v|)
    (hw : r x y*τ * |sin u| ≤ 896*b*ε)
    (hs : ‖reduced (D x y) (E x y) s c (w+u) (z+v)‖ ≤ ε) :
    |u+E x y/D x y*v| ≤ 300*ε ∧ r x y*τ * |v| ≤ 512*ε := by
  have hp := (norm_nonneg _).trans hs
  have ht := mul_pos h.rpos g.t0
  obtain ⟨h₁,h₂⟩ := f.sine h g he hw hs
  have hx : r x y*τ * |u| ≤ 1792*b*ε := by
    linarith only [mul_le_mul_of_nonneg_left hu ht.le,hw]
  have hy : r x y*τ * |v| ≤ 512*ε := by
    linarith only [mul_le_mul_of_nonneg_left hv ht.le,h₁]
  refine ⟨?_,hy⟩
  have h₃ := chord_error ht h.b0 h.b1 hp he hx hy
  have h₄ : |D x y*(u-sin u*cos v)| ≤ |u| * (|u|+|v|) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.dBound).trans (chord hu)
  have h₅ : |E x y*(v-cos u*sin v)| ≤ b*(|v| * (|u|+|v|)) := by
    rw [abs_mul,mul_comm (cos u),add_comm |u|]
    exact mul_le_mul h.eBound (chord hv) (abs_nonneg _) h.b0.le
  have h₆ : |D x y*u+E x y*v| ≤ 129*ε := by
    rw [show D x y*u+E x y*v = D x y * (sin u*cos v) + E x y * (cos u*sin v) +
      (D x y*(u-sin u*cos v)+E x y*(v-cos u*sin v)) by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add h₂ ((abs_add_le _ _).trans (add_le_add h₄ h₅))).trans
    linarith only [h₃]
  have hd : 0 < D x y := by linarith only [h.Dlo]
  rw [show u+E x y/D x y*v = (D x y*u+E x y*v)/D x y by field_simp,
    abs_div,abs_of_pos hd,div_le_iff₀ hd]
  linarith only [h₆,hp,mul_le_mul_of_nonneg_right h.Dlo hp]

theorem frame_bound (hp : 0 < S) (hr : 0 < r x y) (ht : 0 < τ)
    (hu : |u+E x y/D x y*v| ≤ 300*ε) (hv : r x y*τ * |v| ≤ 512*ε) :
    ‖frame x y S τ u v‖ ≤ 812*ε*S := by
  unfold frame
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp,
    abs_of_pos (mul_pos (mul_pos hp hr) ht)]
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hv hp.le]

def Match (x y S τ w z p q : ℝ) : Prop :=
  ∃ (m n : ℤ) (u v : ℝ), w = p+u+m*π ∧ z = q+v+n*π ∧ ‖frame x y S τ u v‖ ≤ 1

theorem Root.matching {p q : ℝ} (f : Root τ x y s c p q)
    (h : Rates a b x y) (g : Arc τ s c) (hS : 0 < S)
    (he : (10:ℝ)^40*b*ε ≤ (r x y*τ)^2) (he' : 812*ε*S ≤ 1)
    (hw : r x y*τ * |sin (w-p)| ≤ 896*b*ε)
    (hs : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    Match x y S τ w z p q := by
  obtain ⟨m,u,h₁,hu⟩ := MatchedRoot.lift (w-p)
  obtain ⟨n,v,h₂,hv⟩ := MatchedRoot.lift (z-q)
  have h₃ : w = p+u+m*π := by linarith only [h₁]
  have h₄ : z = q+v+n*π := by linarith only [h₂]
  rw [h₁,sin_add_int_mul_pi,abs_mul,abs_neg_one_zpow,one_mul] at hw
  rw [h₃,h₄,MatchedRoot.period] at hs
  obtain ⟨h₅,h₆⟩ := f.affine h g he hu hv hw hs
  exact ⟨m,n,u,v,h₃,h₄,(frame_bound hS h.rpos g.t0 h₅ h₆).trans he'⟩

theorem selectPulled {T : ℝ} (h : Rates a b x y) (g : Arc τ (sin T) (cos T))
    (k : Scale a τ S) (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S)) :
    Match x y S τ w z (w₀ x (sin T) (cos T)) (z₀ y (sin T) (cos T)) ∨
    Match x y S τ (w-π/2) (z-π/2) (z₀ x (sin T) (cos T)) (w₀ y (sin T) (cos T)) := by
  have hS := k.pos h.a0 g.t0
  let ε := 1/(200000*S)
  have he : ε ≤ 1/S :=
    div_le_div_of_nonneg_left zero_le_one hS (by linarith only [hS])
  have he' : 812*ε*S ≤ 1 := by unfold ε; field_simp; norm_num
  obtain ⟨hb,hg⟩ := k.bound h g he
  have hs : ‖reduced (D x y) (E x y) (sin T) (cos T) w z‖ ≤ ε := by
    rw [pulled_eq,norm_mul,multiplier_norm,h.hd,h.he] at hp
    unfold ε
    rw [le_div_iff₀ (by positivity)] at hp ⊢
    linarith only [hp]
  rcases select h g hb hs with h₁|h₂
  · exact Or.inl ((first h g).matching h g hS hg he' h₁ hs)
  · obtain ⟨m,n,u,v,hw,hz,hf⟩ := (second h g).matching h g hS hg he' h₂ hs
    exact Or.inr ⟨m,n,u,v,by linarith only [hw],by linarith only [hz],hf⟩

end RareRoot
