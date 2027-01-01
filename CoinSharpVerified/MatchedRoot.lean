import Joint
import SmoothPartition

/-!
Matched localization on either regular branch in §§4.2–4.4. The small
error threshold is given for the full pulled symbol. Projective angular
distances are lifted to displacements modulo π at the end.
-/
noncomputable section
namespace MatchedRoot
open Real CriticalGeometry


/-- Common geometry of critical and noncritical regular charts.
The second rate may exceed τ. -/
structure Regular (τ x y s c : ℝ) : Prop where
  t0 : 0 < τ
  t1 : τ ≤ 1
  s0 : τ/4 ≤ s
  s1 : s ≤ 2*τ
  c0 : 1/4 ≤ c
  circle : c^2+s^2 = 1
  x0 : 0 ≤ x
  x1 : x ≤ 9/10
  y0 : 0 ≤ y
  y1 : y ≤ 9/10

variable {τ x y s c w z ε : ℝ}

theorem regular (h : Arc τ x y s c) : Regular τ x y s c :=
  ⟨h.t0,h.t1,h.s0,h.s1,h.c0,h.circle,h.x0,h.x1,h.y0,h.y1⟩

theorem Regular.arc (h : Regular τ x y s c) (hy : y ≤ τ) : Arc τ x y s c :=
  ⟨h.t0,h.t1,h.s0,h.s1,h.c0,h.circle,h.x0,h.x1,h.y0,h.y1,hy⟩

theorem Regular.swap (h : Regular τ x y s c) : Regular τ y x s c :=
  ⟨h.t0,h.t1,h.s0,h.s1,h.c0,h.circle,h.y0,h.y1,h.x0,h.x1⟩

/-- The angle-independent D,E identities from CriticalGeometry.Arc apply
to every rate pair. A fixed admissible angle suffices for these identities. -/
private theorem Regular.rates (h : Regular τ x y s c) : Arc 1 x y (3/5) (4/5) :=
  ⟨by norm_num,le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,
    h.x0,h.x1,h.y0,h.y1,by linarith only [h.y1]⟩

theorem Regular.sp (h : Regular τ x y s c) : 0 < s := by linarith only [h.t0,h.s0]

theorem Regular.cp (h : Regular τ x y s c) : 0 < c := by linarith only [h.c0]

theorem Regular.sc (h : Regular τ x y s c) : τ/16 ≤ s*c := by
  linarith only [mul_le_mul h.s0 h.c0 (by norm_num) h.sp.le]

theorem Regular.Lpos (h : Regular τ x y s c) : 0 < L x s c := by
  have hc := h.cp
  unfold L
  positivity

theorem Regular.Bpos (h : Regular τ x y s c) : 0 < B y s c := by
  have hs := h.sp
  unfold B
  positivity

theorem Regular.dBound (h : Regular τ x y s c) : |D x y| ≤ 1 := by
  rw [abs_of_nonneg h.rates.Dnonneg]
  linarith only [h.rates.Dle,h.x1]

theorem Regular.eBound (h : Regular τ x y s c) : |E x y| ≤ 1 := by
  rw [abs_of_nonneg h.rates.Enonneg]
  linarith only [h.rates.Ele,h.y1]

private theorem polar {a : ℝ} (b : ℝ) (ha : 0 < a) :
    cos (arctan (b/a)) = a/√(a^2+b^2) ∧ sin (arctan (b/a)) = b/√(a^2+b^2) := by
  rw [cos_arctan,sin_arctan,show 1+(b/a)^2 = (a^2+b^2)/a^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq ha.le]
  constructor <;> field_simp

theorem Regular.trig (h : Regular τ x y s c) :
    cos (w₀ x s c) = c/L x s c ∧ sin (w₀ x s c) = x*s/L x s c ∧
    cos (z₀ y s c) = s/B y s c ∧ sin (z₀ y s c) = -(y*c)/B y s c := by
  have hw := polar (x*s) h.cp
  have hz := polar (y*c) h.sp
  rw [mul_pow] at hw hz
  rw [w₀,z₀,cos_neg,sin_neg,neg_div]
  exact ⟨hw.1,hw.2,hz.1,congrArg Neg.neg hz.2⟩

theorem Regular.root (h : Regular τ x y s c) :
    reduced (D x y) (E x y) s c (w₀ x s c) (z₀ y s c) = 0 := by
  obtain ⟨hc,hs,hd,he⟩ := h.trig
  have hl := h.Lpos
  have hb := h.Bpos
  rw [reduced,hc,hs,hd,he]
  have r : Chart.R (D x y) (E x y) c s (c/L x s c) (x*s/L x s c)
      (s/B y s c) (-(y*c)/B y s c) = 0 := by
    unfold Chart.R
    rw [h.rates.Drel]
    field_simp
    ring
  have i : Chart.I (D x y) (E x y) c s (c/L x s c) (x*s/L x s c)
      (s/B y s c) (-(y*c)/B y s c) = 0 := by
    unfold Chart.I
    rw [h.rates.Erel]
    field_simp
    ring
  simp [r,i]

theorem Regular.atRoot (h : Regular τ x y s c) :
    Joint.tangent (D x y) (E x y) s c 1 (w₀ x s c) (z₀ y s c) = J 1 x y s c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.trig
  obtain ⟨ha,hb,hd,he⟩ := Rotation.entries _ _ _ _ _ _ _ _ h.Lpos.ne' h.Bpos.ne'
    (Lsq _ _ _) (Bsq _ _ _) h.rates.Drel h.rates.Erel
  simp only [neg_div] at ha hd
  simp only [Joint.tangent,J,h₁,h₂,h₃,h₄,neg_div,neg_neg,ha,hb,hd,he]

theorem Regular.det (h : Regular τ x y s c) : τ/480 ≤ (J 1 x y s c).det := by
  have hj : (J 1 x y s c).det = s*c*(1-E x y*y-D x y*x) := by
    simp only [Block.det,J,div_one]
    exact Chart.jacobian _ _ _ _ _ _ _ _ h.Lpos.ne' h.Bpos.ne'
  rw [hj]
  exact le_trans (by right; ring) (mul_le_mul h.sc h.rates.gap
    (by norm_num) (mul_nonneg h.sp.le h.cp.le))

theorem Regular.entries (h : Regular τ x y s c) :
    |(J 1 x y s c).a| ≤ 3 ∧ |(J 1 x y s c).b| ≤ 3 ∧
    |(J 1 x y s c).d| ≤ 3 ∧ |(J 1 x y s c).e| ≤ 3 := by
  rw [← h.atRoot]
  have hp (t : ℝ) : (-sin t)^2 + cos t^2 = 1 := by rw [neg_sq,sin_sq_add_cos_sq]
  obtain ⟨ha,hd⟩ := RootSelect.symbol_bounds h.circle (hp (w₀ x s c))
    (cos_sq_add_sin_sq (z₀ y s c)) h.dBound h.eBound
  obtain ⟨hb,he⟩ := RootSelect.symbol_bounds h.circle (cos_sq_add_sin_sq (w₀ x s c))
    (hp (z₀ y s c)) h.dBound h.eBound
  simp only [Joint.tangent,div_one]
  exact ⟨ha,hb,hd,he⟩

theorem Regular.normBound (h : Regular τ x y s c) (w z : ℝ) :
    ‖reduced (D x y) (E x y) s c w z‖ ≤ 6 := by
  obtain ⟨hu,hv⟩ := RootSelect.symbol_bounds h.circle (cos_sq_add_sin_sq w)
    (cos_sq_add_sin_sq z) h.dBound h.eBound
  unfold reduced
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [hu,hv]

private theorem row {a b p q U : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (hp : |p| ≤ U) (hq : |q| ≤ U) : |a*p+b*q| ≤ 6*U := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hp (abs_nonneg _) (by norm_num))
    (mul_le_mul hb hq (abs_nonneg _) (by norm_num))).trans (le_of_eq (by ring))

theorem Regular.inverse (h : Regular τ x y s c) (u v : ℝ) :
    τ * max |u| |v| ≤ 2880 * ‖(J 1 x y s c).act u v‖ := by
  let m := J 1 x y s c
  obtain ⟨ha,hb,hd,he⟩ := h.entries
  have h1 : |m.a*u+m.b*v| ≤ ‖m.act u v‖ := by
    simpa [Block.act] using Complex.abs_re_le_norm (m.act u v)
  have h2 : |m.d*u+m.e*v| ≤ ‖m.act u v‖ := by
    simpa [Block.act] using Complex.abs_im_le_norm (m.act u v)
  have hδ : τ/480 ≤ m.det := h.det
  have ht := h.t0
  have bound (w : ℝ) (hw : |m.det*w| ≤ 6*‖m.act u v‖) :
      τ * |w| ≤ 2880 * ‖m.act u v‖ := by
    rw [abs_mul,abs_of_nonneg (by linarith only [hδ,ht] : 0 ≤ m.det)] at hw
    linarith only [hw,mul_le_mul_of_nonneg_right hδ (abs_nonneg w)]
  rw [mul_max_of_nonneg _ _ ht.le]
  refine max_le (bound u ?_) (bound v ?_)
  · rw [show m.det*u = m.e*(m.a*u+m.b*v)+(-m.b)*(m.d*u+m.e*v) by unfold Block.det; ring]
    exact row he (by rwa [abs_neg]) h1 h2
  · rw [show m.det*v = (-m.d)*(m.a*u+m.b*v)+m.a*(m.d*u+m.e*v) by unfold Block.det; ring]
    exact row (by rwa [abs_neg]) ha h1 h2

theorem Regular.linear (h : Regular τ x y s c) {r t : ℝ}
    (hsmall : ‖reduced (D x y) (E x y) s c (w₀ x s c+r) (z₀ y s c+t)‖ ≤ ε) :
    ‖(J 1 x y s c).act (sin r*cos t) (cos r*sin t)‖ ≤
      ε + 6*|sin r| * |sin t| := by
  rw [Joint.expansion _ _ _ _ _ _ _ _ _ zero_lt_one,h.root,mul_zero,zero_add,h.atRoot,
    one_mul] at hsmall
  let U := (J 1 x y s c).act (sin r*cos t) (cos r*sin t)
  let V := (↑(sin r*sin t):ℂ) * reduced (D x y) (E x y) s c (w₀ x s c+π/2) (z₀ y s c+π/2)
  have hv : ‖V‖ ≤ 6*|sin r| * |sin t| := by
    unfold V
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.normBound _ _) (by positivity)).trans (le_of_eq (by ring))
  have huv : ‖U‖ ≤ ‖U+V‖+‖V‖ := by simpa using norm_sub_le (U+V) V
  exact huv.trans (add_le_add hsmall hv)

/-- Either small angular residual suffices to control both. The argument
uses the unscaled Jacobian and so also applies when the other branch
is of noncritical type. -/
theorem Regular.residual (h : Regular τ x y s c) {r t : ℝ}
    (hnear : min |sin r| |sin t| ≤ τ/1000000)
    (hsmall : ‖reduced (D x y) (E x y) s c (w₀ x s c+r) (z₀ y s c+t)‖ ≤ ε) :
    τ * max |sin r| |sin t| ≤ 6000*ε := by
  have hx := h.t0
  have hu := h.t1
  have hm : |sin r| * |sin t| ≤ τ/1000000*max |sin r| |sin t| := by
    rw [← min_mul_max]
    exact mul_le_mul_of_nonneg_right hnear (le_max_of_le_left (abs_nonneg _))
  have hl : max |sin r| |sin t| * (1/2) ≤
      max |sin r*cos t| |cos r*sin t| := by
    rw [abs_mul,abs_mul]
    rcases le_total |sin r| |sin t| with hr|hr
    · rw [min_eq_left hr] at hnear
      rw [max_eq_right hr,mul_comm]
      exact (mul_le_mul_of_nonneg_right (Joint.half (by linarith : |sin r| ≤ 1/2))
        (abs_nonneg _)).trans (le_max_right _ _)
    · rw [min_eq_right hr] at hnear
      rw [max_eq_left hr]
      exact (mul_le_mul_of_nonneg_left (Joint.half (by linarith : |sin t| ≤ 1/2))
        (abs_nonneg _)).trans (le_max_left _ _)
  have hb := (mul_le_mul_of_nonneg_left hl hx.le).trans
    ((h.inverse _ _).trans (mul_le_mul_of_nonneg_left (h.linear hsmall) (by norm_num)))
  linarith only [hm,hb,(norm_nonneg _).trans hsmall]

/-- Exchanging the rates and the transverse variables with a quarter turn
is an involution modulo π. It sends the second graph into the first. -/
theorem swapReduced (D E s c w z : ℝ) :
    reduced E D s c (z-π/2) (w-π/2) = -reduced D E s c w z := by
  unfold reduced Chart.R Chart.I
  rw [cos_sub_pi_div_two,cos_sub_pi_div_two,sin_sub_pi_div_two,sin_sub_pi_div_two]
  push_cast
  ring

theorem swapPulled (a b T w z : ℝ) :
    pulled a (1-b) T (z-π/2) (w-π/2) = pulled a b T w z := by
  have hm : multiplier T (z-π/2) (w-π/2) = -multiplier T w z := by
    rw [multiplier,multiplier,show w-π/2+(z-π/2)+π/2-T = (z+w+π/2-T)-π by ring,
      Rotation.trig,Rotation.trig,cos_sub_pi,sin_sub_pi]
    push_cast
    ring
  rw [pulled_eq,pulled_eq,hm,show 1-a-(1-b) = b-a by ring,
    show 1-b-a = 1-a-b by ring,swapReduced,neg_mul_neg]

theorem Regular.swapSmall (hsmall : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    ‖reduced (D y x) (E y x) s c (z-π/2) (w-π/2)‖ ≤ ε := by
  rw [show D y x = E x y by unfold D E; rw [mul_comm (y^2)],
    show E y x = D x y by unfold D E; rw [mul_comm (y^2)],swapReduced,norm_neg]
  exact hsmall

theorem Regular.near (h : Regular τ x y s c) (hε : ε ≤ τ^2/11000000000)
    (hsmall : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    |sin (w-w₀ x s c)| ≤ τ/1000000 ∨
      |sin (w-π/2-z₀ x s c)| ≤ τ/1000000 := by
  have hsc := mul_pos h.sp h.cp
  have hg : 1/10 ≤ 1-E x y*y := by
    linarith only [mul_le_mul h.rates.Ele h.y1 h.y0 (by linarith only [h.y0] : 0 ≤ y),
      mul_le_mul_of_nonneg_right h.y1 (by norm_num : (0:ℝ) ≤ 9/10)]
  have ht := RootSelect.threshold h.t0 (show τ/16 ≤ |s*c| by rw [abs_of_pos hsc]; exact h.sc)
    (show ε ≤ τ^2/10240000000 by linarith only [hε,sq_nonneg τ])
  rcases RootSelect.select h.circle (cos_sq_add_sin_sq w) (cos_sq_add_sin_sq z)
    h.x0 h.x1 h.rates.Drel h.rates.Erel hg h.dBound h.eBound (ε:=ε)
    (by simpa [reduced] using (Complex.abs_re_le_norm _).trans hsmall)
    (by simpa [reduced] using (Complex.abs_im_le_norm _).trans hsmall)
    (abs_pos.mpr hsc.ne') with h₁|h₂
  · left
    rw [RootSelect.sin_dist w h.Lpos h.trig.1 h.trig.2.1]
    exact h₁.trans ht
  · right
    rw [RootSelect.sin_dist (w-π/2) h.swap.Bpos h.swap.trig.2.2.1 h.swap.trig.2.2.2,
      RootSelect.dist,cos_sub_pi_div_two,sin_sub_pi_div_two,RootSelect.len,
      show -cos w*s-sin w* -(x*c) = sin w*(x*c)-cos w*s by ring,neg_sq,
      add_comm (s^2)]
    exact h₂.trans ht

/-- A nearest angular lift modulo π, with a quantitative chord bound. -/
theorem lift (a : ℝ) : ∃ k : ℤ, ∃ r : ℝ, a = r+k*π ∧ |r| ≤ 2*|sin r| := by
  obtain ⟨k,hk⟩ := (existsUnique_sub_zsmul_mem_Ico pi_pos a (-π/2)).exists
  rw [zsmul_eq_mul] at hk
  let r := a-k*π
  refine ⟨k,r,by unfold r; ring,?_⟩
  have hu : |r| ≤ π/2 := abs_le.mpr ⟨by unfold r; linarith only [hk.1],
    by unfold r; linarith only [hk.2]⟩
  have hb := mul_le_sin (abs_nonneg _) hu
  have hl : 1/2 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    linarith only [pi_lt_four]
  apply le_trans _ (show 2*sin |r| ≤ 2*|sin r| from ?_)
  · linarith only [hb,mul_le_mul_of_nonneg_right hl (abs_nonneg r)]
  · rcases le_total 0 r with h|h
    · rw [abs_of_nonneg h]
      linarith only [le_abs_self (sin r)]
    · rw [abs_of_nonpos h,sin_neg]
      linarith only [neg_le_abs (sin r)]

theorem period (d e s c w z : ℝ) (m n : ℤ) :
    ‖reduced d e s c (w+m*π) (z+n*π)‖ = ‖reduced d e s c w z‖ := by
  have h : reduced d e s c (w+m*π) (z+n*π) =
      (((-1:ℝ)^m * (-1:ℝ)^n : ℝ):ℂ) * reduced d e s c w z := by
    unfold reduced Chart.R Chart.I
    rw [sin_add_int_mul_pi,sin_add_int_mul_pi,cos_add_int_mul_pi,cos_add_int_mul_pi]
    push_cast
    ring
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_neg_one_zpow,abs_neg_one_zpow,one_mul,one_mul]

private theorem quadratic {r : ℝ} (hτ : 0 < τ) (hε : ε ≤ τ^2/11000000000)
    (hr : τ*|r| ≤ 12000*ε) : |r|^2 ≤ ε/70 := by
  have hn : 0 ≤ ε := by linarith only [hr,mul_nonneg hτ.le (abs_nonneg r)]
  have hs := pow_le_pow_left₀ (mul_nonneg hτ.le (abs_nonneg _)) hr 2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hτ)
  linarith only [hs,mul_le_mul_of_nonneg_right hε hn,mul_nonneg (sq_nonneg τ) hn]

private theorem displacement {r t : ℝ} (hr : |r| ≤ 2*|sin r|)
    (hr₂ : |r|^2 ≤ ε/70) (ht₂ : |t|^2 ≤ ε/70) :
    |r - sin r*cos t| ≤ ε/30 := by
  have hr' : |r| ≤ 2 := by linarith only [hr,abs_sin_le_one r]
  have hc : |1-cos t| ≤ |t| := by
    simpa only [cos_zero,zero_sub,abs_neg] using abs_cos_sub_cos_le 0 t
  rw [show r-sin r*cos t = (r-sin r) + sin r*(1-cos t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hs := abs_sub_sin_le r
  linarith only [hr₂,ht₂,sq_nonneg |r|,hs,mul_le_mul_of_nonneg_right hr' (sq_nonneg |r|),
    mul_le_mul abs_sin_le_abs hc (abs_nonneg _) (abs_nonneg r),sq_nonneg (|r|-|t|)]

theorem Regular.forward (h : Regular τ x y s c) {r t U : ℝ}
    (hr : |r| ≤ U) (ht : |t| ≤ U) :
    ‖(J 1 x y s c).act r t‖ ≤ 12*U := by
  obtain ⟨ha,hb,hd,he⟩ := h.entries
  unfold Block.act
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [row ha hb hr ht,row hd he hr ht]

/-- The affine Jacobian neighborhood in §4.2 always holds. In the
critical case the fixed-coordinate transverse bounds in §4.4 also hold. -/
def Match (τ x y s c w z ε : ℝ) : Prop :=
  ∃ (m n : ℤ) (r t : ℝ),
    w = w₀ x s c + r + m*π ∧ z = z₀ y s c + t + n*π ∧
    τ*|r| ≤ 12000*ε ∧ τ*|t| ≤ 12000*ε ∧
    ‖(J 1 x y s c).act r t‖ ≤ 2*ε ∧
    (y ≤ τ → |r| ≤ 80000*ε ∧ τ*|t| ≤ 80000*ε)

private theorem linearError (h : Regular τ x y s c) {r t : ℝ}
    (hr : |r| ≤ 2*|sin r|) (ht : |t| ≤ 2*|sin t|)
    (hr₂ : |r|^2 ≤ ε/70) (ht₂ : |t|^2 ≤ ε/70)
    (hsmall : ‖reduced (D x y) (E x y) s c (w₀ x s c+r) (z₀ y s c+t)‖ ≤ ε) :
    ‖(J 1 x y s c).act r t‖ ≤ 2*ε := by
  have he : |t - cos r*sin t| ≤ ε/30 := by
    rw [mul_comm (cos r)]
    exact displacement ht ht₂ hr₂
  let m := J 1 x y s c
  have eq : m.act r t = m.act (sin r*cos t) (cos r*sin t) +
      m.act (r-sin r*cos t) (t-cos r*sin t) := by
    unfold Block.act
    push_cast
    ring
  have hA := h.linear hsmall
  have hB := h.forward (displacement hr hr₂ ht₂) he
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add hA hB).trans
  have hst := mul_le_mul (abs_sin_le_abs (x:=r)) (abs_sin_le_abs (x:=t))
    (abs_nonneg _) (abs_nonneg r)
  linarith only [hst,hr₂,ht₂,sq_nonneg (|r|-|t|),sq_nonneg |r|]

theorem Regular.matchOfNear (h : Regular τ x y s c) (hε : ε ≤ τ^2/11000000000)
    (hsmall : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε)
    (hnear : min |sin (w-w₀ x s c)| |sin (z-z₀ y s c)| ≤ τ/1000000) :
    Match τ x y s c w z ε := by
  obtain ⟨m,r,hw,hr⟩ := lift (w-w₀ x s c)
  obtain ⟨n,t,hz,ht⟩ := lift (z-z₀ y s c)
  rw [hw,hz,sin_add_int_mul_pi,sin_add_int_mul_pi,abs_mul,abs_mul,
    abs_neg_one_zpow,abs_neg_one_zpow,one_mul,one_mul] at hnear
  have hw' : w = w₀ x s c + r + m*π := by linarith only [hw]
  have hz' : z = z₀ y s c + t + n*π := by linarith only [hz]
  rw [hw',hz',period] at hsmall
  have hmax := h.residual hnear hsmall
  have hτ := h.t0
  rw [mul_max_of_nonneg _ _ hτ.le,max_le_iff] at hmax
  have h₁ : τ*|r| ≤ 12000*ε := by
    linarith only [mul_le_mul_of_nonneg_left hr hτ.le,hmax.1]
  have h₂ : τ*|t| ≤ 12000*ε := by
    linarith only [mul_le_mul_of_nonneg_left ht hτ.le,hmax.2]
  refine ⟨m,n,r,t,hw',hz',h₁,h₂,
    linearError h hr ht (quadratic hτ hε h₁) (quadratic hτ hε h₂) hsmall,?_⟩
  intro hy
  have he : ε ≤ τ/1000000 := by nlinarith only [hε,hτ,h.t1]
  have hsin : |sin r| ≤ τ/1000000 := by
    apply le_of_mul_le_mul_left _ hτ
    linarith only [hmax.1,hε,sq_nonneg τ]
  obtain ⟨h₃,h₄⟩ := Joint.joint (h.arc hy) he hsin hsmall
  exact ⟨by linarith only [hr,h₃],by linarith only [mul_le_mul_of_nonneg_left ht hτ.le,h₄]⟩

/-- Matching both angular coordinates. A small w residual can be the
second coordinate after swapping branches, which is why matchOfNear
uses the smaller of the two sines. -/
theorem select (h : Regular τ x y s c) (hε : ε ≤ τ^2/11000000000)
    (hsmall : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    Match τ x y s c w z ε ∨ Match τ y x s c (z-π/2) (w-π/2) ε := by
  rcases h.near hε hsmall with hw|hw
  · exact Or.inl (h.matchOfNear hε hsmall ((min_le_left _ _).trans hw))
  · exact Or.inr (h.swap.matchOfNear hε (Regular.swapSmall hsmall) ((min_le_right _ _).trans hw))

variable {a b S T H : ℝ}

/-- Scale condition that suffices both for matching and for the lower
bounds on the symbol and its directional derivative on the radius-two
disk at every dyadic scale k ≤ 1/S. -/
def Scale (τ S : ℝ) : Prop := 2211840 ≤ S*τ^2

theorem scaleOfEnd (hS : 0 < S) (hτ : 1500/√S ≤ τ) : Scale τ S := by
  rw [div_le_iff₀ (by positivity)] at hτ
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1500) hτ 2
  rw [mul_pow,Real.sq_sqrt hS.le] at he
  unfold Scale
  linarith only [he]

theorem Scale.small {k : ℝ} (h : Scale τ S) (hS : 0 < S) (hτ : 0 < τ)
    (hk : k ≤ 1/S) : 48*k*2/τ^2 ≤ 1/23040 := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hS
  rw [le_div_iff₀ hS] at hk
  unfold Scale at h
  linarith only [h,hk]

/-- The full pulled symbol has norm twice the reduced norm. -/
theorem selectPulled (h : Regular τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y) (hS : 0 < S) (hs : Scale τ S)
    (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S)) :
    Match τ x y (sin T) (cos T) w z (1/(200000*S)) ∨
    Match τ y x (sin T) (cos T) (z-π/2) (w-π/2) (1/(200000*S)) := by
  apply select h
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold Scale at hs
    linarith only [hs]
  · rw [pulled_eq,norm_mul,multiplier_norm,hd,he] at hp
    rw [le_div_iff₀ (by positivity)] at hp ⊢
    linarith only [hp]

theorem Match.critical (h : Match τ x y s c w z (1/(200000*S))) (hS : 0 < S)
    (hτ : 0 < τ) (hy : y ≤ τ) :
    ∃ (m n : ℤ) (r t : ℝ), w = w₀ x s c + r + m*π ∧ z = z₀ y s c + t + n*π ∧
    (S*r)^2 + (S*τ*t)^2 ≤ 1 := by
  obtain ⟨m,n,r,t,hw,hz,_,h₁,_,h₂⟩ := h
  obtain ⟨hr,_⟩ := h₂ hy
  refine ⟨m,n,r,t,hw,hz,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hr h₁
  have hr' : |S*r| ≤ 2/5 := by
    rw [abs_mul,abs_of_pos hS]
    linarith only [hr]
  have ht' : |S*τ*t| ≤ 2/5 := by
    rw [abs_mul,abs_mul,abs_of_pos hS,abs_of_pos hτ]
    linarith only [h₁]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs] at h₃ h₄
  linarith only [h₃,h₄]

/-- The dyadic shells telescope to one at the selected lift. -/
theorem Match.plateau {N : ℕ} (h : Match τ x y s c w z (1/(200000*S))) (hS : 0 < S)
    (hτ : 0 < τ) (hy : y ≤ τ) (hH : S = H/2^N) :
    ∃ (m n : ℤ) (r t : ℝ), w = w₀ x s c + r + m*π ∧ z = z₀ y s c + t + n*π ∧
      (∑ j ∈ Finset.range (N+1),
        SmoothPartition.psi j (H*r/2^j) (H*τ*t/2^j)) = 1 := by
  obtain ⟨m,n,r,t,hw,hz,he⟩ := h.critical hS hτ hy
  refine ⟨m,n,r,t,hw,hz,?_⟩
  rw [SmoothPartition.psi_sum,show H*r/2^N = S*r by rw [hH]; ring,
    show H*τ*t/2^N = S*τ*t by rw [hH]; ring]
  exact SmoothPartition.disk_one he

private theorem lengths (h : Regular τ x y s c) :
    RootSelect.len c (x*s) ≤ 1 ∧ RootSelect.len (x*c) s ≤ 1 := by
  have hx : x^2 ≤ 1 := by linarith only [h.rates.xx]
  constructor <;> apply le_of_sq_le_sq _ zero_le_one <;>
    rw [RootSelect.len_sq,mul_pow] <;>
    linarith only [h.circle,mul_le_of_le_one_left (sq_nonneg s) hx,
      mul_le_of_le_one_left (sq_nonneg c) hx]

/-- A disjointness bound in the original w frequency. -/
theorem separation (h : Regular τ x y s c) (w : ℝ) :
    19/1600 * τ ≤ |sin (w-w₀ x s c)| + |sin (w-π/2-z₀ x s c)| := by
  obtain ⟨hL,hN⟩ := lengths h
  have hsc : 0 < |s*c| := abs_pos.mpr (mul_pos h.sp h.cp).ne'
  obtain ⟨hl,hn⟩ := RootSelect.len_pos hsc x
  have hsep := RootSelect.branch_sep (cos_sq_add_sin_sq w) h.x0 h.x1 c s
  have h₁ : |sin w*c-cos w*(x*s)| * RootSelect.len (x*c) s ≤ |sin (w-w₀ x s c)| := by
    rw [RootSelect.sin_dist w h.Lpos h.trig.1 h.trig.2.1,RootSelect.dist]
    exact (mul_le_of_le_one_right (abs_nonneg _) hN).trans
      (le_div_self (abs_nonneg _) hl hL)
  have h₂ : |sin w*(x*c)-cos w*s| * RootSelect.len c (x*s) ≤
      |sin (w-π/2-z₀ x s c)| := by
    rw [RootSelect.sin_dist (w-π/2) h.swap.Bpos h.swap.trig.2.2.1 h.swap.trig.2.2.2,
      RootSelect.dist,cos_sub_pi_div_two,sin_sub_pi_div_two,
      show -cos w*s-sin w* -(x*c) = sin w*(x*c)-cos w*s by ring,
      show RootSelect.len s (-(x*c)) = RootSelect.len (x*c) s by
        unfold RootSelect.len; rw [neg_sq,add_comm]]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL).trans
      (le_div_self (abs_nonneg _) hn hN)
  linarith only [hsep,h₁,h₂,h.sc,le_abs_self (s*c)]

/-- An admissible transverse test is one on a matched lift, and
its support fits inside a uniform angular tube. -/
structure Test (τ x y s c S : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  one : ∀ w z, Match τ x y s c w z (1/(200000*S)) →
    ∃ (m n : ℤ) (r t : ℝ), w = w₀ x s c + r + m*π ∧ z = z₀ y s c + t + n*π ∧ F r t = 1
  supp : ∀ r t, F r t ≠ 0 → |r| ≤ τ/200 ∧ |t| ≤ τ/200

def shells (τ H : ℝ) (N : ℕ) (r t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), SmoothPartition.psi j (H*r/2^j) (H*τ*t/2^j)

theorem criticalTest {N : ℕ} (h : Arc τ x y s c) (hS : 0 < S)
    (hs : Scale τ S) (hH : S = H/2^N) :
    Test τ x y s c S (shells τ H N) := by
  refine ⟨fun _ _ hm => hm.plateau hS h.t0 h.short hH,?_⟩
  intro r t hn
  have hlt : (S*r)^2+(S*τ*t)^2 < 4 := by
    by_contra! hge
    apply hn
    rw [shells,SmoothPartition.psi_sum,show H*r/2^N = S*r by rw [hH]; ring,
      show H*τ*t/2^N = S*τ*t by rw [hH]; ring]
    exact SmoothPartition.disk_zero hge
  have hr : |S*r| ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hlt,sq_nonneg (S*τ*t)]
  have ht : |S*τ*t| ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hlt,sq_nonneg (S*r)]
  have hτ := h.t0
  rw [abs_mul,abs_of_pos hS] at hr
  rw [abs_mul,abs_of_pos (mul_pos hS hτ)] at ht
  unfold Scale at hs
  constructor <;> apply le_of_mul_le_mul_left _ (mul_pos hS hτ)
  · linarith only [hs,hr,mul_le_mul_of_nonneg_left h.t1 (mul_nonneg hS.le (abs_nonneg r))]
  · linarith only [hs,ht]

/-- Applies also to the shifted bumps of §3, by enlarging A. -/
theorem linearTest {A : ℝ} (h : Regular τ x y s c) (hS : 0 < S)
    (hs : 576000*A ≤ S*τ^2) (F : ℂ → ℝ) (h₁ : ∀ u, ‖u‖ ≤ 1 → F u = 1)
    (h₂ : ∀ u, F u ≠ 0 → ‖u‖ ≤ A) :
    Test τ x y s c S (fun r t => F ((S:ℂ)*(J 1 x y s c).act r t)) := by
  constructor
  · rintro w z ⟨m,n,r,t,hw,hz,_,_,h₃,_⟩
    refine ⟨m,n,r,t,hw,hz,h₁ _ ?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h₃
    linarith only [h₃]
  · intro r t hn
    have hb := h₂ _ hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS] at hb
    have hmax := mul_le_mul_of_nonneg_left (h.inverse r t) hS.le
    have ht := h.t0
    rw [← max_le_iff]
    apply le_of_mul_le_mul_left _ (mul_pos hS ht)
    linarith only [hmax,hb,hs]

/-- Five representatives suffice on [-π,π]², including after the
quarter turns of the second chart. -/
def shifts := Finset.Icc (-2:ℤ) 2

def patch (x y s c w z : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ m ∈ shifts, ∑ n ∈ shifts,
    F (w-w₀ x s c-m*π) (z-z₀ y s c-n*π)

private theorem liftMem {a d r : ℝ} {m : ℤ} (ha : |a| ≤ 2*π)
    (hd : |d| ≤ π/2) (hr : |r| ≤ 1/200) (he : a = d+r+m*π) : m ∈ shifts := by
  have hm : |(m:ℝ)| * π < 3*π := by
    rw [show |(m:ℝ)| * π = |(m:ℝ)*π| by rw [abs_mul,abs_of_pos pi_pos],
      show (m:ℝ)*π = a-(d+r) by linarith only [he]]
    linarith only [abs_sub a (d+r),abs_add_le d r,ha,hd,hr,pi_gt_three,le_abs_self π]
  have h₀ : |m| < (3:ℤ) := by
    exact_mod_cast (lt_of_mul_lt_mul_right hm pi_pos.le)
  rw [shifts,Finset.mem_Icc]
  rw [abs_lt] at h₀
  omega

private theorem liftUnique {a : ℝ} {m n : ℤ}
    (hm : |a-m*π| ≤ 1/200) (hn : |a-n*π| ≤ 1/200) : m = n := by
  by_contra he
  have hh : (1:ℝ) ≤ |((m-n:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
  have hk := mul_le_mul_of_nonneg_right hh pi_pos.le
  rw [one_mul,← abs_of_pos pi_pos] at hk
  rw [← abs_mul,abs_of_pos pi_pos,Int.cast_sub,
    show ((m:ℝ)-n)*π = (a-n*π)-(a-m*π) by ring] at hk
  linarith only [hk,hm,hn,pi_gt_three,abs_sub (a-n*π) (a-m*π)]

private theorem atanBound (a : ℝ) : |arctan a| ≤ π/2 :=
  abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩

variable {F G : ℝ → ℝ → ℝ}

theorem Test.patch_one (hf : Test τ x y s c S F) (hτ : τ ≤ 1)
    (hw : |w| ≤ 2*π) (hz : |z| ≤ 2*π) (h : Match τ x y s c w z (1/(200000*S))) :
    patch x y s c w z F = 1 := by
  obtain ⟨m,n,r,t,hw',hz',he⟩ := hf.one _ _ h
  obtain ⟨hr,ht⟩ := hf.supp _ _ (by rw [he]; norm_num : F r t ≠ 0)
  have hb : τ/200 ≤ 1/200 := by linarith only [hτ]
  have hm := liftMem hw (atanBound _) (hr.trans hb) hw'
  have hn := liftMem hz (show |z₀ y s c| ≤ π/2 by rw [z₀,abs_neg]; exact atanBound _)
    (ht.trans hb) hz'
  have h₁ : w-w₀ x s c-m*π = r := by linarith only [hw']
  have h₂ : z-z₀ y s c-n*π = t := by linarith only [hz']
  rw [patch,Finset.sum_eq_single_of_mem m hm]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · rw [h₁,h₂,he]
    · intro j _ hj
      by_contra hne
      exact hj (liftUnique ((hf.supp _ _ hne).2.trans hb) (by rw [h₂]; exact ht.trans hb))
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_contra hne
    exact hi (liftUnique ((hf.supp _ _ hne).1.trans hb) (by rw [h₁]; exact hr.trans hb))

theorem Test.near (hf : Test τ x y s c S F) (hp : patch x y s c w z F ≠ 0) :
    |sin (w-w₀ x s c)| ≤ τ/200 ∧ |sin (z-z₀ y s c)| ≤ τ/200 := by
  obtain ⟨m,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨n,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hr,ht⟩ := hf.supp _ _ hn
  have hs (x : ℝ) (i : ℤ) : |sin x| ≤ |x-i*π| := by
    have he : |sin (x-i*π)| = |sin x| := by
      have hu := sin_add_int_mul_pi (x-i*π) i
      rw [sub_add_cancel] at hu
      conv => rhs; rw [hu,abs_mul,abs_neg_one_zpow,one_mul]
    rw [← he]
    exact abs_sin_le_abs
  exact ⟨(hs _ m).trans hr,(hs _ n).trans ht⟩

theorem disjoint (h : Regular τ x y s c) (hf : Test τ x y s c S F)
    (hg : Test τ y x s c S G) (w z : ℝ) :
    patch x y s c w z F = 0 ∨ patch y x s c (z-π/2) (w-π/2) G = 0 := by
  by_contra! hp
  linarith only [separation h w,(hf.near hp.1).1,(hg.near hp.2).2,h.t0]

/-- Pointwise two-branch partition on the entire low-symbol set of a
regular angular window. Either branch can independently use criticalTest
or linearTest as appropriate. -/
theorem plateau (h : Regular τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y) (hS : 0 < S) (hs : Scale τ S)
    (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S)) (hw : |w| ≤ π) (hz : |z| ≤ π)
    (hf : Test τ x y (sin T) (cos T) S F) (hg : Test τ y x (sin T) (cos T) S G) :
    patch x y (sin T) (cos T) w z F +
    patch y x (sin T) (cos T) (z-π/2) (w-π/2) G = 1 := by
  have hsep := disjoint h hf hg w z
  rcases selectPulled h hd he hS hs hp with ht|ht
  · have hv := hf.patch_one h.t1 (by linarith only [hw,pi_pos])
      (by linarith only [hz,pi_pos]) ht
    rw [hv] at hsep ⊢
    rw [hsep.resolve_left one_ne_zero,add_zero]
  · have half (t : ℝ) (h : |t| ≤ π) : |t-π/2| ≤ 2*π := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h,pi_pos]
    have hv := hg.patch_one h.t1 (half _ hz) (half _ hw) ht
    rw [hv] at hsep ⊢
    rw [hsep.resolve_right one_ne_zero,zero_add]

/-- Disk with the pair of optional shifted bumps in §3. A displacement
of length three suffices, because disk vanishes at radius two. -/
def radial (u : ℂ) : ℝ := SmoothPartition.disk u.re u.im

def shifted (d u : ℂ) : ℝ :=
  if d = 0 then radial u else radial u - (radial (u+d)+radial (u-d))/2

theorem radialOne {u : ℂ} (h : ‖u‖ ≤ 1) : radial u = 1 := by
  apply SmoothPartition.disk_one
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm,Complex.normSq_apply] at he
  linarith only [he]

theorem radialZero {u : ℂ} (h : 2 ≤ ‖u‖) : radial u = 0 := by
  apply SmoothPartition.disk_zero
  have he := pow_le_pow_left₀ (by norm_num) h 2
  rw [Complex.sq_norm,Complex.normSq_apply] at he
  linarith only [he]

theorem shiftedOne {d : ℂ} (hd : d = 0 ∨ ‖d‖ = 3) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    shifted d u = 1 := by
  unfold shifted
  rw [radialOne hu]
  split
  · rfl
  next hn =>
    have h := hd.resolve_left hn
    have h₁ : 2 ≤ ‖u+d‖ := by linarith only [h,hu,norm_sub_norm_le d (-u),
      show ‖d - -u‖ = ‖u+d‖ by rw [sub_neg_eq_add,add_comm],norm_neg u]
    have h₂ : 2 ≤ ‖u-d‖ := by linarith only [h,hu,norm_sub_norm_le d u,norm_sub_rev d u]
    rw [radialZero h₁,radialZero h₂]
    norm_num

theorem shiftedSupp {d : ℂ} (hd : d = 0 ∨ ‖d‖ = 3) (u : ℂ)
    (hu : shifted d u ≠ 0) : ‖u‖ ≤ 5 := by
  by_contra! h
  apply hu
  rw [shifted,radialZero (show 2 ≤ ‖u‖ by linarith)]
  split
  · rfl
  next hn =>
    have h₀ := hd.resolve_left hn
    have h₁ : 2 ≤ ‖u+d‖ := by linarith only [h,h₀,norm_sub_norm_le u (-d),
      show ‖u - -d‖ = ‖u+d‖ by rw [sub_neg_eq_add],norm_neg d]
    have h₂ : 2 ≤ ‖u-d‖ := by linarith only [h,h₀,norm_sub_norm_le u d]
    rw [radialZero h₁,radialZero h₂]
    norm_num

def profile (τ x y s c S H : ℝ) (N : ℕ) (d : ℂ) : ℝ → ℝ → ℝ :=
  if y ≤ τ then shells τ H N else fun r t => shifted d ((S:ℂ)*(J 1 x y s c).act r t)

theorem profileTest {N : ℕ} {d : ℂ} (h : Regular τ x y s c) (hS : 0 < S)
    (hs : 2880000 ≤ S*τ^2) (hH : S = H/2^N) (hd : d = 0 ∨ ‖d‖ = 3) :
    Test τ x y s c S (profile τ x y s c S H N d) := by
  unfold profile
  split
  next hy =>
    exact criticalTest (h.arc hy) hS (by unfold Scale; linarith only [hs]) hH
  next =>
    exact linearTest (A:=5) h hS (by linarith only [hs]) _ (shiftedOne hd) (shiftedSupp hd)

theorem mixedPlateau {N : ℕ} {u v : ℂ} (h : Regular τ x y (sin T) (cos T))
    (hd : 1-a-b = D x y) (he : b-a = E x y) (hS : 0 < S) (hs : 2880000 ≤ S*τ^2)
    (hH : S = H/2^N) (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S)) (hw : |w| ≤ π) (hz : |z| ≤ π)
    (hu : u = 0 ∨ ‖u‖ = 3) (hv : v = 0 ∨ ‖v‖ = 3) :
    patch x y (sin T) (cos T) w z (profile τ x y (sin T) (cos T) S H N u) +
    patch y x (sin T) (cos T) (z-π/2) (w-π/2) (profile τ y x (sin T) (cos T) S H N v) = 1 :=
  plateau h hd he hS (by unfold Scale; linarith only [hs]) hp hw hz
    (profileTest h hS hs hH hu) (profileTest h.swap hS hs hH hv)

theorem Scale.dyadic {j N : ℕ} (h : Scale τ S) (hS : 0 < S) (hτ : 0 < τ)
    (hH : S = H/2^N) (hj : j ≤ N) :
    48*(2^j/H)*2/τ^2 ≤ 1/23040 := by
  apply h.small hS hτ
  have hv : 0 < H := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^N)).mp
    (hH ▸ hS)
  rw [hH,one_div,inv_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hv.le

theorem profileBound {d : ℂ} (τ x y s c S H : ℝ) (N : ℕ) (r t : ℝ) :
    |profile τ x y s c S H N d r t| ≤ 1 := by
  have hr (u : ℂ) : 0 ≤ radial u ∧ radial u ≤ 1 := SmoothPartition.disk_bounds _ _
  unfold profile
  split
  · rw [shells,SmoothPartition.psi_sum,abs_of_nonneg (SmoothPartition.disk_bounds _ _).1]
    exact (SmoothPartition.disk_bounds _ _).2
  · let u := (S:ℂ)*(J 1 x y s c).act r t
    change |shifted d u| ≤ 1
    rw [shifted,abs_le]
    split
    · constructor <;> linarith only [hr u]
    · constructor <;> linarith only [hr u,hr (u+d),hr (u-d)]

theorem Test.patchBound (hf : Test τ x y s c S F) (hτ : τ ≤ 1)
    (hb : ∀ r t, |F r t| ≤ 1) (w z : ℝ) : |patch x y s c w z F| ≤ 1 := by
  by_cases hp : patch x y s c w z F = 0
  · rw [hp,abs_zero]; exact zero_le_one
  obtain ⟨m,hm,hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨n,hn,hn'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  obtain ⟨hr,ht⟩ := hf.supp _ _ hn'
  have hu : τ/200 ≤ 1/200 := by linarith only [hτ]
  rw [patch,Finset.sum_eq_single_of_mem m hm]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · exact hb _ _
    · intro j _ hj
      by_contra hne
      exact hj (liftUnique ((hf.supp _ _ hne).2.trans hu) (ht.trans hu))
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_contra hne
    exact hi (liftUnique ((hf.supp _ _ hne).1.trans hu) (hr.trans hu))

open AngularCount (tau)
open SmoothPartition (angular edge)

def twoBranches (τ x y T w z S H : ℝ) (N : ℕ) (u v : ℂ) : ℝ :=
  patch x y (sin T) (cos T) w z (profile τ x y (sin T) (cos T) S H N u) +
  patch y x (sin T) (cos T) (z-π/2) (w-π/2) (profile τ y x (sin T) (cos T) S H N v)

theorem twoBound {N : ℕ} {u v : ℂ} (h : Regular τ x y (sin T) (cos T))
    (hS : 0 < S) (hs : 2880000 ≤ S*τ^2) (hH : S = H/2^N)
    (hu : u = 0 ∨ ‖u‖ = 3) (hv : v = 0 ∨ ‖v‖ = 3) (w z : ℝ) :
    |twoBranches τ x y T w z S H N u v| ≤ 1 := by
  have hf := profileTest h hS hs hH hu
  have hg := profileTest h.swap hS hs hH hv
  unfold twoBranches
  rcases disjoint h hf hg w z with h₁|h₂
  · rw [h₁,zero_add]
    exact hg.patchBound h.t1 (profileBound _ _ _ _ _ _ _ _) _ _
  · rw [h₂,add_zero]
    exact hf.patchBound h.t1 (profileBound _ _ _ _ _ _ _ _) _ _

theorem angularRegular {j : ℕ} (hx : x ∈ Set.Icc (0 : ℝ) (9/10))
    (hy : y ∈ Set.Icc (0 : ℝ) (9/10)) (h : angular j T ≠ 0) :
    Regular (tau j) x y (sin T) (cos T) := by
  have h₀ := SmoothPartition.tau_pos j
  have h₁ := SmoothPartition.tau_le_one j
  have hu := SmoothPartition.α_range (x:=T/tau j) h
  have hb := SmoothPartition.chart_bounds h₀ h₁
    (show T/tau j ∈ Set.Icc (1/2:ℝ) (6/5) from
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)
  rw [mul_div_cancel₀ _ h₀.ne'] at hb
  exact ⟨h₀,h₁,hb.1,hb.2.1,hb.2.2,cos_sq_add_sin_sq T,hx.1,hx.2,hy.1,hy.2⟩

theorem scaleAt {j n : ℕ} (hS : 0 < S) (hs : 1700/√S ≤ tau n) (hj : j ≤ n) :
    2880000 ≤ S*(tau j)^2 := by
  have ht : tau n ≤ tau j := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^j)
    (pow_le_pow_right₀ (by norm_num) hj)
  have hl := hs.trans ht
  rw [div_le_iff₀ (by positivity)] at hl
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1700) hl 2
  rw [mul_pow,Real.sq_sqrt hS.le] at he
  linarith only [he]

/-- Complete regular part on one positive angular sector. -/
def windows (x y T w z S H : ℝ) (N n : ℕ) (u v : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range n, angular j T * twoBranches (tau j) x y T w z S H N (u j) (v j)

variable {N n : ℕ} {u v : ℕ → ℂ}

/-- Uniform bound independent of both truncation indices, also off the
small-symbol region. The remaining end weight is edge n T. -/
theorem windowsBound (hx : x ∈ Set.Icc (0 : ℝ) (9/10)) (hy : y ∈ Set.Icc (0 : ℝ) (9/10))
    (hS : 0 < S) (hs : 1700/√S ≤ tau n) (hH : S = H/2^N)
    (hT : 0 ≤ T) (ht : T ≤ 21/20)
    (hu : ∀ j < n, u j = 0 ∨ ‖u j‖ = 3) (hv : ∀ j < n, v j = 0 ∨ ‖v j‖ = 3) (w z : ℝ) :
    |windows x y T w z S H N n u v| + edge n T ≤ 1 := by
  rw [← SmoothPartition.angular_cover n hT ht]
  apply add_le_add_left
  unfold windows
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases he : angular j T = 0
  · rw [he,zero_mul,abs_zero]
  have ha : 0 ≤ angular j T := (SmoothPartition.α_bounds _).1
  rw [abs_mul,abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (twoBound (angularRegular hx hy he) hS
    (scaleAt hS hs hj'.le) hH (hu _ hj') (hv _ hj') _ _)

/-- For the low-symbol set the scalar end weight plus the regular
multipliers is exactly one. Whenever edge n T vanishes the regular part
alone is a reconstruction plateau. -/
theorem windowsPlateau (hx : x ∈ Set.Icc (0 : ℝ) (9/10)) (hy : y ∈ Set.Icc (0 : ℝ) (9/10))
    (hd : 1-a-b = D x y) (he : b-a = E x y)
    (hS : 0 < S) (hs : 1700/√S ≤ tau n) (hH : S = H/2^N)
    (hT : 0 ≤ T) (ht : T ≤ 21/20) (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S))
    (hw : |w| ≤ π) (hz : |z| ≤ π)
    (hu : ∀ j < n, u j = 0 ∨ ‖u j‖ = 3) (hv : ∀ j < n, v j = 0 ∨ ‖v j‖ = 3) :
    windows x y T w z S H N n u v + edge n T = 1 := by
  apply Eq.trans _ (SmoothPartition.angular_cover n hT ht)
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases h : angular j T = 0
  · rw [h,zero_mul]
  have heq := mixedPlateau (angularRegular hx hy h) hd he hS
    (scaleAt hS hs hj'.le) hH hp hw hz (hu _ hj') (hv _ hj')
  rw [twoBranches,heq,mul_one]

end MatchedRoot
