import Chart

/-!
Single-frequency localization for the regular graphs in §4.2 of SharpUpper.md.
The two linear factors are estimated by evaluating the symbol at z and its
orthogonal direction. Their product and the branch separation then control
the smaller projective distance, without any smallness condition on ε.
-/
noncomputable section
namespace RootSelect
open Chart

variable {D E c s u v a b x y ε : ℝ}

theorem unit_bounds (h : a^2 + b^2 = 1) : |a| ≤ 1 ∧ |b| ≤ 1 := by
  have h₁ : |a|^2 ≤ 1^2 := by rw [sq_abs]; linarith [sq_nonneg b]
  have h₂ : |b|^2 ≤ 1^2 := by rw [sq_abs]; linarith [sq_nonneg a]
  exact ⟨le_of_sq_le_sq h₁ zero_le_one,le_of_sq_le_sq h₂ zero_le_one⟩

private theorem prod_le_one {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |p*q| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hp hq (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem symbol_bounds (hT : c^2+s^2 = 1) (hw : u^2+v^2 = 1) (hz : a^2+b^2 = 1)
    (hD : |D| ≤ 1) (hE : |E| ≤ 1) :
    |R D E c s u v a b| ≤ 3 ∧ |I D E c s u v a b| ≤ 3 := by
  obtain ⟨hc,hs⟩ := unit_bounds hT
  obtain ⟨hu,hv⟩ := unit_bounds hw
  obtain ⟨ha,hb⟩ := unit_bounds hz
  have h3 (r t w : ℝ) (hr : |r| ≤ 1) (ht : |t| ≤ 1) (hw : |w| ≤ 1) :
      |r-t+w| ≤ 3 := by
    linarith only [abs_add_le (r-t) w, abs_sub r t, hr, ht, hw]
  refine ⟨h3 _ _ _ ?_ ?_ ?_,?_⟩
  · exact prod_le_one (prod_le_one hc ha) hv
  · exact prod_le_one (prod_le_one (prod_le_one hD hs) ha) hu
  · exact prod_le_one (prod_le_one (prod_le_one hE hs) hb) hv
  · unfold I
    rw [add_sub_right_comm]
    exact h3 _ _ _ (prod_le_one (prod_le_one hs hb) hu)
      (prod_le_one (prod_le_one (prod_le_one hD hc) hb) hv)
      (prod_le_one (prod_le_one (prod_le_one hE hc) ha) hu)

/-- Replacing the two standard columns by z and its quarter-turn
    preserves the oriented determinant. -/
theorem rotated_det (D E c s u v : ℝ) (hz : a^2+b^2 = 1) :
    R D E c s u v a b * I D E c s u v (-b) a -
      R D E c s u v (-b) a * I D E c s u v a b =
    R D E c s u v 1 0 * I D E c s u v 0 1 -
      R D E c s u v 0 1 * I D E c s u v 1 0 := by
  calc
    _ = (a^2+b^2) * (R D E c s u v 1 0 * I D E c s u v 0 1 -
        R D E c s u v 0 1 * I D E c s u v 1 0) := by unfold R I; ring
    _ = _ := by rw [hz, one_mul]

theorem det_bound (hT : c^2+s^2 = 1) (hw : u^2+v^2 = 1) (hz : a^2+b^2 = 1)
    (hD : |D| ≤ 1) (hE : |E| ≤ 1)
    (hR : |R D E c s u v a b| ≤ ε) (hI : |I D E c s u v a b| ≤ ε) :
    |R D E c s u v 1 0 * I D E c s u v 0 1 -
      R D E c s u v 0 1 * I D E c s u v 1 0| ≤ 6*ε := by
  have he := (abs_nonneg _).trans hR
  obtain ⟨hr,hi⟩ := symbol_bounds hT hw
    (show (-b)^2+a^2 = 1 by rw [neg_sq,add_comm,hz]) hD hE
  rw [← rotated_det D E c s u v hz]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hR hi (abs_nonneg _) he,
    mul_le_mul hr hI (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)]

theorem product (hT : c^2+s^2 = 1) (hw : u^2+v^2 = 1) (hz : a^2+b^2 = 1)
    (hx : D = x*(1-E*y)) (hy : E = y*(1-D*x))
    (hg : 1/10 ≤ 1-E*y) (hD : |D| ≤ 1) (hE : |E| ≤ 1)
    (hR : |R D E c s u v a b| ≤ ε) (hI : |I D E c s u v a b| ≤ ε) :
    |v*c-u*(x*s)| * |v*(x*c)-u*s| ≤ 60*ε := by
  have h := det_bound hT hw hz hD hE hR hI
  rw [determinant D E c s x y u v hx hy, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by linarith only [hg] : 0 < 1-E*y),
    show c*v-x*s*u = v*c-u*(x*s) by ring, show x*c*v-s*u = v*(x*c)-u*s by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_right hg
    (show 0 ≤ |v*c-u*(x*s)| * |v*(x*c)-u*s| by positivity)]

def len (r t : ℝ) : ℝ := Real.sqrt (r^2+t^2)
def dist (u v r t : ℝ) : ℝ := |v*r-u*t| / len r t

theorem len_sq (r t : ℝ) : (len r t)^2 = r^2+t^2 :=
  Real.sq_sqrt (by positivity)

theorem dot_bound (hw : u^2+v^2 = 1) (r t : ℝ) : |u*r+v*t| ≤ len r t := by
  apply le_of_sq_le_sq _ (show 0 ≤ len r t from Real.sqrt_nonneg _)
  rw [sq_abs,len_sq]
  calc
    _ ≤ (u*r+v*t)^2 + (v*r-u*t)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by linear_combination (r^2+t^2) * hw

/-- Separation of two lines is controlled by their distances to a common
    unit direction. The factors are kept unnormalized to avoid losses
    when one of the two branch vectors is short. -/
theorem separation (hw : u^2+v^2 = 1) (r t p q : ℝ) :
    |r*q-t*p| ≤ |v*r-u*t| * len p q + |v*p-u*q| * len r t := by
  rw [show r*q-t*p = (v*r-u*t)*(u*p+v*q) - (v*p-u*q)*(u*r+v*t) by
    linear_combination -(r*q-t*p) * hw]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (dot_bound hw p q) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (dot_bound hw r t) (abs_nonneg _))

theorem branch_sep (hw : u^2+v^2 = 1) (hx0 : 0 ≤ x) (hx9 : x ≤ 9/10) (c s : ℝ) :
    19/100 * |s*c| ≤ |v*c-u*(x*s)| * len (x*c) s + |v*(x*c)-u*s| * len c (x*s) := by
  have hgap : 19/100 ≤ 1-x^2 := by linarith [pow_le_pow_left₀ hx0 hx9 2]
  have h := separation hw c (x*s) (x*c) s
  rw [show c*s-x*s*(x*c) = (1-x^2)*(s*c) by ring, abs_mul,
    abs_of_pos (by linarith only [hgap] : 0 < 1-x^2)] at h
  exact (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)).trans h

theorem len_pos (hsc : 0 < |s*c|) (x : ℝ) :
    0 < len c (x*s) ∧ 0 < len (x*c) s := by
  have h := abs_pos.mp hsc
  have hc : c ≠ 0 := right_ne_zero_of_mul h
  have hs : s ≠ 0 := left_ne_zero_of_mul h
  unfold len
  constructor <;> positivity

/-- Algebraic form of the estimate for whichever projective distance is smaller. -/
theorem closer {A B L N g : ℝ} (ha : 0 ≤ A) (hl : 0 < L) (hg : 0 < g)
    (hprod : A * B ≤ 60*ε) (hsep : 19/100 * g ≤ A*N + B*L)
    (hnear : A*N ≤ B*L) :
    A/L ≤ 640*ε/g := by
  have hgap : 19/100*g ≤ 2*(B*L) := by linarith
  rw [div_le_div_iff₀ hl hg]
  linarith only [mul_le_mul_of_nonneg_left hgap ha,
    mul_le_mul_of_nonneg_right hprod hl.le,mul_nonneg ha hg.le]

/-- The smaller projective distance to the two graphs is uniformly controlled. -/
theorem nearest (hw : u^2+v^2 = 1) (hx0 : 0 ≤ x) (hx9 : x ≤ 9/10)
    (hsc : 0 < |s*c|) (hprod : |v*c-u*(x*s)| * |v*(x*c)-u*s| ≤ 60*ε) :
    min (dist u v c (x*s)) (dist u v (x*c) s) ≤ 640*ε/|s*c| := by
  obtain ⟨hl,hn⟩ := len_pos hsc x
  have hsep := branch_sep hw hx0 hx9 c s
  rcases le_total (|v*c-u*(x*s)| * len (x*c) s) (|v*(x*c)-u*s| * len c (x*s)) with h|h
  · exact (min_le_left _ _).trans (closer (abs_nonneg _) hl hsc hprod hsep h)
  · rw [mul_comm] at hprod
    rw [add_comm] at hsep
    exact (min_le_right _ _).trans (closer (abs_nonneg _) hn hsc hprod hsep h)

/-- Direct branch selection with an explicit absolute constant. -/
theorem select (hT : c^2+s^2 = 1) (hw : u^2+v^2 = 1) (hz : a^2+b^2 = 1)
    (hx0 : 0 ≤ x) (hx9 : x ≤ 9/10)
    (hx : D = x*(1-E*y)) (hy : E = y*(1-D*x))
    (hg : 1/10 ≤ 1-E*y) (hD : |D| ≤ 1) (hE : |E| ≤ 1)
    (hR : |R D E c s u v a b| ≤ ε) (hI : |I D E c s u v a b| ≤ ε)
    (hsc : 0 < |s*c|) :
    |v*c-u*(x*s)| / Real.sqrt (c^2+(x*s)^2) ≤ 640*ε/|s*c| ∨
      |v*(x*c)-u*s| / Real.sqrt ((x*c)^2+s^2) ≤ 640*ε/|s*c| :=
  min_le_iff.mp (nearest hw hx0 hx9 hsc (product hT hw hz hx hy hg hD hE hR hI))

/-- Choose a sign so that the Euclidean distance to the normalized
    vector is at most twice the projective distance. -/
theorem signed (hw : u^2+v^2 = 1) {r t : ℝ} (hl : 0 < len r t) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Real.sqrt ((u-σ*r/len r t)^2+(v-σ*t/len r t)^2) ≤ 2*dist u v r t := by
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ*(u*r+v*t) = |u*r+v*t| := by
    rcases le_total 0 (u*r+v*t) with h|h
    · exact ⟨1, Or.inl rfl, by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul,abs_of_nonpos h]⟩
  have hs2 : σ^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hp : |u*r+v*t|^2 ≤ len r t * (σ*(u*r+v*t)) := by
    rw [he, pow_two]
    exact mul_le_mul_of_nonneg_right (dot_bound hw r t) (abs_nonneg _)
  rw [sq_abs] at hp
  have hdot : (u*r+v*t)^2 + (v*r-u*t)^2 = (len r t)^2 := by
    rw [len_sq]
    linear_combination (r^2+t^2)*hw
  have hd : (u*len r t-σ*r)^2 + (v*len r t-σ*t)^2 =
      2*(len r t)^2 - 2*len r t*(σ*(u*r+v*t)) := by
    linear_combination (len r t)^2*hw + (r^2+t^2)*hs2 - len_sq r t
  refine ⟨σ,hs,?_⟩
  unfold dist
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [show u-σ*r/len r t = (u*len r t-σ*r)/len r t by field_simp,
      show v-σ*t/len r t = (v*len r t-σ*t)/len r t by field_simp, div_pow,
      div_pow, ← add_div, mul_pow, div_pow, sq_abs, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hp, hdot, hd, sq_nonneg (v*r-u*t)]

/-- Select one of the original w-vectors, with both a projective
    certificate and a signed normalized Euclidean certificate. -/
theorem select_signed (hT : c^2+s^2 = 1) (hw : u^2+v^2 = 1) (hz : a^2+b^2 = 1)
    (hx0 : 0 ≤ x) (hx9 : x ≤ 9/10)
    (hx : D = x*(1-E*y)) (hy : E = y*(1-D*x))
    (hg : 1/10 ≤ 1-E*y) (hD : |D| ≤ 1) (hE : |E| ≤ 1)
    (hR : |R D E c s u v a b| ≤ ε) (hI : |I D E c s u v a b| ≤ ε)
    (hsc : 0 < |s*c|) :
    ∃ r t σ : ℝ, ((r = c ∧ t = x*s) ∨ (r = x*c ∧ t = s)) ∧
      0 < len r t ∧ (σ = 1 ∨ σ = -1) ∧
      dist u v r t ≤ 640*ε/|s*c| ∧
      Real.sqrt ((u-σ*r/len r t)^2+(v-σ*t/len r t)^2) ≤ 1280*ε/|s*c| := by
  obtain ⟨hl,hn⟩ := len_pos hsc x
  obtain ⟨r,t,hr,ht,hd⟩ : ∃ r t : ℝ, ((r = c ∧ t = x*s) ∨ (r = x*c ∧ t = s)) ∧
      0 < len r t ∧ dist u v r t ≤ 640*ε/|s*c| := by
    rcases select hT hw hz hx0 hx9 hx hy hg hD hE hR hI hsc with h|h
    · exact ⟨c,x*s,Or.inl ⟨rfl,rfl⟩,hl,h⟩
    · exact ⟨x*c,s,Or.inr ⟨rfl,rfl⟩,hn,h⟩
  obtain ⟨σ,hs,hclose⟩ := signed hw ht
  refine ⟨r,t,σ,hr,ht,hs,hd,hclose.trans ?_⟩
  rw [show 1280*ε/|s*c| = 2*(640*ε/|s*c|) by ring]
  exact mul_le_mul_of_nonneg_left hd (by norm_num)

/-- Translate the projective certificate to the angular variable of the
    transverse estimate. The scale L may be presented in any equivalent form. -/
theorem sin_dist {r t L w₀ : ℝ} (w : ℝ) (hL : 0 < L)
    (hc : Real.cos w₀ = r/L) (hs : Real.sin w₀ = t/L) :
    |Real.sin (w-w₀)| = dist (Real.cos w) (Real.sin w) r t := by
  have h := Real.cos_sq_add_sin_sq w₀
  rw [hc,hs,div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul] at h
  have hl : len r t = L := by unfold len; rw [h,Real.sqrt_sq hL.le]
  rw [Real.sin_sub,hc,hs,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos hL,dist,hl]

/-- On a dyadic arc, this explicit cutoff puts the selected angular
    displacement within τ / 10⁶, the input radius for the joint estimate. -/
theorem threshold {τ : ℝ} (ht : 0 < τ) (hc : τ/16 ≤ |s*c|)
    (he : ε ≤ τ^2/10240000000) : 640*ε/|s*c| ≤ τ/1000000 := by
  have h : 0 < |s*c| := lt_of_lt_of_le (by positivity) hc
  rw [div_le_iff₀ h]
  linarith only [he, mul_le_mul_of_nonneg_left hc ht.le]

end RootSelect
