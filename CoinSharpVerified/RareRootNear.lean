import RareRootJac

/-! Selection in w. At a small value of the symbol, rotation of the
z coordinate costs only O(b) instead of an absolute constant. -/
noncomputable section
namespace RareRoot
open Real CriticalGeometry

variable {a b x y τ s c w z ε S : ℝ}

theorem Rates.dBound (h : Rates a b x y) : |D x y| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [h.Dlo],h.Dhi⟩

theorem Rates.eBound (h : Rates a b x y) : |E x y| ≤ b := by
  rw [abs_of_nonneg h.Elo]
  exact h.Ehi

theorem Rates.eOne (h : Rates a b x y) : |E x y| ≤ 1 :=
  h.eBound.trans (by linarith only [h.b1])

private theorem triple {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |u*v*w| ≤ 1 := by
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hw).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hu)

theorem variation (h : Rates a b x y) (g : Arc τ s c) (w z : ℝ) :
    |Chart.R (D x y) (E x y) c s (cos w) (sin w) (cos z) (sin z) -
      cos z*(c*sin w-s*cos w)| ≤ 3*b ∧
    |Chart.I (D x y) (E x y) c s (cos w) (sin w) (cos z) (sin z) +
      sin z*(c*sin w-s*cos w)| ≤ 3*b := by
  have hd : |1-D x y| ≤ 2*b := abs_le.mpr (by constructor <;> linarith only [h.hd,h.a0,h.ab])
  have hs := (RootSelect.unit_bounds g.circle).2
  have hc := (RootSelect.unit_bounds g.circle).1
  have aux {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      |(1-D x y)*u + E x y*v| ≤ 3*b := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [(mul_le_of_le_one_right (abs_nonneg _) hu).trans hd,
      (mul_le_of_le_one_right (abs_nonneg _) hv).trans h.eBound]
  constructor
  · refine le_trans (le_of_eq ?_) (aux (triple hs (abs_cos_le_one z) (abs_cos_le_one w))
      (triple hs (abs_sin_le_one z) (abs_sin_le_one w)))
    unfold Chart.R
    congr 1
    ring
  · refine le_trans (le_of_eq ?_) (aux (triple hc (abs_sin_le_one z) (abs_sin_le_one w))
      (triple hc (abs_cos_le_one z) (abs_cos_le_one w)))
    unfold Chart.I
    congr 1
    ring

theorem rotated (h : Rates a b x y) (g : Arc τ s c) (he : ε ≤ b)
    (hs : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    |Chart.R (D x y) (E x y) c s (cos w) (sin w) (-sin z) (cos z)| ≤ 7*b ∧
    |Chart.I (D x y) (E x y) c s (cos w) (sin w) (-sin z) (cos z)| ≤ 7*b := by
  have h₁ := (Complex.abs_re_le_norm _).trans (hs.trans he)
  have h₂ := (Complex.abs_im_le_norm _).trans (hs.trans he)
  simp [reduced] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := variation h g w z
  obtain ⟨h₅,h₆⟩ := variation h g w (z+π/2)
  rw [cos_add_pi_div_two,sin_add_pi_div_two] at h₅ h₆
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ h₆
  constructor
  · rw [abs_le]; constructor <;> linarith only [h₂,h₄,h₅]
  · rw [abs_le]; constructor <;> linarith only [h₁,h₃,h₆]

theorem product (h : Rates a b x y) (g : Arc τ s c) (he : ε ≤ b)
    (hs : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    |sin w*c-cos w*(x*s)| * |sin w*(x*c)-cos w*s| ≤ 28*b*ε := by
  have hp := (norm_nonneg _).trans hs
  have h₁ := (Complex.abs_re_le_norm _).trans hs
  have h₂ := (Complex.abs_im_le_norm _).trans hs
  simp [reduced] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := rotated h g he hs
  have h₅ := abs_sub
    (Chart.R (D x y) (E x y) c s (cos w) (sin w) (cos z) (sin z) *
      Chart.I (D x y) (E x y) c s (cos w) (sin w) (-sin z) (cos z))
    (Chart.R (D x y) (E x y) c s (cos w) (sin w) (-sin z) (cos z) *
      Chart.I (D x y) (E x y) c s (cos w) (sin w) (cos z) (sin z))
  have hg : 1/2 ≤ 1-E x y*y := by
    linarith only [mul_le_of_le_one_right h.Elo h.y1.le,h.Ehi,h.b1]
  rw [RootSelect.rotated_det _ _ _ _ _ _ (cos_sq_add_sin_sq z),
    Chart.determinant _ _ _ _ _ _ _ _ (Drel h.den) (Erel h.den),
    abs_mul,abs_mul,abs_neg,abs_of_pos (by linarith only [hg] : 0 < 1-E x y*y),
    show c*sin w-x*s*cos w = sin w*c-cos w*(x*s) by ring,
    show x*c*sin w-s*cos w = sin w*(x*c)-cos w*s by ring,
    mul_assoc,abs_mul,abs_mul] at h₅
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 1/2)
  apply (mul_le_mul_of_nonneg_right hg (by positivity)).trans
  linarith only [h₅,mul_le_mul h₁ h₄ (abs_nonneg _) hp,
    mul_le_mul h₃ h₂ (abs_nonneg _) (by linarith only [h.b0] : 0 ≤ 7*b)]

private theorem closer {A B L N t : ℝ} (ha : 0 ≤ A) (hl : 0 < L) (_ht : 0 < t)
    (hprod : A*B ≤ 28*b*ε) (hsep : t/16 ≤ A*N + B*L)
    (hnear : A*N ≤ B*L) : t*(A/L) ≤ 896*b*ε := by
  rw [← mul_div_assoc, div_le_iff₀ hl]
  have hg : t/16 ≤ 2*(B*L) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hg ha,mul_le_mul_of_nonneg_right hprod hl.le]

theorem select (h : Rates a b x y) (g : Arc τ s c) (he : ε ≤ b)
    (hs : ‖reduced (D x y) (E x y) s c w z‖ ≤ ε) :
    r x y*τ * |sin (w-w₀ x s c)| ≤ 896*b*ε ∨
    r x y*τ * |sin (w-(z₀ x s c+π/2))| ≤ 896*b*ε := by
  have ht := mul_pos h.rpos g.t0
  have hp := product h g he hs
  have h₀ := RootSelect.separation (cos_sq_add_sin_sq w) c (x*s) (x*c) s
  rw [show c*s-x*s*(x*c)=(1-x^2)*(s*c) by ring,abs_of_pos
    (mul_pos h.dx (mul_pos g.sp g.cp))] at h₀
  have hsep := (show r x y*τ/16 ≤ (1-x^2)*(s*c) from
    le_trans (by right; ring) (mul_le_mul h.r_le g.sc (by linarith only [g.t0]) h.dx.le)).trans h₀
  obtain ⟨hl,hn⟩ := RootSelect.len_pos (abs_pos.mpr (mul_pos g.sp g.cp).ne') x
  rcases le_total (|sin w*c-cos w*(x*s)| * RootSelect.len (x*c) s)
      (|sin w*(x*c)-cos w*s| * RootSelect.len c (x*s)) with hu|hu
  · left
    rw [RootSelect.sin_dist w (g.Lpos x) (g.trig x y).1 (g.trig x y).2.1]
    exact closer (abs_nonneg _) hl ht hp hsep hu
  · right
    rw [mul_comm] at hp
    rw [add_comm] at hsep
    rw [show w-(z₀ x s c+π/2) = w-π/2-z₀ x s c by ring,
      RootSelect.sin_dist (w-π/2) (g.Bpos x) (g.trig y x).2.2.1 (g.trig y x).2.2.2,
      RootSelect.dist,cos_sub_pi_div_two,sin_sub_pi_div_two,RootSelect.len,
      show -cos w*s-sin w* -(x*c) = sin w*(x*c)-cos w*s by ring,neg_sq,
      add_comm (s^2)]
    exact closer (abs_nonneg _) hn ht hp hsep hu

theorem Rates.r_one (h : Rates a b x y) : r x y ≤ 1 :=
  h.r_le.trans (sub_le_self _ (sq_nonneg _))

theorem Scale.size (h : Scale a τ S) (ha : 0 < a) (ht : 0 < τ) (ht' : τ ≤ 1) :
    (10:ℝ)^40 ≤ a*S := by
  have hp := h.pos ha ht
  exact le_trans h (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ha.le (pow_le_one₀ ht.le ht')) hp.le)

theorem Scale.bound (k : Scale a τ S) (h : Rates a b x y) (g : Arc τ s c)
    (he : ε ≤ 1/S) : ε ≤ b ∧ (10:ℝ)^40*b*ε ≤ (r x y*τ)^2 := by
  have hp := k.pos h.a0 g.t0
  constructor
  · apply he.trans
    rw [div_le_iff₀ hp]
    exact le_trans (by linarith only [k.size h.a0 g.t0 g.t1] : 1 ≤ a*S)
      (mul_le_mul_of_nonneg_right h.ab hp.le)
  · apply (mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) h.b0.le)).trans
    rw [mul_one_div,div_le_iff₀ hp,mul_pow]
    unfold Scale at k
    linarith only [mul_le_mul_of_nonneg_right k h.b0.le,
      mul_le_mul_of_nonneg_right h.ab_le (show 0 ≤ τ^2*S by positivity)]

theorem Arc.t_le (g : Arc τ s c) (h : Rates a b x y) :
    r x y*τ ≤ 1 := (mul_le_of_le_one_right h.rpos.le g.t1).trans h.r_one

end RareRoot
