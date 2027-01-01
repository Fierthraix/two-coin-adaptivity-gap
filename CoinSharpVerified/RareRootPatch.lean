import RareRootMatch

/-! Real shifted profiles with disjoint projective supports.
The finite sums use the same lattice lifts as the regular-rate charts. -/
noncomputable section
namespace RareRoot
open Real CriticalGeometry
open MatchedRoot (shifts patch shifted shiftedOne shiftedSupp radial)

variable {a b x y τ s c w z S T u v : ℝ} {d e : ℂ}

theorem frame_support (h : Rates a b x y) (g : Arc τ s c) (k : Scale a τ S)
    (hf : ‖frame x y S τ u v‖ ≤ 5) :
    |u| ≤ r x y*τ/200 ∧ |v| ≤ 1/200 := by
  have hp := k.pos h.a0 g.t0
  have ht := mul_pos h.rpos g.t0
  have hτ := g.t0
  have hr₀ := h.rpos
  have hu : |S*(u+E x y/D x y*v)| ≤ 5 := by
    simpa [frame] using (Complex.abs_re_le_norm _).trans hf
  have hv : |S*r x y*τ*v| ≤ 5 := by
    simpa [frame] using (Complex.abs_im_le_norm _).trans hf
  rw [abs_mul,abs_of_pos hp] at hu
  rw [abs_mul,abs_of_pos (mul_pos (mul_pos hp h.rpos) g.t0)] at hv
  have he : |E x y/D x y| ≤ 3*b := by
    have hd : 0 < D x y := by linarith only [h.Dlo]
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [h.eBound,mul_le_mul_of_nonneg_right h.Dlo h.b0.le,h.b0]
  have hw : S*(r x y*τ) * |u| ≤ 35*b := by
    have hd := abs_sub (u+E x y/D x y*v) (E x y/D x y*v)
    rw [add_sub_cancel_right,abs_mul] at hd
    apply (mul_le_mul_of_nonneg_left hd (mul_pos hp ht).le).trans
    rw [mul_add]
    have hl := mul_le_mul_of_nonneg_left hu ht.le
    have hr := mul_le_mul he hv (by positivity) (by linarith only [h.b0] : 0 ≤ 3*b)
    linarith only [hl,hr,(mul_le_of_le_one_right h.rpos.le g.t1).trans h.r_b]
  have ha : 10^40*b ≤ S*(r x y*τ)^2 := by
    unfold Scale at k
    linarith only [mul_le_mul_of_nonneg_right k h.b0.le,
      mul_le_mul_of_nonneg_right h.ab_le (show 0 ≤ S*τ^2 by positivity)]
  have hb : 10^40 ≤ S*(r x y*τ) := by
    apply le_trans k
    have hh := mul_le_mul h.rlo (pow_le_of_le_one g.t0.le g.t1 (by decide : 2 ≠ 0))
      (sq_nonneg _) h.rpos.le
    linarith only [mul_le_mul_of_nonneg_right hh hp.le]
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hp ht)
    linarith only [hw,ha,h.b0]
  · apply le_of_mul_le_mul_left _ (mul_pos hp ht)
    linarith only [hb,hv]

def profile (x y S τ : ℝ) (d : ℂ) (u v : ℝ) := shifted d (frame x y S τ u v)

def both (x y S τ T w z : ℝ) (d e : ℂ) :=
  patch x y (sin T) (cos T) w z (profile x y S τ d) +
  patch y x (sin T) (cos T) (z-π/2) (w-π/2) (fun v u => profile x y S τ e u v)

theorem profileBound (x y S τ : ℝ) (d : ℂ) (u v : ℝ) :
    |profile x y S τ d u v| ≤ 1 := by
  have hr (z : ℂ) : 0 ≤ radial z ∧ radial z ≤ 1 := SmoothPartition.disk_bounds _ _
  let z := frame x y S τ u v
  change |shifted d z| ≤ 1
  rw [shifted,abs_le]
  split
  · constructor <;> linarith only [hr z]
  · constructor <;> linarith only [hr z,hr (z+d),hr (z-d)]

theorem profileSupp (h : Rates a b x y) (g : Arc τ s c) (k : Scale a τ S)
    (hd : d = 0 ∨ ‖d‖ = 3) (hu : profile x y S τ d u v ≠ 0) :
    |u| ≤ r x y*τ/200 ∧ |v| ≤ 1/200 := frame_support h g k (shiftedSupp hd _ hu)

theorem lengths (h : Rates a b x y) (g : Arc τ s c) :
    RootSelect.len c (x*s) ≤ 1 ∧ RootSelect.len (x*c) s ≤ 1 := by
  have hx : x^2 ≤ 1 := by linarith only [h.dx]
  constructor <;> apply le_of_sq_le_sq _ zero_le_one <;>
    rw [RootSelect.len_sq,mul_pow] <;>
    linarith only [g.circle,mul_le_of_le_one_left (sq_nonneg s) hx,
      mul_le_of_le_one_left (sq_nonneg c) hx]

/-- A disjointness bound in the original w frequency. -/
theorem separation (h : Rates a b x y) (g : Arc τ s c) (w : ℝ) :
    r x y*τ/16 ≤ |sin (w-w₀ x s c)| + |sin (w-π/2-z₀ x s c)| := by
  obtain ⟨hL,hN⟩ := lengths h g
  have hsc : 0 < |s*c| := abs_pos.mpr (mul_pos g.sp g.cp).ne'
  obtain ⟨hl,hn⟩ := RootSelect.len_pos hsc x
  have hsep := RootSelect.separation (cos_sq_add_sin_sq w) c (x*s) (x*c) s
  rw [show c*s-x*s*(x*c)=(1-x^2)*(s*c) by ring,
    abs_of_pos (mul_pos h.dx (mul_pos g.sp g.cp))] at hsep
  have h₁ : |sin w*c-cos w*(x*s)| * RootSelect.len (x*c) s ≤ |sin (w-w₀ x s c)| := by
    rw [RootSelect.sin_dist w (g.Lpos x) (g.trig x y).1 (g.trig x y).2.1,RootSelect.dist]
    exact (mul_le_of_le_one_right (abs_nonneg _) hN).trans
      (le_div_self (abs_nonneg _) hl hL)
  have h₂ : |sin w*(x*c)-cos w*s| * RootSelect.len c (x*s) ≤
      |sin (w-π/2-z₀ x s c)| := by
    rw [RootSelect.sin_dist (w-π/2) (g.Bpos x) (g.trig y x).2.2.1 (g.trig y x).2.2.2,
      RootSelect.dist,cos_sub_pi_div_two,sin_sub_pi_div_two,
      show -cos w*s-sin w* -(x*c) = sin w*(x*c)-cos w*s by ring,
      show RootSelect.len s (-(x*c)) = RootSelect.len (x*c) s by
        unfold RootSelect.len; rw [neg_sq,add_comm]]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL).trans
      (le_div_self (abs_nonneg _) hn hN)
  linarith only [hsep,h₁,h₂,mul_le_mul h.r_le g.sc (by linarith only [g.t0]) h.dx.le]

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

def Tube (F : ℝ → ℝ → ℝ) (a b : ℝ) := ∀ u v, F u v ≠ 0 → |u| ≤ a ∧ |v| ≤ b

theorem Tube.small {A B : ℝ} (h : Tube F A B) (ha : A ≤ 1/200) (hb : B ≤ 1/200) :
    Tube F (1/200) (1/200) := fun _ _ hx => ⟨(h _ _ hx).1.trans ha,(h _ _ hx).2.trans hb⟩

theorem first_tube (h : Rates a b x y) (g : Arc τ s c) (k : Scale a τ S)
    (hd : d = 0 ∨ ‖d‖ = 3) :
    Tube (profile x y S τ d) (r x y*τ/200) (1/200) :=
  fun _ _ => profileSupp h g k hd

theorem second_tube (h : Rates a b x y) (g : Arc τ s c) (k : Scale a τ S)
    (hd : d = 0 ∨ ‖d‖ = 3) :
    Tube (fun v u => profile x y S τ d u v) (1/200) (r x y*τ/200) :=
  fun _ _ hu => (profileSupp h g k hd hu).symm

theorem Tube.one (hf : Tube F (1/200) (1/200)) (hw : |w| ≤ 2*π) (hz : |z| ≤ 2*π)
    {m n : ℤ} {r t : ℝ} (hw' : w = w₀ x s c+r+m*π)
    (hz' : z = z₀ y s c+t+n*π) (he : F r t = 1) :
    patch x y s c w z F = 1 := by
  obtain ⟨hr,ht⟩ := hf _ _ (by rw [he]; norm_num : F r t ≠ 0)
  have hm := liftMem hw (atanBound _) (hr) hw'
  have hn := liftMem hz (show |z₀ y s c| ≤ π/2 by rw [z₀,abs_neg]; exact atanBound _)
    (ht) hz'
  have h₁ : w-w₀ x s c-m*π = r := by linarith only [hw']
  have h₂ : z-z₀ y s c-n*π = t := by linarith only [hz']
  rw [patch,Finset.sum_eq_single_of_mem m hm]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · rw [h₁,h₂,he]
    · intro j _ hj
      by_contra hne
      exact hj (liftUnique ((hf _ _ hne).2) (by rw [h₂]; exact ht))
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_contra hne
    exact hi (liftUnique ((hf _ _ hne).1) (by rw [h₁]; exact hr))

theorem Tube.near {A B : ℝ} (hf : Tube F A B) (hp : patch x y s c w z F ≠ 0) :
    |sin (w-w₀ x s c)| ≤ A ∧ |sin (z-z₀ y s c)| ≤ B := by
  obtain ⟨m,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨n,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hr,ht⟩ := hf _ _ hn
  have hs (x : ℝ) (i : ℤ) : |sin x| ≤ |x-i*π| := by
    have he : |sin (x-i*π)| = |sin x| := by
      have hu := sin_add_int_mul_pi (x-i*π) i
      rw [sub_add_cancel] at hu
      conv => rhs; rw [hu,abs_mul,abs_neg_one_zpow,one_mul]
    rw [← he]
    exact abs_sin_le_abs
  exact ⟨(hs _ m).trans hr,(hs _ n).trans ht⟩

theorem Tube.bound (hf : Tube F (1/200) (1/200))
    (hb : ∀ r t, |F r t| ≤ 1) (w z : ℝ) : |patch x y s c w z F| ≤ 1 := by
  by_cases hp : patch x y s c w z F = 0
  · rw [hp,abs_zero]; exact zero_le_one
  obtain ⟨m,hm,hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨n,hn,hn'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  obtain ⟨hr,ht⟩ := hf _ _ hn'
  rw [patch,Finset.sum_eq_single_of_mem m hm]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · exact hb _ _
    · intro j _ hj
      by_contra hne
      exact hj (liftUnique ((hf _ _ hne).2) (ht))
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_contra hne
    exact hi (liftUnique ((hf _ _ hne).1) (hr))

theorem disjoint (h : Rates a b x y) (g : Arc τ s c) (k : Scale a τ S)
    (hd : d = 0 ∨ ‖d‖ = 3) (he : e = 0 ∨ ‖e‖ = 3) (w z : ℝ) :
    patch x y s c w z (profile x y S τ d) = 0 ∨
    patch y x s c (z-π/2) (w-π/2) (fun v u => profile x y S τ e u v) = 0 := by
  by_contra! hp
  linarith only [separation h g w,((first_tube h g k hd).near hp.1).1,
    ((second_tube h g k he).near hp.2).2,mul_pos h.rpos g.t0]

theorem bound (h : Rates a b x y) (g : Arc τ (sin T) (cos T)) (k : Scale a τ S)
    (hd : d = 0 ∨ ‖d‖ = 3) (he : e = 0 ∨ ‖e‖ = 3) (w z : ℝ) :
    |both x y S τ T w z d e| ≤ 1 := by
  have ht : r x y*τ/200 ≤ 1/200 := by linarith only [g.t_le h]
  unfold both
  rcases disjoint h g k hd he w z with h₁|h₂
  · rw [h₁,zero_add]
    exact ((second_tube h g k he).small le_rfl ht).bound (fun v u => profileBound _ _ _ _ _ u v) _ _
  · rw [h₂,add_zero]
    exact ((first_tube h g k hd).small ht le_rfl).bound (profileBound _ _ _ _ _) _ _

/-- Both branches with arbitrary allowed shifts reproduce the entire
small-symbol set on the principal cube of angles. -/
theorem plateau (h : Rates a b x y) (g : Arc τ (sin T) (cos T)) (k : Scale a τ S)
    (hd : d = 0 ∨ ‖d‖ = 3) (he : e = 0 ∨ ‖e‖ = 3)
    (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S)) (hw : |w| ≤ π) (hz : |z| ≤ π) :
    both x y S τ T w z d e = 1 := by
  have ht : r x y*τ/200 ≤ 1/200 := by linarith only [g.t_le h]
  have hg := disjoint h g k hd he w z
  unfold both
  rcases selectPulled h g k hp with ⟨m,n,u,v,h₁,h₂,hf⟩|⟨m,n,u,v,h₁,h₂,hf⟩
  · have hu := ((first_tube h g k hd).small ht le_rfl).one
      (by linarith only [hw,pi_pos] : |w| ≤ 2*π) (by linarith only [hz,pi_pos] : |z| ≤ 2*π)
      h₁ h₂ (shiftedOne hd _ hf)
    rw [hu] at hg ⊢
    rw [hg.resolve_left one_ne_zero,add_zero]
  · have half (t : ℝ) (h : |t| ≤ π) : |t-π/2| ≤ 2*π := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h,pi_pos]
    have hv := ((second_tube h g k he).small le_rfl ht).one (half _ hz) (half _ hw)
      h₂ h₁ (shiftedOne he _ hf)
    rw [hv] at hg ⊢
    rw [hg.resolve_right one_ne_zero,zero_add]

end RareRoot
