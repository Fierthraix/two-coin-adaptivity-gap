import EndKernel

/-! A single end rectangle for ordered rates with a small first bias.
The real and imaginary equations are combined before taking absolute values.
This retains the factor b in the drift of the wider transverse direction. -/
noncomputable section
namespace RareEndGeometry
open Real CriticalGeometry SmoothPartition SectorCover Finset
open Reconstruction Localization RadialIntegral MeasureTheory
open AngularCount (tau)
open EndGeometry (rect strip strip_bounds strip_one box)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ} {a b h T w z S : ℝ} {ξ : Torus}

def width (h a b : ℝ) := EndGeometry.width h ((b-a)/b)

theorem width_strong (hh : 0 < h) (hh' : h ≤ 1/16) (ha : 0 < a) (hab : a ≤ b) :
    16*h ≤ width h a b ∧ width h a b ≤ 1 ∧ |b-a| * width h a b ≤ 16*b*h := by
  have hp := ha.trans_le hab
  have hd : |(b-a)/b| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact div_le_one_of_le₀ (by linarith) hp.le
  refine ⟨EndGeometry.width_ge hh hh' hd,EndGeometry.width_le _ hh,?_⟩
  have he := EndGeometry.width_drift ((b-a)/b) hh
  rw [abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_iff₀ hp] at he
  exact he.trans_eq (by ring)

theorem width_spec (hh : 0 < h) (hh' : h ≤ 1/16) (ha : 0 < a) (hab : a ≤ b) :
    h ≤ width h a b ∧ width h a b ≤ 1 ∧ |b-a| * width h a b ≤ 256*b*h := by
  obtain ⟨hl,hu,hd⟩ := width_strong hh hh' ha hab
  exact ⟨by linarith only [hl,hh],hu,hd.trans (by linarith only [mul_pos (ha.trans_le hab) hh])⟩

def ends (n : ℕ) (a b : ℝ) (ξ : Torus) : ℂ :=
  ∑ i ∈ range 4, rect n (16*tau n) (width (tau n) a b) (center i ξ)

theorem ends_integrable (n : ℕ) (a b : ℝ) : Integrable (ends n a b) := by
  refine integrable_finsetSum (range 4)
    (f:=fun i => rect n (16*tau n) (width (tau n) a b) ∘ Sectors.quarter (-(i:ℤ))) ?_
  intro i _
  exact (Sectors.quarter_transport (-(i:ℤ))).mp.integrable_comp_of_integrable
    (EndKernel.rect_integrable _ _ _)

theorem restore_eq (n : ℕ) (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (ends n a b) s f x =
      4 * restore centered (rect n (16*tau n) (width (tau n) a b)) s f x := by
  let M := rect n (16*tau n) (width (tau n) a b)
  have hi (i : ℕ) := BandRestore.integrable_weighted
    ((Sectors.quarter_transport (-(i:ℤ))).mp.integrable_comp_of_integrable
      (show Integrable M from EndKernel.rect_integrable _ _ _)) s f x
  calc
    _ = ∑ i ∈ range 4, restore centered (M ∘ Sectors.quarter (-(i:ℤ))) s f x := by
      unfold restore ends
      simp only [sum_mul]
      exact integral_finsetSum (range 4) (fun i _ => hi i)
    _ = _ := by
      simp only [M,Sectors.restore_quarter,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem kernel_eq (n : ℕ) (a b : ℝ) (q : Point) :
    kernel centered (ends n a b) q =
      4 * kernel centered (rect n (16*tau n) (width (tau n) a b)) q := by
  have he := restore_eq n a b {0} (fun _ => 1) q
  rw [convolution _ _ _ _ (ends_integrable n a b),convolution _ _ _ _
    (EndKernel.rect_integrable _ _ _)] at he
  simpa using he

theorem end_bound (n : ℕ) (a b : ℝ) (ξ : Torus) : ‖ends n a b ξ‖ ≤ edges n ξ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have he := (edge_bounds n (radians (center i ξ) 0)).1
  have hu := strip_bounds (16*tau n) (sin (radians (center i ξ) 1))
  have hv := strip_bounds (width (tau n) a b) (cos (radians (center i ξ) 2))
  rw [rect,box,Complex.norm_of_nonneg (mul_nonneg he (mul_nonneg hu.1 hv.1))]
  exact mul_le_of_le_one_right he ((mul_le_of_le_one_right hu.1 hv.2).trans hu.2)

theorem norm_le (hn : 1 ≤ n) (a b : ℝ) (ξ : Torus) : ‖ends n a b ξ‖ ≤ 1 := by
  apply (end_bound n a b ξ).trans
  linarith only [SectorCover.complete hn ξ,budget_nonneg (range n) ξ]


section Geometry

variable {D E c s u v p q : ℝ}

private theorem near_one {x y : ℝ} (he : x^2+y^2 = 1) (hy : |y| ≤ 3/8) :
    7/8 ≤ |x| := by
  have hs := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at hs
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [he,hs]

private theorem first (hh : 0 < h) (hh' : h ≤ 1/16) (hD : 9/20 ≤ D) (hE : |E| ≤ 1/2)
    (hc : 7/8 ≤ |c|) (hc' : |c| ≤ 1) (hs : |s| ≤ 2*h)
    (hu : |u| ≤ 1) (hq : |q| ≤ 1) (hq' : q^2+p^2 = 1)
    (hi : |Chart.I D E c s u v p q| ≤ h^2)
    (hp : |p| ≤ 6*h) : |v| ≤ 16*h := by
  have h₁ : |s*q*u| ≤ 2*h := by
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hu).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hq).trans hs)
  have h₂ : |E*c*p*u| ≤ 3*h := by
    simp only [abs_mul]
    apply (mul_le_of_le_one_right (by positivity) hu).trans
    exact (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg E) hc').trans hE) hp
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hq₀ := near_one hq' (show |p| ≤ 3/8 by linarith only [hp,hh'])
  have hv : 9/20*(7/8)*(7/8)*|v| ≤ 2*h+3*h+h^2 := by
    calc
      _ ≤ |D*c*q*v| := by
        simp only [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul (mul_le_mul (hD.trans (le_abs_self D)) hc (by norm_num)
          (abs_nonneg _)) hq₀ (by norm_num) (by positivity)
      _ = |s*q*u + E*c*p*u - Chart.I D E c s u v p q| := by
        unfold Chart.I
        ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hi)
  linarith only [hv,mul_le_mul_of_nonneg_right hh' hh.le,hh]

/-- In this combination the two terms containing D*c*p*q*v cancel. -/
theorem cancellation (D E c s u v p q : ℝ) :
    D*q*Chart.R D E c s u v p q + p*Chart.I D E c s u v p q =
    (1-D^2)*s*p*q*u + E*(D*s*q^2*v+c*p^2*u) := by
  unfold Chart.R Chart.I
  ring

private theorem second (hh : 0 < h) (hh' : h ≤ 1/16) (hb : 0 < b)
    (hD : |D| ≤ 1) (hd : |1-D^2| ≤ 4*b) (hE : |E| ≤ b)
    (hc : 7/8 ≤ |c|) (hs : |s| ≤ 2*h)
    (hu : |u| ≤ 1) (hu' : u^2+v^2 = 1) (hq : |q| ≤ 1) (hp : |p| ≤ 1)
    (hr : |Chart.R D E c s u v p q| ≤ b*h^2)
    (hi : |Chart.I D E c s u v p q| ≤ b*h^2)
    (hv : |v| ≤ 6*h) (hp' : 16*h ≤ |p|) :
    |E| * |p| ≤ 16*b*h := by
  have hu₀ := near_one hu' (show |v| ≤ 3/8 by linarith only [hv,hh'])
  have h₁ : |D*q*Chart.R D E c s u v p q| ≤ b*h^2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) hD).trans hq)).trans hr
  have h₂ : |p*Chart.I D E c s u v p q| ≤ b*h^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans hi
  have h₃ : |(1-D^2)*s*p*q*u| ≤ 8*b*h*|p| := by
    simp only [abs_mul]
    apply (mul_le_of_le_one_right (by positivity) hu).trans
    apply (mul_le_of_le_one_right (by positivity) hq).trans
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hd hs (abs_nonneg _) (by positivity)).trans_eq (by ring)) (abs_nonneg _)
  have h₄ : |E*D*s*q*q*v| ≤ 12*b*h^2 := by
    simp only [abs_mul]
    have he := mul_le_mul ((mul_le_of_le_one_right (abs_nonneg E) hD).trans hE) hs
      (abs_nonneg _) hb.le
    have he' := (mul_le_of_le_one_right
      (by positivity : 0 ≤ |E| * |D| * |s|) hq).trans he
    exact (mul_le_mul ((mul_le_of_le_one_right (by positivity) hq).trans he') hv
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hw : 7/8*(7/8)*(|E| * |p|)*|p| ≤ b*h^2+b*h^2+8*b*h*|p|+12*b*h^2 := by
    calc
      _ ≤ |E*c*p^2*u| := by
        simp only [abs_mul,abs_pow]
        rw [show |E| * |c| * |p|^2*|u| = |c| * |u| * (|E| * |p|)*|p| by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hc hu₀ (by norm_num) (abs_nonneg _)) (by positivity)) (abs_nonneg _)
      _ = |D*q*Chart.R D E c s u v p q + p*Chart.I D E c s u v p q -
          (1-D^2)*s*p*q*u - E*D*s*q*q*v| := by
        rw [cancellation]
        ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
  have hp₀ := (show 0 < 16*h by positivity).trans_le hp'
  apply (mul_le_mul_iff_left₀ hp₀).mp
  linarith only [hw,mul_le_mul_of_nonneg_left hp' (mul_nonneg hb.le hh.le),
    mul_nonneg hb.le (sq_nonneg h)]

end Geometry


/-- The low locus is contained in one sine/cosine rectangle, including
the limit b=a where the second coordinate is unrestricted. -/
theorem low (hh : 0 < h) (hh' : h ≤ 1/16) (hs : |sin T| ≤ 2*h)
    (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hlow : ‖pulled a b T w z‖ ≤ a*h^2) :
    |sin w| ≤ 16*h ∧ |b-a| * |cos z| ≤ 16*b*h := by
  have hb₀ := ha.trans_le hab
  have hD : 9/20 ≤ 1-a-b := by linarith
  have hD' : |1-a-b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hE : |b-a| ≤ b := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith
  have hd : |1-(1-a-b)^2| ≤ 4*b := by
    have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hD' 2
    rw [sq_abs,one_pow] at hd₂
    rw [abs_of_nonneg (sub_nonneg.mpr hd₂)]
    linarith only [sq_nonneg (a+b),hab]
  have hn := (EndGeometry.low hh hh' hs
    (show a ∈ Set.Icc (0:ℝ) 1 from ⟨ha.le,by linarith⟩)
    (show b ∈ Set.Icc (0:ℝ) 1 from ⟨hb₀.le,by linarith⟩)
    (hlow.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith)))).narrow
  have hr : ‖reduced (1-a-b) (b-a) (sin T) (cos T) w z‖ ≤ b*h^2 := by
    rw [pulled_eq,norm_mul,multiplier_norm] at hlow
    linarith only [hlow,mul_le_mul_of_nonneg_right hab (sq_nonneg h),
      mul_nonneg hb₀.le (sq_nonneg h)]
  have hR : |Chart.R (1-a-b) (b-a) (cos T) (sin T) (cos w) (sin w) (cos z) (sin z)| ≤
      b*h^2 := by simpa [reduced] using (Complex.abs_re_le_norm _).trans hr
  have hI : |Chart.I (1-a-b) (b-a) (cos T) (sin T) (cos w) (sin w) (cos z) (sin z)| ≤
      b*h^2 := by simpa [reduced] using (Complex.abs_im_le_norm _).trans hr
  have hc := near_one (cos_sq_add_sin_sq T)
    (show |sin T| ≤ 3/8 by linarith only [hs,hh'])
  constructor
  · rcases hn with hv|hp
    · linarith only [hh,hv]
    · exact first hh hh' hD (hE.trans hb) hc (abs_cos_le_one T) hs (abs_cos_le_one w)
        (abs_sin_le_one z) (sin_sq_add_cos_sq z)
        (hI.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith))) hp
  · rcases le_total |cos z| (16*h) with hp|hp
    · exact (mul_le_mul hE hp (abs_nonneg _) hb₀.le).trans_eq (by ring)
    · have hv := hn.resolve_right (by linarith only [hh,hp])
      exact second hh hh' hb₀ hD' hd hE hc hs (abs_cos_le_one w) (cos_sq_add_sin_sq w)
        (abs_sin_le_one z) (abs_cos_le_one z) hR hI hv hp

theorem inclusion (hh : 0 < h) (hh' : h ≤ 1/16) (hs : |sin T| ≤ 2*h)
    (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hlow : ‖pulled a b T w z‖ ≤ a*h^2) :
    |sin w| ≤ 16*h ∧ |cos z| ≤ width h a b := by
  have hp := ha.trans_le hab
  obtain ⟨hw,hz⟩ := low hh hh' hs ha ha' hab hb hlow
  refine ⟨hw,EndGeometry.width_of_drift hh (abs_cos_le_one z) ?_⟩
  rw [abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_iff₀ hp]
  exact hz.trans_eq (by ring)

theorem local_plateau (hh : tau n ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hlow : ‖symbol (character centered ξ) (weights a b)‖ ≤ a*(tau n)^2) :
    rect n (16*tau n) (width (tau n) a b) ξ = ↑(edge n (radians ξ 0)) := by
  unfold rect
  by_cases he : edge n (radians ξ 0) = 0
  · rw [he,zero_mul]
  have ht : |radians ξ 0| < 23/20 * tau n := lt_of_not_ge (fun h => he (edge_zero h))
  have hu : |sin (radians ξ 0)| ≤ 2*tau n :=
    abs_sin_le_abs.trans (by linarith only [ht,tau_pos n])
  have hp : ‖pulled a b (radians ξ 0) (radians ξ 1) (radians ξ 2)‖ ≤ a*(tau n)^2 := by
    rw [← Centered.symbol_eq,show Centered.angle (radians ξ 0) (radians ξ 1) (radians ξ 2) = ξ
      from radian_radians ξ]
    exact hlow
  obtain ⟨hw,hz⟩ := inclusion (tau_pos n) hh hu ha ha' hab hb hp
  have h := tau_pos n
  rw [box,strip_one (by positivity) hw,strip_one (show 0 < width (tau n) a b from EndGeometry.width_pos _ h) hz,one_mul,mul_one]

theorem plateau (hh : tau n ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hlow : ‖symbol (character centered ξ) (weights a b)‖ ≤ a*(tau n)^2) :
    ends n a b ξ = ↑(edges n ξ) := by
  rw [ends,edges,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  apply local_plateau hh ha ha' hab hb
  rw [center,Sectors.quarter_symbol]
  exact hlow

theorem plateau_of_small (hh : tau n ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hs : 1/(100000*S) ≤ a*(tau n)^2) (hlow : Small a b S ξ) :
    ends n a b ξ = ↑(edges n ξ) := plateau hh ha ha' hab hb (le_trans hlow hs)


theorem positive_index (hh : tau n ≤ 1/16) : 1 ≤ n := by
  cases n with
  | zero => norm_num [AngularCount.tau] at hh
  | succ i => omega

theorem plateau_one {i : ℕ} (hh : tau n ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hlow : ‖symbol (character centered ξ) (weights a b)‖ ≤ a*(tau n)^2)
    (hi : i < 4) (ht : |radians (center i ξ) 0| ≤ 21/20*tau n) :
    ends n a b ξ = 1 := by
  have h₁ : 1 ≤ edges n ξ := by
    rw [← edge_one ht]
    exact single_le_sum (f:=fun i => edge n (radians (center i ξ) 0))
      (fun _ _ => (edge_bounds _ _).1) (mem_range.mpr hi)
  have h₂ : edges n ξ ≤ 1 := by
    linarith only [SectorCover.complete (positive_index hh) ξ,budget_nonneg (range n) ξ]
  rw [plateau hh ha ha' hab hb hlow,le_antisymm h₂ h₁,Complex.ofReal_one]

/-- Rapid product decay for the entire translated multiplier. -/
theorem kernel_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {a b : ℝ}, tau n ≤ 1/16 → ∀ q : Point,
      let h := tau n
      let r := width h a b
      ‖kernel centered (ends n a b) q‖ ≤
        C * h^2 * r / ((1+h*|Centered.d q|)^k *
          (1+16*h*|Centered.X q|)^k * (1+r*|Centered.Y q|)^k) := by
  obtain ⟨C,hC,hb⟩ := EndKernel.bound k
  refine ⟨64*C,by positivity,?_⟩
  intro n a b hh q
  have ht := tau_pos n
  have hw : 0 < width (tau n) a b := EndGeometry.width_pos _ ht
  have hw' : width (tau n) a b ≤ 1 := EndGeometry.width_le _ ht
  have hk := hb n (r:=16*tau n) (by positivity) (by linarith only [hh]) hw hw' q
  dsimp only
  rw [kernel_eq,norm_mul,show ‖(4:ℂ)‖ = 4 from Complex.norm_ofNat _]
  apply (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [←mul_div_assoc,show 4*(C*tau n*(16*tau n)*width (tau n) a b) =
    64*C*tau n^2*width (tau n) a b by ring]

end RareEndGeometry

