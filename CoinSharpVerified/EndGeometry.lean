import SectorCover

/-! Angular ends in §4.1 of SharpUpper. The real symbol equation forces one
narrow coordinate. The imaginary equation then controls both drift products
simultaneously. This allows a union of two smooth rectangles with widths chosen
from the frozen rates, without a dyadic sum in the wider coordinate. -/
noncomputable section
namespace EndGeometry
open Real CriticalGeometry SmoothPartition
open scoped ContDiff

variable {D E c s u v p q h a b T w z S : ℝ}

/-- Here v=sin w and p=cos z. -/
structure Bounds (h D E v p : ℝ) : Prop where
  narrow : |v| ≤ 6*h ∨ |p| ≤ 6*h
  first : |D| * |v| ≤ 16*h
  second : |E| * |p| ≤ 16*h

private theorem three_fourths {x y : ℝ} (hc : x^2+y^2 = 1) (hy : |y| ≤ 1/2) :
    3/4 ≤ |x| := by
  have hs := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at hs
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [hc,hs]

private theorem product_bound {x y u v : ℝ} (hx : |x| ≤ 1)
    (hy : |y| ≤ 2*h) (hu : |u| ≤ 1) :
    |x*y*v*u| ≤ 2*h*|v| := by
  simp only [abs_mul]
  apply (mul_le_of_le_one_right (by positivity) hu).trans
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy) (abs_nonneg _)

private theorem narrow (hh : 0 < h) (hc : 3/4 ≤ |c|) (hs : |s| ≤ 2*h)
    (hd : |D| ≤ 1) (he : |E| ≤ 1) (hu : |u| ≤ 1) (hq : |q| ≤ 1)
    (hr : |Chart.R D E c s u v p q| ≤ h^2) : |v| ≤ 6*h ∨ |p| ≤ 6*h := by
  have h₁ := product_bound (v:=p) hd hs hu
  have h₂ := product_bound (v:=v) he hs hq
  have hp : 3/4*|p| * |v| ≤ h^2 + 2*h*|p| + 2*h*|v| := by
    calc
      _ ≤ |c*p*v| := by
        rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (abs_nonneg _)
      _ = |Chart.R D E c s u v p q + D*s*p*u - E*s*v*q| := by
        rw [show Chart.R D E c s u v p q + D*s*p*u - E*s*v*q = c*p*v by
          unfold Chart.R; ring]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hr h₁)) h₂)
  by_contra! hn
  have h₃ := mul_nonneg (sub_nonneg.mpr hn.1.le) (sub_nonneg.mpr hn.2.le)
  have h₄ := mul_le_mul_of_nonneg_left hn.1.le hh.le
  have h₅ := mul_le_mul_of_nonneg_left hn.2.le hh.le
  linarith only [hp,h₃,h₄,h₅,sq_pos_of_pos hh]

private theorem drift (hh : 0 < h) (hh' : h ≤ 1/16)
    (hc : 3/4 ≤ |c|) (hc' : |c| ≤ 1) (hs : |s| ≤ 2*h)
    (hd : |D| ≤ 1) (hu : u^2+v^2 = 1) (hu' : |u| ≤ 1) (hq : |q| ≤ 1)
    (hv : |v| ≤ 6*h) (hi : |Chart.I D E c s u v p q| ≤ h^2) :
    |E| * |p| ≤ 16*h := by
  have h₁ : |s*q*u| ≤ 2*h := by
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hu').trans
      ((mul_le_of_le_one_right (abs_nonneg _) hq).trans hs)
  have h₂ : |D*c*q*v| ≤ 6*h := by
    simp only [abs_mul]
    have hdc := (mul_le_of_le_one_left (abs_nonneg _) hd).trans hc'
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) hdc).trans hq)).trans hv
  have hc₀ := three_fourths hu (show |v| ≤ 1/2 by linarith only [hh',hv])
  have hp : (3/4)*(3/4)*(|E| * |p|) ≤ h^2 + 2*h + 6*h := by
    calc
      _ ≤ (|c| * |u|)*(|E| * |p|) := mul_le_mul_of_nonneg_right
        (mul_le_mul hc hc₀ (by norm_num) (abs_nonneg _)) (by positivity)
      _ = |E*c*p*u| := by simp only [abs_mul]; ring
      _ = |Chart.I D E c s u v p q - s*q*u + D*c*q*v| := by
        rw [show Chart.I D E c s u v p q - s*q*u + D*c*q*v = E*c*p*u by
          unfold Chart.I; ring]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add hi h₁)) h₂)
  linarith only [hp,mul_le_mul_of_nonneg_right hh' hh.le,hh]

theorem reduced_bounds (hh : 0 < h) (hh' : h ≤ 1/16) (hs : |sin T| ≤ 2*h)
    (hd : |D| ≤ 1) (he : |E| ≤ 1)
    (hlow : ‖reduced D E (sin T) (cos T) w z‖ ≤ h^2) :
    Bounds h D E (sin w) (cos z) := by
  have hr : |Chart.R D E (cos T) (sin T) (cos w) (sin w) (cos z) (sin z)| ≤ h^2 := by
    simpa [reduced] using (Complex.abs_re_le_norm _).trans hlow
  have hi : |Chart.I D E (cos T) (sin T) (cos w) (sin w) (cos z) (sin z)| ≤ h^2 := by
    simpa [reduced] using (Complex.abs_im_le_norm _).trans hlow
  have hc := three_fourths (cos_sq_add_sin_sq T)
    (show |sin T| ≤ 1/2 by linarith only [hs,hh'])
  have hn := narrow hh hc hs hd he (abs_cos_le_one w) (abs_sin_le_one z) hr
  suffices ht : |D| * |sin w| ≤ 16*h ∧ |E| * |cos z| ≤ 16*h from ⟨hn,ht.1,ht.2⟩
  rcases hn with hv|hp
  · exact ⟨((mul_le_of_le_one_left (abs_nonneg _) hd).trans hv).trans (by linarith),
      drift hh hh' hc (abs_cos_le_one T) hs hd (cos_sq_add_sin_sq w)
        (abs_cos_le_one w) (abs_sin_le_one z) hv hi⟩
  · refine ⟨drift hh hh' hc (abs_cos_le_one T) (s := -sin T) (by rwa [abs_neg]) he
      (sin_sq_add_cos_sq z) (abs_sin_le_one z) (abs_cos_le_one w) hp ?_,
      ((mul_le_of_le_one_left (abs_nonneg _) he).trans hp).trans (by linarith)⟩
    rwa [show Chart.I E D (cos T) (-sin T) (sin z) (cos z) (sin w) (cos w) =
      -Chart.I D E (cos T) (sin T) (cos w) (sin w) (cos z) (sin z) by unfold Chart.I; ring,
      abs_neg]

theorem low (hh : 0 < h) (hh' : h ≤ 1/16) (hs : |sin T| ≤ 2*h)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hlow : ‖pulled a b T w z‖ ≤ h^2) :
    Bounds h (1-a-b) (b-a) (sin w) (cos z) := by
  apply reduced_bounds hh hh' hs
  · exact abs_le.mpr ⟨by linarith [ha.2,hb.2],by linarith [ha.1,hb.1]⟩
  · exact abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
  · rw [pulled_eq,norm_mul,multiplier_norm] at hlow
    linarith only [hlow,sq_nonneg h]

/-- The scale of the wider side is selected once from the frozen drift. -/
def width (h d : ℝ) : ℝ := (16*h)/max (16*h) |d|

variable {r t d x : ℝ}

theorem width_pos (d : ℝ) (hh : 0 < h) : 0 < width h d := by
  unfold width
  positivity

theorem width_le (d : ℝ) (hh : 0 < h) : width h d ≤ 1 :=
  div_le_one_of_le₀ (le_max_left _ _) (by positivity)

theorem width_ge (hh : 0 < h) (hh' : h ≤ 1/16) (hd : |d| ≤ 1) :
    16*h ≤ width h d := by
  rw [width,le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (max_le (by linarith) hd)

theorem width_drift (d : ℝ) (hh : 0 < h) : |d| * width h d ≤ 16*h := by
  have hp := width_pos d hh
  apply (mul_le_mul_of_nonneg_right (le_max_right (16*h) |d|) hp.le).trans
  rw [width,mul_div_cancel₀ _ (by positivity)]

theorem width_of_drift (hh : 0 < h) (hx : |x| ≤ 1) (hb : |d| * |x| ≤ 16*h) :
    |x| ≤ width h d := by
  rw [width,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total (16*h) |d| with ht|ht
  · simpa only [max_eq_right ht] using hb
  · rw [max_eq_left ht]
    exact mul_le_of_le_one_right (by positivity) hx

theorem Bounds.planes (hb : Bounds h D E v p) (hr : 0 < r) :
    (r ≤ |v| → |D| ≤ 16*h/r) ∧ (r ≤ |p| → |E| ≤ 16*h/r) := by
  exact ⟨fun hv => (le_div_iff₀ hr).mpr
    ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hb.first),
    fun hp => (le_div_iff₀ hr).mpr
    ((mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hb.second)⟩

def strip (r x : ℝ) := disk (x/r) 0

def box (r t w z : ℝ) := strip r (sin w) * strip t (cos z)

def bump (h D E w z : ℝ) :=
  box (16*h) (width h E) w z + box (width h D) (16*h) w z - box (16*h) (16*h) w z

theorem strip_one (hr : 0 < r) (hx : |x| ≤ r) : strip r x = 1 := by
  have he : |x/r| ≤ 1 := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact hx
  apply disk_one
  simpa only [sq_abs,one_pow,zero_pow (by decide : 2 ≠ 0),add_zero] using
    pow_le_pow_left₀ (abs_nonneg _) he 2

theorem strip_zero (hr : 0 < r) (hx : 2*r ≤ |x|) : strip r x = 0 := by
  have he : 2 ≤ |x/r| := by rw [abs_div,abs_of_pos hr,le_div_iff₀ hr]; exact hx
  apply disk_zero
  have hy := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 2
  rw [sq_abs] at hy
  linarith only [hy]

theorem strip_bounds (r x : ℝ) : 0 ≤ strip r x ∧ strip r x ≤ 1 :=
  disk_bounds _ _

theorem strip_mono (hr : 0 < r) (ht : r ≤ t) (x : ℝ) : strip r x ≤ strip t x := by
  have he : |x/t| ≤ |x/r| := by
    rw [abs_div,abs_div,abs_of_pos hr,abs_of_pos (hr.trans_le ht)]
    exact div_le_div_of_nonneg_left (abs_nonneg x) hr ht
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at hs
  exact smoothTransition.monotone (by linarith only [hs])

theorem box_support (hr : 0 < r) (ht : 0 < t) (hb : box r t w z ≠ 0) :
    |sin w| < 2*r ∧ |cos z| < 2*t := by
  exact ⟨lt_of_not_ge fun hn => (left_ne_zero_of_mul hb) (strip_zero hr hn),
    lt_of_not_ge fun hn => (right_ne_zero_of_mul hb) (strip_zero ht hn)⟩

theorem bump_bounds (hh : 0 < h) (hh' : h ≤ 1/16) (_hd : |D| ≤ 1) (he : |E| ≤ 1)
    (w z : ℝ) : 0 ≤ bump h D E w z ∧ bump h D E w z ≤ 1 := by
  have ha := strip_bounds (16*h) (sin w)
  have hb := strip_bounds (16*h) (cos z)
  have hu := strip_bounds (width h D) (sin w)
  have hv := strip_bounds (width h E) (cos z)
  have hav := strip_mono (by positivity) (width_ge hh hh' he) (cos z)
  unfold bump box
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hav ha.1,mul_nonneg hu.1 hb.1]
  · linarith only [mul_le_of_le_one_right ha.1 hv.2,mul_le_of_le_one_left hb.1 hu.2,
      mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]

theorem bump_one (hh : 0 < h) (hlow : Bounds h D E (sin w) (cos z)) :
    bump h D E w z = 1 := by
  have hx := width_of_drift hh (abs_sin_le_one w) hlow.first
  have hy := width_of_drift hh (abs_cos_le_one z) hlow.second
  unfold bump box
  rw [strip_one (width_pos D hh) hx,strip_one (width_pos E hh) hy]
  rcases hlow.narrow with hw|hz
  · rw [strip_one (by positivity) (show |sin w| ≤ 16*h by linarith)]
    ring
  · rw [strip_one (by positivity) (show |cos z| ≤ 16*h by linarith)]
    ring

theorem bump_support (hh : 0 < h) (hb : bump h D E w z ≠ 0) :
    |sin w| < 32*h ∨ |cos z| < 32*h := by
  by_contra! he
  have hx := strip_zero (by positivity) (show 2*(16*h) ≤ |sin w| by linarith [he.1])
  have hy := strip_zero (by positivity) (show 2*(16*h) ≤ |cos z| by linarith [he.2])
  exact hb (by simp [bump,box,hx,hy])

theorem box_smooth (r t : ℝ) : ContDiff ℝ ∞ (Function.uncurry (box r t)) := by
  exact (disk_comp (contDiff_fst.sin.div_const r) contDiff_const).mul
    (disk_comp (contDiff_snd.cos.div_const t) contDiff_const)

theorem bump_smooth (h D E : ℝ) : ContDiff ℝ ∞ (Function.uncurry (bump h D E)) :=
  ((box_smooth _ _).add (box_smooth _ _)).sub (box_smooth _ _)

open AngularCount (tau)
open Reconstruction RadialIntegral SectorCover Finset

/-- One product multiplier. The two strip widths can be chosen independently. -/
def rect (n : ℕ) (r t : ℝ) (ξ : Torus) : ℂ :=
  ↑(edge n (radians ξ 0) * box r t (radians ξ 1) (radians ξ 2))

def localEnd (n : ℕ) (a b : ℝ) (ξ : Torus) : ℂ :=
  ↑(edge n (radians ξ 0) * bump (tau n) (1-a-b) (b-a) (radians ξ 1) (radians ξ 2))

def ends (n : ℕ) (a b : ℝ) (ξ : Torus) : ℂ :=
  ∑ i ∈ range 4, localEnd n a b (center i ξ)

variable {n : ℕ} {ξ : Torus}

theorem localEnd_eq (n : ℕ) (a b : ℝ) (ξ : Torus) :
    localEnd n a b ξ =
    rect n (16*tau n) (width (tau n) (b-a)) ξ +
    rect n (width (tau n) (1-a-b)) (16*tau n) ξ -
    rect n (16*tau n) (16*tau n) ξ := by
  simp only [localEnd,bump,rect,mul_sub,mul_add,Complex.ofReal_sub,Complex.ofReal_add]

theorem local_plateau (hh : tau n ≤ 1/16)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hs : 1/(100000*S) ≤ (tau n)^2) (hlow : Small a b S ξ) :
    localEnd n a b ξ = ↑(edge n (radians ξ 0)) := by
  unfold localEnd
  by_cases he : edge n (radians ξ 0) = 0
  · rw [he,zero_mul]
  have ht : |radians ξ 0| < 23/20 * tau n := lt_of_not_ge (fun h => he (edge_zero h))
  have hu : |sin (radians ξ 0)| ≤ 2*tau n :=
    abs_sin_le_abs.trans (by linarith [tau_pos n])
  rw [bump_one (tau_pos n) (low (tau_pos n) hh hu ha hb (hlow.pulled.trans hs)),mul_one]

theorem plateau (hh : tau n ≤ 1/16)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hs : 1/(100000*S) ≤ (tau n)^2) (hlow : Small a b S ξ) :
    ends n a b ξ = ↑(edges n ξ) := by
  rw [ends,edges,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => local_plateau hh ha hb hs (hlow.centered i)

theorem end_bound (hh : tau n ≤ 1/16)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ξ : Torus) : ‖ends n a b ξ‖ ≤ edges n ξ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have hu := bump_bounds (tau_pos n) hh
    (show |1-a-b| ≤ 1 from abs_le.mpr ⟨by linarith [ha.2,hb.2],by linarith [ha.1,hb.1]⟩)
    (show |b-a| ≤ 1 from abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩)
    (radians (center i ξ) 1) (radians (center i ξ) 2)
  have he := (edge_bounds n (radians (center i ξ) 0)).1
  rw [localEnd,Complex.norm_of_nonneg (mul_nonneg he hu.1)]
  exact mul_le_of_le_one_right he hu.2

end EndGeometry

