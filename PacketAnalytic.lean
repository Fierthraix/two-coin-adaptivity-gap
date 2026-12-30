import Realize
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace PacketAnalytic
open Complex Realize MeasureTheory

/-! Complex logarithms are avoided.  With v = iτ, r = iσ and the correction
    h = i(θ−τ), the required ratio B/A is exp (2w), where w = a v/d − a h.
    This is equivalent to (1−a) sinh w = a exp(r) sinh(w+v+h).
    Subtracting the linear part leaves a contraction on a small closed disk. -/

private def sh (x : ℂ) := (cexp x - cexp (-x)) / 2
private def rem (x : ℂ) := sh x - x

private lemma rem_lip {b : ℝ} (hb : b ≤ 1) {x y : ℂ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖rem x - rem y‖ ≤ b^2 * ‖x-y‖ := by
  let g (z : ℂ) := (cexp z + cexp (-z)) / 2 - 1
  have der : ∀ z ∈ Metric.closedBall (0 : ℂ) b,
      HasDerivWithinAt rem (g z) (Metric.closedBall (0 : ℂ) b) z := by
    intro z _
    apply HasDerivAt.hasDerivWithinAt
    have d := hasDerivAt_id' z
    unfold rem sh
    simpa [g, Pi.sub_def] using (((d.cexp.sub d.neg.cexp).div_const 2).sub d)
  have bd : ∀ z ∈ Metric.closedBall (0 : ℂ) b, ‖g z‖ ≤ b^2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h₁ := norm_exp_sub_one_sub_id_le (hz.trans hb)
    have h₂ := norm_exp_sub_one_sub_id_le (x := -z) (by rw [norm_neg]; exact hz.trans hb)
    rw [norm_neg] at h₂
    have h₃ : (2:ℂ) * g z = (cexp z - 1 - z) + (cexp (-z) - 1 - -z) := by
      dsimp [g]
      ring
    have h₄ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    rw [← h₃, norm_mul, Complex.norm_ofNat] at h₄
    nlinarith [norm_nonneg z]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der bd (convex_closedBall 0 b)
    (by simpa [Metric.mem_closedBall]) (by simpa [Metric.mem_closedBall])

private lemma rem_zero : rem 0 = 0 := by simp [rem, sh]

private lemma sh_lip {b : ℝ} (hb : b ≤ 1) {x y : ℂ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖sh x - sh y‖ ≤ 2 * ‖x-y‖ := by
  have h := rem_lip hb hx hy
  have he : sh x - sh y = (rem x - rem y) + (x-y) := by unfold rem; ring
  rw [he]
  have hb' : 0 ≤ b := (norm_nonneg _).trans hx
  have h2 := mul_le_mul_of_nonneg_right (show b^2 ≤ 1 by nlinarith) (norm_nonneg (x-y))
  exact (norm_add_le _ _).trans (by linarith)

def gap (a : ℝ) := 1-2*a
def scale (a : ℝ) := 2*a*(1-a)
def center (a : ℝ) (v : ℂ) := a*v/(gap a : ℂ)
def w (a : ℝ) (v h : ℂ) := center a v - a*h
def plus (a : ℝ) (v h : ℂ) := center a v + v + (1-(a:ℂ))*h

private def numerator (a : ℝ) (r x y : ℂ) :=
  (a:ℂ) * (cexp r - 1) * sh y + a * rem y - (1-(a:ℂ)) * rem x

def step (a : ℝ) (r v h : ℂ) :=
  -numerator a r (w a v h) (plus a v h) / (scale a : ℂ)

private lemma scale_ge {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2) : 1/4 ≤ scale a := by
  unfold scale
  nlinarith

private lemma norm_diff_one {a : ℝ} (ha' : a ≤ 1/2) : ‖1-(a:ℂ)‖ = 1-a := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.norm_of_nonneg (by linarith)

private lemma small {a b : ℝ} {v h : ℂ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (hw : ‖center a v‖ ≤ b/2) (hv : ‖center a v + v‖ ≤ b/2) (hh : ‖h‖ ≤ b/2) :
    ‖w a v h‖ ≤ b ∧ ‖plus a v h‖ ≤ b := by
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg (show 0 ≤ a by linarith)]
    nlinarith [norm_nonneg h]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_diff_one ha']
    nlinarith [norm_nonneg h]

private lemma num_lip {a b : ℝ} {r x y x' y' : ℂ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ 1/16) (hr : ‖r‖ ≤ 1/256) (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hx' : ‖x'‖ ≤ b) (hy' : ‖y'‖ ≤ b) :
    ‖numerator a r x y - numerator a r x' y'‖ ≤ (‖x-x'‖+‖y-y'‖)/16 := by
  have h0 := (norm_nonneg _).trans hx
  have h1 : b ≤ 1 := by linarith
  have h2 : b^2 ≤ 1/256 := by nlinarith
  have h3 : ‖cexp r - 1‖ ≤ 1/128 := by
    exact (norm_exp_sub_one_le (by linarith : ‖r‖ ≤ 1)).trans (by linarith)
  have ha0 : ‖(a:ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg (by linarith : 0 ≤ a)]; linarith
  have ha1 : ‖1-(a:ℂ)‖ ≤ 1 := by rw [norm_diff_one ha']; linarith
  have eqn : numerator a r x y - numerator a r x' y' =
      (a:ℂ)*(cexp r-1)*(sh y-sh y')+a*(rem y-rem y')-(1-(a:ℂ))*(rem x-rem x') := by
    unfold numerator
    ring
  rw [eqn]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul]
  have hu := mul_le_mul ha0 h3 (norm_nonneg _) zero_le_one
  have hu' := mul_le_mul hu (sh_lip h1 hy hy') (norm_nonneg _) (by norm_num)
  have ht := mul_le_mul ha0 ((rem_lip h1 hy hy').trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) zero_le_one
  have hs := mul_le_mul ha1 ((rem_lip h1 hx hx').trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) zero_le_one
  linarith [norm_nonneg (x-x'), norm_nonneg (y-y')]


private lemma step_bd {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (z : ℂ) : ‖-z / (scale a : ℂ)‖ ≤ 4 * ‖z‖ := by
  have hs := scale_ge ha ha'
  rw [norm_div, norm_neg, Complex.norm_of_nonneg (by linarith : 0 ≤ scale a)]
  exact (div_le_iff₀ (by linarith : 0 < scale a)).2
    (by nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg z)])

private lemma step_lip {a b : ℝ} {v r h g : ℂ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ 1/16) (hr : ‖r‖ ≤ 1/256) (hw : ‖center a v‖ ≤ b/2)
    (hv : ‖center a v + v‖ ≤ b/2) (hh : ‖h‖ ≤ b/2) (hg : ‖g‖ ≤ b/2) :
    ‖step a r v h - step a r v g‖ ≤ (1/2:ℝ) * ‖h-g‖ := by
  obtain ⟨h₁,h₂⟩ := small ha ha' hw hv hh
  obtain ⟨g₁,g₂⟩ := small ha ha' hw hv hg
  have hl := num_lip ha ha' hb hr h₁ h₂ g₁ g₂
  have e₁ : w a v h - w a v g = -(a:ℂ)*(h-g) := by unfold w; ring
  have e₂ : plus a v h - plus a v g = (1-(a:ℂ))*(h-g) := by unfold plus; ring
  rw [e₁, e₂, norm_mul, norm_neg, norm_mul, norm_diff_one ha',
    Complex.norm_of_nonneg (by linarith : 0 ≤ a)] at hl
  unfold step
  rw [← sub_div, neg_sub_neg, ← neg_sub]
  exact (step_bd ha ha' _).trans (by linarith only [hl, norm_nonneg (h-g)])

private lemma step_small {a b : ℝ} {v r h : ℂ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ 1/16) (hr : ‖r‖ ≤ 1/256) (hw : ‖center a v‖ ≤ b/2)
    (hv : ‖center a v + v‖ ≤ b/2) (hh : ‖h‖ ≤ b/2) :
    ‖step a r v h‖ ≤ b/2 := by
  have bh := (norm_nonneg _).trans hh
  obtain ⟨h₁,h₂⟩ := small ha ha' hw hv hh
  have z : ‖(0:ℂ)‖ ≤ b := by rw [norm_zero]; linarith
  have hl := num_lip ha ha' hb hr h₁ h₂ z z
  have he : numerator a r 0 0 = 0 := by simp [numerator, rem_zero, sh]
  rw [he, sub_zero, sub_zero, sub_zero] at hl
  exact (step_bd ha ha' _).trans (by linarith)

private lemma step_zero {a b : ℝ} {v r : ℂ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ 1/16) (hr : ‖r‖ ≤ 1/256) (hw : ‖center a v‖ ≤ b/2)
    (hv : ‖center a v + v‖ ≤ b/2) :
    ‖step a r v 0‖ ≤ 4 * (4*‖r‖*b + b^2*‖v‖ + gap a * (b^2*b)) := by
  let x := center a v
  let y := x+v
  have hx : ‖x‖ ≤ b := by dsimp [x]; linarith [norm_nonneg (center a v)]
  have hy : ‖y‖ ≤ b := by dsimp [x, y]; linarith [norm_nonneg (center a v+v)]
  have h0 : 0 ≤ b := (norm_nonneg _).trans hx
  have h1 : b ≤ 1 := by linarith
  have z : ‖(0:ℂ)‖ ≤ b := by simpa
  have h₂ := rem_lip h1 hx z
  rw [rem_zero, sub_zero, sub_zero] at h₂
  have h₃ := rem_lip h1 hy hx
  have hyx : y - x = v := by unfold y; abel
  rw [hyx] at h₃
  have h₄ := sh_lip h1 hy z
  have sz : sh 0 = 0 := by simp [sh]
  rw [sz, sub_zero, sub_zero] at h₄
  have he : numerator a r (w a v 0) (plus a v 0) =
      (a:ℂ)*(cexp r-1)*sh y + a*(rem y-rem x) - (gap a:ℂ)*rem x := by
    unfold numerator w plus gap
    push_cast
    simp only [mul_zero, sub_zero, add_zero]
    dsimp [y, x]
    ring
  unfold step
  rw [he]
  refine (step_bd ha ha' _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul]
  have ha0 : ‖(a:ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg (by linarith : 0 ≤ a)]; linarith
  have hg : 0 ≤ gap a := by unfold gap; linarith
  rw [Complex.norm_of_nonneg hg]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have he' := mul_le_mul ha0 (norm_exp_sub_one_le (by linarith : ‖r‖ ≤ 1))
      (norm_nonneg _) zero_le_one
    convert mul_le_mul he' (h₄.trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
      (norm_nonneg _) (by positivity) using 1
    ring
  · simpa only [one_mul] using mul_le_mul ha0 h₃ (norm_nonneg _) zero_le_one
  · exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg b))) hg

theorem correction {a b : ℝ} {v r : ℂ} (ha : 1/4 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ 1/16) (hr : ‖r‖ ≤ 1/256) (hw : ‖center a v‖ ≤ b/2)
    (hv : ‖center a v + v‖ ≤ b/2) :
    ∃ h : ℂ, ‖h‖ ≤ b/2 ∧ step a r v h = h ∧
      ‖h‖ ≤ 8 * (4*‖r‖*b + b^2*‖v‖ + gap a * (b^2*b)) := by
  let B := Metric.closedBall (0:ℂ) (b/2)
  have hB (z : ℂ) : z ∈ B ↔ ‖z‖ ≤ b/2 := by simp [B, Metric.mem_closedBall]
  have hzero : ‖(0:ℂ)‖ ≤ b/2 := by
    rw [norm_zero]
    exact (norm_nonneg _).trans hw
  have hmap : Set.MapsTo (step a r v) B B := by
    intro x hx
    exact (hB _).2 (step_small ha ha' hb hr hw hv ((hB _).1 hx))
  have ht : ContractingWith (1/2) (hmap.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (step a r v x.val) (step a r v y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    simpa using step_lip ha ha' hb hr hw hv ((hB _).1 x.prop) ((hB _).1 y.prop)
  obtain ⟨h,hmem,hfix,_⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmap ht
      ((hB _).2 hzero) (edist_ne_top _ _)
  change step a r v h = h at hfix
  refine ⟨h,(hB _).1 hmem,hfix,?_⟩
  have hl := step_lip ha ha' hb hr hw hv ((hB _).1 hmem) hzero
  rw [sub_zero, hfix] at hl
  linarith only [hl, step_zero ha ha' hb hr hw hv, norm_sub_norm_le h (step a r v 0)]

def den (a : ℝ) (r v : ℂ) := (1-(a:ℂ)) - a * cexp (r+v)

theorem ratio {a : ℝ} {r v h : ℂ} (ha : 1/4 ≤ a) (ha' : a < 1/2)
    (hfix : step a r v h = h) :
    den a r (-(v+h)) = den a r (v+h) * cexp (2 * w a v h) := by
  have hd : 0 < gap a := by unfold gap; linarith
  have hs : 0 < scale a := by linarith [scale_ge ha ha'.le]
  unfold step at hfix
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne')] at hfix
  have lin : (gap a:ℂ) * center a v = a*v := by
    unfold center
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
  have hw : plus a v h = w a v h + (v+h) := by unfold plus w; ring
  have hz : (a:ℂ)*cexp r * sh (plus a v h) = (1-(a:ℂ)) * sh (w a v h) := by
    have elin : (a:ℂ)*plus a v h - (1-(a:ℂ))*w a v h = h*(scale a:ℂ) := by
      unfold gap at lin
      unfold plus w scale
      push_cast at lin ⊢
      linear_combination -lin
    unfold numerator rem at hfix
    linear_combination elin - hfix
  rw [hw] at hz
  unfold sh at hz
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-w a v h))
  unfold den
  rw [sub_mul, sub_mul, mul_assoc _ (cexp (2*w a v h)) _,
      ← Complex.exp_add, show 2*w a v h + -w a v h = w a v h by ring]
  rw [sub_mul]
  simp only [Complex.exp_add, neg_add, Complex.exp_neg] at hz ⊢
  linear_combination 2*hz

/-- A chosen root, with value zero outside the region of existence. -/
def root (a b : ℝ) (r v : ℂ) : ℂ := by
  classical
  exact if h : ∃ z : ℂ, ‖z‖ ≤ b/2 ∧ step a r v z = z then h.choose else 0

structure Domain (a b : ℝ) (r v : ℂ) : Prop where
  ha : 1/4 ≤ a
  ha' : a < 1/2
  hb : b ≤ 1/16
  hr : ‖r‖ ≤ 1/256
  hw : ‖center a v‖ ≤ b/2
  hv : ‖center a v + v‖ ≤ b/2

theorem root_spec {a b : ℝ} {r v : ℂ} (d : Domain a b r v) :
    ‖root a b r v‖ ≤ b/2 ∧ step a r v (root a b r v) = root a b r v := by
  classical
  obtain ⟨h,hh,hfix,_⟩ := correction d.ha d.ha'.le d.hb d.hr d.hw d.hv
  have hh' : ∃ z : ℂ, ‖z‖ ≤ b/2 ∧ step a r v z = z := ⟨h,hh,hfix⟩
  rw [root, dite_eq_left hh']
  exact hh'.choose_spec

theorem root_bound {a b : ℝ} {r v : ℂ} (d : Domain a b r v) :
    ‖root a b r v‖ ≤ 8 * (4*‖r‖*b + b^2*‖v‖ + gap a * (b^2*b)) := by
  obtain ⟨hmem,hfix⟩ := root_spec d
  have h0 : ‖(0:ℂ)‖ ≤ b/2 := by rw [norm_zero]; exact (norm_nonneg _).trans hmem
  have h := step_lip d.ha d.ha'.le d.hb d.hr d.hw d.hv hmem h0
  rw [hfix, sub_zero] at h
  linarith only [h, step_zero d.ha d.ha'.le d.hb d.hr d.hw d.hv,
    norm_sub_norm_le (root a b r v) (step a r v 0)]

theorem continuous_root {Ω : Type*} [TopologicalSpace Ω] {a b : ℝ} {r v : Ω → ℂ}
    (d : ∀ x, Domain a b (r x) (v x)) (cr : Continuous r) (cv : Continuous v) :
    Continuous (fun x => root a b (r x) (v x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let h := fun x => root a b (r x) (v x)
  have ht : Continuous (fun y => step a (r y) (v y) (h x)) := by
    unfold step numerator rem sh w plus center
    fun_prop
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hc := (Metric.continuousAt_iff'.mp (ht.continuousAt (x:=x))) (ε/2) (by linarith)
  filter_upwards [hc] with y hy
  have dy := d y
  have hl := step_lip dy.ha dy.ha'.le dy.hb dy.hr dy.hw dy.hv
    (root_spec dy).1 (root_spec (d x)).1
  change dist (h y) (h x) < ε
  rw [← dist_eq_norm, ← dist_eq_norm, (root_spec dy).2] at hl
  change dist (step a (r y) (v y) (h x)) (step a (r x) (v x) (h x)) < ε/2 at hy
  have hfix : step a (r x) (v x) (h x) = h x := (root_spec (d x)).2
  rw [hfix] at hy
  change dist (h y) (step a (r y) (v y) (h x)) ≤ _ * dist (h y) (h x) at hl
  linarith only [hy, hl, dist_triangle (h y) (step a (r y) (v y) (h x)) (h x)]

private def approxRoot (a : ℝ) (r v : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => step a r v (approxRoot a r v n)

private theorem approx_bound {a b : ℝ} {r v : ℂ} (d : Domain a b r v) (n : ℕ) :
    ‖approxRoot a r v n‖ ≤ b/2 ∧
    ‖root a b r v - approxRoot a r v n‖ ≤ (1/2:ℝ)^n := by
  obtain ⟨hs,hf⟩ := root_spec d
  induction n with
  | zero =>
    rw [approxRoot, sub_zero, norm_zero, pow_zero]
    exact ⟨(norm_nonneg _).trans hs, by linarith [d.hb]⟩
  | succ n ih =>
    rw [approxRoot, pow_succ']
    refine ⟨step_small d.ha d.ha'.le d.hb d.hr d.hw d.hv ih.1, ?_⟩
    have hl := step_lip d.ha d.ha'.le d.hb d.hr d.hw d.hv hs ih.1
    rw [hf] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))

/-- Holomorphic dependence along every complex analytic curve of admissible parameters. -/
theorem holomorphic_root {U : Set ℂ} {r v : ℂ → ℂ} {a b : ℝ} (ho : IsOpen U)
    (d : ∀ x ∈ U, Domain a b (r x) (v x))
    (hr : DifferentiableOn ℂ r U) (hv : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun x => root a b (r x) (v x)) U := by
  have hu : TendstoUniformlyOn (fun n x => approxRoot a (r x) (v x) n)
      (fun x => root a b (r x) (v x)) Filter.atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (approx_bound (d x hx) n).2 hn
  refine hu.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall ?_) ho
  intro n
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    simp only [approxRoot]
    unfold step numerator rem sh w plus center
    fun_prop

/-- ρ is 1/N.  The allowance of twice the real radii gives complex neighborhoods. -/
structure Shape (a ε ρ : ℝ) : Prop where
  he : 0 ≤ ε
  he' : ε ≤ 1/1000000
  ht : 0 < ρ
  hl : ρ ≤ gap a
  hu : gap a ≤ 2*ρ
  ht' : ρ ≤ 1/4

structure Window (ε ρ : ℝ) (r v : ℂ) : Prop where
  hr : ‖r‖ ≤ 2*ε*ρ^5
  hv : ‖v‖ ≤ 2*ε*ρ^3

def rad (ε ρ : ℝ) := 4*ε*ρ^2
def err (a ε ρ : ℝ) (r v : ℂ) := root a (rad ε ρ) r v

variable {a ε ρ : ℝ} {r v : ℂ}

lemma Shape.bias (ha : Shape a ε ρ) : 1/4 ≤ a ∧ a < 1/2 := by
  have hl := ha.hl
  have hu := ha.hu
  unfold gap at hl hu
  constructor <;> linarith [ha.ht, ha.ht']

theorem domain (ha : Shape a ε ρ) (hp : Window ε ρ r v) :
    Domain a (rad ε ρ) r v := by
  obtain ⟨h₁,h₂⟩ := ha.bias
  have he := ha.he
  have ht := ha.ht
  have ht' : ρ ≤ 1 := by linarith [ha.ht']
  have hw : ‖center a v‖ ≤ ε*ρ^2 := by
    unfold center
    have hd : 0 < gap a := lt_of_lt_of_le ht ha.hl
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hd.le,
      Complex.norm_of_nonneg (by linarith : 0 ≤ a), div_le_iff₀ hd]
    calc
      a*‖v‖ ≤ (1/2)*(2*ε*ρ^3) :=
        mul_le_mul h₂.le hp.hv (norm_nonneg _) (by norm_num)
      _ = ε*ρ^2 * ρ := by ring
      _ ≤ ε*ρ^2 * gap a := mul_le_mul_of_nonneg_left ha.hl (by positivity)
  refine ⟨h₁,h₂,?_,?_,?_,?_⟩
  · unfold rad
    have := mul_le_of_le_one_right (show 0 ≤ 4*ε by positivity) (pow_le_one₀ (n:=2) ht.le ht')
    linarith [ha.he']
  · have := mul_le_of_le_one_right (show 0 ≤ 2*ε by positivity) (pow_le_one₀ (n:=5) ht.le ht')
    linarith [hp.hr,ha.he']
  · unfold rad
    linarith [norm_nonneg (center a v)]
  · refine (norm_add_le _ _).trans ?_
    unfold rad
    linarith [hp.hv, mul_le_mul_of_nonneg_left ha.ht' (show 0 ≤ ε*ρ^2 by positivity),
      show 0 ≤ ε*ρ^2 by positivity]

theorem err_bound (ha : Shape a ε ρ) (hp : Window ε ρ r v) :
    ‖err a ε ρ r v‖ ≤ 1536*ε^2*ρ^7 := by
  have he := ha.he
  have ht := ha.ht
  refine (root_bound (domain ha hp)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hp.hr (show 0 ≤ 4*ε*ρ^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hp.hv (sq_nonneg (4*ε*ρ^2))
  have h₃ := mul_le_mul_of_nonneg_right ha.hu
    (show 0 ≤ (4*ε*ρ^2)^2*(4*ε*ρ^2) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith [ha.he'])
    (show 0 ≤ ε^2*ρ^7 by positivity)
  unfold rad
  linarith only [h₁,h₂,h₃,h₄]

theorem cauchy_err (ha : Shape a ε ρ) {U : Set ℂ} (ho : IsOpen U)
    {s t : ℂ → ℂ} (hs : DifferentiableOn ℂ s U) (ht : DifferentiableOn ℂ t U)
    (hp : ∀ x ∈ U, Window ε ρ (s x) (t x)) {z : ℂ} {R : ℝ}
    (hr : 0 < R) (hz : Metric.closedBall z R ⊆ U) (j : ℕ) :
    ‖iteratedDeriv j (fun x => err a ε ρ (s x) (t x)) z‖ ≤
    j.factorial * (1536*ε^2*ρ^7) / R^j := by
  have hh := holomorphic_root ho (fun x hx => domain ha (hp x hx)) hs ht
  have hsub : closure (Metric.ball z R) ⊆ U := Metric.closure_ball_subset_closedBall.trans hz
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hh.mono hsub).diffContOnCl
    (fun x hx => err_bound ha (hp x (hz (Metric.sphere_subset_closedBall hx))))

private lemma den_ne {z : ℂ} (ha : Shape a ε ρ) (hz : ‖z‖ ≤ 4*ε*ρ^2)
    (hp : Window ε ρ r v) : den a r z ≠ 0 := by
  have ht := ha.ht
  have he := ha.he
  have t1 : ρ ≤ 1 := by linarith [ha.ht']
  have hlt : ‖r+z‖ < ρ := by
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n:=4) ht.le t1) (show 0 ≤ 2*ε*ρ by positivity)
    have h2 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 4*ε*ρ by positivity)
    have h3 := mul_le_mul_of_nonneg_right ha.he' ht.le
    linarith only [ht,h1,h2,h3,hz,hp.hr,norm_add_le r z]
  have h1 := norm_exp_sub_one_le (hlt.le.trans t1)
  intro h
  have eq : (gap a:ℂ) = a * (cexp (r+z)-1) := by
    unfold gap
    push_cast
    unfold den at h
    linear_combination h
  have h2 := congrArg norm eq
  rw [Complex.norm_of_nonneg (ht.le.trans ha.hl), norm_mul,
    Complex.norm_of_nonneg (by linarith [ha.bias.1] : 0 ≤ a)] at h2
  linarith only [ha.hl, hlt, h2,
    mul_le_mul ha.bias.2.le h1 (norm_nonneg _) (by norm_num)]

theorem den_both (ha : Shape a ε ρ) (hp : Window ε ρ r v) :
    den a r (v+err a ε ρ r v) ≠ 0 ∧ den a r (-(v+err a ε ρ r v)) ≠ 0 := by
  have hm := (root_spec (domain ha hp)).1
  have he := ha.he
  have hh : ‖v+err a ε ρ r v‖ ≤ 4*ε*ρ^2 := by
    refine (norm_add_le _ _).trans ?_
    unfold err rad
    unfold rad at hm
    linarith only [hp.hv, hm, mul_le_mul_of_nonneg_left (show ρ ≤ 1 by linarith [ha.ht'])
      (show 0 ≤ ε*ρ^2 by positivity)]
  exact ⟨den_ne ha hh hp, den_ne ha (by rw [norm_neg]; exact hh) hp⟩


/-- The coherent complex evaluation and the centered frequency coordinates. -/
def ct (a : ℝ) := 2*a/gap a
def drift (a : ℝ) (t i l j m : ℕ) : ℝ :=
  ct a * ((i:ℝ)+l-t) + (i:ℝ)-j-a*(2*t-((i:ℝ)+l+(j+m)))
def diff (a : ℝ) (i l j m : ℕ) : ℝ :=
  (i:ℝ)-j-a*((i:ℝ)+l-(j+m))
def tot (a : ℝ) (i l j m : ℕ) : ℝ :=
  (i:ℝ)+j-a*((i:ℝ)+l+(j+m))
def phase (a : ℝ) (t i l j m : ℕ) (r v h : ℂ) :=
  v * drift a t i l j m + r * tot a i l j m + h * diff a i l j m
def point (a : ℝ) (r z : ℂ) := - (a:ℂ)*cexp (r+z) / den a r z
def cword (x : ℂ) (i l : ℕ) := x^i * (1-x)^l
def coeff (a : ℝ) (t u : ℕ) (r z : ℂ) :=
  (den a r z)^t * (den a r (-z))^u *
  cexp (-(a:ℂ) * (((t:ℂ)-u)*z + ((t:ℂ)+u)*r))
def atom (a : ℝ) (t u : ℕ) (r v h : ℂ) (i l j m : ℕ) : ℂ :=
  coeff a t u r (v+h) * cword (point a r (v+h)) i l * cword (point a r (-(v+h))) j m

lemma atom_coherent (a : ℝ) (t u : ℕ) (r v h : ℂ) (n : ℕ) :
    Coherent n (fun i l j m => (atom a t u r v h i l j m).re) := by
  constructor <;> intro i l j m _ _ <;> rw [← Complex.add_re] <;>
    apply congrArg Complex.re <;> unfold atom cword <;> simp only [pow_succ] <;> ring

private lemma clear_den {z : ℂ} (hd : den a r z ≠ 0) (i l : ℕ) :
    cword (point a r z) i l * den a r z ^ (i+l) =
      (-1:ℂ)^i * word a i l * cexp ((i:ℂ)*(r+z)) := by
  have hx : point a r z * den a r z = -(a:ℂ)*cexp (r+z) := div_mul_cancel₀ _ hd
  have hy : (1-point a r z) * den a r z = 1-(a:ℂ) := by
    rw [sub_mul, hx, one_mul]
    unfold den
    ring
  unfold cword word
  rw [pow_add, mul_mul_mul_comm, ← mul_pow, ← mul_pow, hx, hy, Complex.exp_nat_mul]
  push_cast
  rw [mul_pow, neg_eq_neg_one_mul (a:ℂ), mul_pow]
  ring

private lemma balance {A B w : ℂ} (h : B = A * cexp (2*w))
    (t u k s : ℕ) (hn : k+s = t+u) :
    A^t * B^u = A^k * B^s * cexp (2*w*((k:ℂ)-t)) := by
  have hh : (k:ℂ)+s = (t:ℂ)+u := by exact_mod_cast hn
  rw [h, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← mul_assoc, ← mul_assoc (A^k), ← pow_add, ← pow_add, hn, mul_assoc, ← Complex.exp_add]
  congr 2
  linear_combination -2*w*hh

private lemma phase_eq (a : ℝ) (t u i l j m : ℕ) (r v h : ℂ)
    (hn : (i+l)+(j+m) = t+u) :
    2*w a v h*(((i+l:ℕ):ℂ)-t) +
      -(a:ℂ)*(((t:ℂ)-u)*(v+h) + ((t:ℂ)+u)*r) +
      (i:ℂ)*(r+(v+h)) + (j:ℂ)*(r+-(v+h)) = phase a t i l j m r v h := by
  have hu : (i:ℂ)+l+(j+m) = (t:ℂ)+u := by exact_mod_cast hn
  unfold phase drift tot diff ct w center
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination (-(a:ℂ)*(v+h)+a*r)*hu

theorem atom_eq (ha : Shape a ε ρ) (hp : Window ε ρ r v)
    (t u i l j m : ℕ) (hn : (i+l)+(j+m) = t+u) :
    let h := err a ε ρ r v
    atom a t u r v h i l j m =
      (((-1:ℝ)^(i+j) * word a i l * word a j m : ℝ) : ℂ) *
        cexp (phase a t i l j m r v h) := by
  let h := err a ε ρ r v
  obtain ⟨h₁,h₂⟩ := den_both ha hp
  have hr := ratio ha.bias.1 ha.bias.2 (root_spec (domain ha hp)).2
  change den a r (-(v+h)) = den a r (v+h) * cexp (2*w a v h) at hr
  dsimp only
  unfold atom coeff
  rw [balance hr t u (i+l) (j+m) hn, ← phase_eq a t u i l j m r v h hn]
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
  push_cast
  rw [pow_add (-1:ℂ)]
  have hA := clear_den h₁ i l
  have hB := clear_den h₂ j m
  change cword (point a r (v+h)) i l * den a r (v+h) ^ (i+l) =
      (-1:ℂ)^i * word a i l * cexp ((i:ℂ)*(r+(v+h))) at hA
  change cword (point a r (-(v+h))) j m * den a r (-(v+h)) ^ (j+m) =
      (-1:ℂ)^j * word a j m * cexp ((j:ℂ)*(r+-(v+h))) at hB
  let Z := cexp (2*w a v h*((i:ℂ)+l-t)) *
      cexp (-(a:ℂ)*(((t:ℂ)-u)*(v+h)+((t:ℂ)+u)*r))
  calc
    _ = Z * (cword (point a r (v+h)) i l * den a r (v+h) ^ (i+l)) *
        (cword (point a r (-(v+h))) j m * den a r (-(v+h)) ^ (j+m)) := by
          dsimp [Z, h]
          ring
    _ = _ := by
      rw [hA, hB]
      dsimp [Z, h]
      ring

def Good (a ρ : ℝ) (t i l j m : ℕ) : Prop :=
  ρ^3 * |drift a t i l j m| ≤ 1 ∧ ρ^5 * |tot a i l j m| ≤ 3 ∧
  ρ^7 * |diff a i l j m| ≤ 32

theorem phase_small (ha : Shape a ε ρ) (hp : Window ε ρ r v)
    {t i l j m : ℕ} (hg : Good a ρ t i l j m) :
    ‖phase a t i l j m r v (err a ε ρ r v)‖ ≤ 1/20 := by
  obtain ⟨hu,hv,hw⟩ := hg
  have he := ha.he
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h₁ := mul_le_mul_of_nonneg_right hp.hv (abs_nonneg (drift a t i l j m))
  have h₂ := mul_le_mul_of_nonneg_right hp.hr (abs_nonneg (tot a i l j m))
  have h₃ := mul_le_mul_of_nonneg_right (err_bound ha hp) (abs_nonneg (diff a i l j m))
  have he2 := pow_le_pow_left₀ he ha.he' 2
  linarith only [h₁,h₂,h₃,ha.he',he2,mul_le_mul_of_nonneg_left hu he,
    mul_le_mul_of_nonneg_left hv he, mul_le_mul_of_nonneg_left hw (sq_nonneg ε)]

theorem exp_pos {x : ℂ} (hx : ‖x‖ ≤ 1/20) : (9:ℝ)/10 ≤ (cexp x).re := by
  have he := Complex.norm_exp_sub_one_le (show ‖x‖ ≤ 1 by linarith)
  have hl := Complex.re_le_norm (1-cexp x)
  rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hl
  linarith

section Average

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [CompactSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R V : Ω → ℂ}

def packet (μ : Measure Ω) (a ε ρ : ℝ) (t u : ℕ) (R V : Ω → ℂ) : Table :=
  fun i l j m => ∫ x, (atom a t u (R x) (V x) (err a ε ρ (R x) (V x)) i l j m).re ∂μ

def signal (μ : Measure Ω) (a ε ρ : ℝ) (t i l j m : ℕ) (R V : Ω → ℂ) : ℝ :=
  ∫ x, (cexp (phase a t i l j m (R x) (V x) (err a ε ρ (R x) (V x)))).re ∂μ

theorem coherent (ha : Shape a ε ρ) (hp : ∀ x, Window ε ρ (R x) (V x))
    (hr : Continuous R) (hv : Continuous V) (t u n : ℕ) :
    Coherent n (packet μ a ε ρ t u R V) := by
  have hc : Continuous (fun x => err a ε ρ (R x) (V x)) :=
    continuous_root (fun x => domain ha (hp x)) hr hv
  let Z := fun x => V x + err a ε ρ (R x) (V x)
  have hz : Continuous Z := hv.add hc
  have hden : Continuous (fun x => den a (R x) (Z x)) := by unfold den; fun_prop
  have hden' : Continuous (fun x => den a (R x) (-Z x)) := by unfold den; fun_prop
  have hpt : Continuous (fun x => point a (R x) (Z x)) :=
    (continuous_const.mul (hr.add hz).cexp).div hden (fun x => (den_both ha (hp x)).1)
  have hpt' : Continuous (fun x => point a (R x) (-Z x)) :=
    (continuous_const.mul (hr.add hz.neg).cexp).div hden' (fun x => (den_both ha (hp x)).2)
  let f (i l j m : ℕ) (x : Ω) := (atom a t u (R x) (V x) (err a ε ρ (R x) (V x)) i l j m).re
  have hi (i l j m : ℕ) : Integrable (f i l j m) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    change Continuous (fun x => (coeff a t u (R x) (Z x) * cword (point a (R x) (Z x)) i l *
      cword (point a (R x) (-Z x)) j m).re)
    have cw {z : Ω → ℂ} (hz' : Continuous z) (k n : ℕ) :
        Continuous (fun x => cword (z x) k n) :=
      (hz'.pow _).mul ((continuous_const.sub hz').pow _)
    have cf : Continuous (fun x => coeff a t u (R x) (Z x)) := by
      unfold coeff
      apply ((hden.pow _).mul (hden'.pow _)).mul
      fun_prop
    exact Complex.continuous_re.comp ((cf.mul (cw hpt i l)).mul (cw hpt' j m))
  constructor
  · intro i l j m h₁ h₂
    change (∫ x, f i l j m x ∂μ) = (∫ x, f (i+1) l j m x ∂μ) + (∫ x, f i (l+1) j m x ∂μ)
    rw [← integral_add (hi _ _ _ _) (hi _ _ _ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (atom_coherent a t u (R x) (V x) (err a ε ρ (R x) (V x)) n).first i l j m h₁ h₂)
  · intro i l j m h₁ h₂
    change (∫ x, f i l j m x ∂μ) = (∫ x, f i l (j+1) m x ∂μ) + (∫ x, f i l j (m+1) x ∂μ)
    rw [← integral_add (hi _ _ _ _) (hi _ _ _ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (atom_coherent a t u (R x) (V x) (err a ε ρ (R x) (V x)) n).second i l j m h₁ h₂)

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsProbabilityMeasure μ] in
theorem packet_eq (ha : Shape a ε ρ) (hp : ∀ x, Window ε ρ (R x) (V x))
    {t u i l j m : ℕ} (hn : (i+l)+(j+m) = t+u) :
    packet μ a ε ρ t u R V i l j m =
      (-1:ℝ)^(i+j) * word a i l * word a j m * signal μ a ε ρ t i l j m R V := by
  unfold packet signal
  simp_rw [atom_eq ha (hp _) t u i l j m hn, Complex.re_ofReal_mul]
  exact integral_const_mul _ _

theorem signal_pos (ha : Shape a ε ρ) (hp : ∀ x, Window ε ρ (R x) (V x))
    (hr : Continuous R) (hv : Continuous V)
    {t i l j m : ℕ} (hg : Good a ρ t i l j m) :
    9/10 ≤ signal μ a ε ρ t i l j m R V := by
  have hc : Continuous (fun x => err a ε ρ (R x) (V x)) :=
    continuous_root (fun x => domain ha (hp x)) hr hv
  unfold signal
  have he : (9:ℝ)/10 = ∫ _ : Ω, (9:ℝ)/10 ∂μ := by simp
  rw [he]
  refine integral_mono (integrable_const _) ?_ (fun x => exp_pos (phase_small ha (hp x) hg))
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  unfold phase
  fun_prop

theorem packet_good (ha : Shape a ε ρ) (hp : ∀ x, Window ε ρ (R x) (V x))
    (hr : Continuous R) (hv : Continuous V) {t u i l j m : ℕ}
    (hn : (i+l)+(j+m) = t+u) (hg : Good a ρ t i l j m) :
    9/10 * (a^(i+j)*(1-a)^(l+m)) ≤ |packet μ a ε ρ t u R V i l j m| := by
  have ha₁ : 0 ≤ a := by linarith [ha.bias.1]
  have ha₂ : 0 ≤ 1-a := by linarith [ha.bias.2]
  rw [packet_eq μ ha hp hn, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, word, word, abs_of_nonneg (by positivity : 0 ≤ a^i * (1-a)^l),
    abs_of_nonneg (by positivity : 0 ≤ a^j * (1-a)^m), pow_add, pow_add]
  have h := (signal_pos μ ha hp hr hv hg).trans (le_abs_self _)
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ a^i*(1-a)^l*(a^j*(1-a)^m) by positivity) using 1
  ring
end Average

end PacketAnalytic
