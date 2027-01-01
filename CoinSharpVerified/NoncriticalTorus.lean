import Noncritical
import ParityPatch

/-!
Torus realization of the noncritical regular graph on the first sector,
with the smooth longitudinal gate. No a priori measurability or support
hypotheses on the torus multiplier are needed.
-/
noncomputable section
namespace NoncriticalTorus
open Noncritical Real CriticalGeometry MeasureTheory
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {p : Param} {S t T w z : ℝ}

def raw (p : Param) (S t r l : ℝ) : ℝ :=
  MatchedRoot.shifted (shift p t) (frame p S r l)

def physical (p : Param) (S : ℝ) :=
  Centered.patch (τ p) (x p) (y p) (1/S) (1/2) (6/5) (ambientProfile p)

def mult (p : Param) (S : ℝ) := RadialIntegral.lift (physical p S)

theorem toWindow (h : SectorGate.cut (τ p) t ≠ 0) : t ∈ Parameters.window := by
  obtain ⟨hl,hr⟩ := SectorGate.cut_support h
  exact ⟨by linarith,by linarith⟩

theorem regular (hp : p ∈ box) (hτ : 0 < τ p) (ht : t ∈ Parameters.window) :
    MatchedRoot.Regular (τ p) (x p) (y p) (sin (τ p*t)) (cos (τ p*t)) := by
  obtain ⟨hx,hy,_,hu⟩ := rates hp
  obtain ⟨hs,hs',hc⟩ := Parameters.trig hu ht
  exact ⟨hτ,hu.2,hs,hs',hc,cos_sq_add_sin_sq _,hx.1,hx.2,hy.1,hy.2⟩

theorem support (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (hs : MatchedRoot.Scale (τ p) S) (ht : t ∈ Parameters.window)
    (r l : ℝ) (hn : raw p S t r l ≠ 0) : |r| ≤ 1/2 ∧ |l| ≤ 1/2 := by
  have h := shearedTest hp (regular hp hτ ht) hS hs (Or.inr (shiftNorm hp ht))
  obtain ⟨hr,hl⟩ := h.supp r l hn
  constructor <;> linarith only [hr,hl,(rates hp).2.2.2.2]

theorem physicalEq (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S) (q : Centered.Angles) :
    physical p S q =
      ↑(SectorGate.cut (τ p) (q 0/τ p) * raw p S (q 0/τ p)
        (q 1-GraphPhase.w (τ p) (x p) (q 0/τ p))
        (q 2-GraphPhase.z (τ p) (y p) (q 0/τ p))) := by
  unfold physical Centered.patch
  by_cases h : q 0 ∈ Set.Ioc (τ p*(1/2)) (τ p*(6/5))
  · rw [Set.indicator_of_mem h,Centered.ambient]
    have h₁ (r : ℝ) : r/(1/S) = S*r := by field_simp
    have h₂ (r : ℝ) : r/(1/S/τ p) = S*τ p*r := by field_simp
    rw [h₁,h₂,ambientEq hp hτ hS]
    rfl
  · rw [Set.indicator_of_notMem h]
    have hz : SectorGate.cut (τ p) (q 0/τ p) = 0 := by
      by_contra he
      obtain ⟨hl,hr⟩ := SectorGate.cut_support he
      rw [le_div_iff₀ hτ] at hl
      rw [div_le_iff₀ hτ] at hr
      exact h ⟨by linarith,by linarith⟩
    simp [hz]

theorem inside (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (hs : MatchedRoot.Scale (τ p) S) : RadialIntegral.Inside (physical p S) := by
  intro q hq i
  rw [physicalEq hp hτ hS] at hq
  have hn : SectorGate.cut (τ p) (q 0/τ p) ≠ 0 := fun he => hq (by rw [he,zero_mul]; simp)
  have ht := toWindow hn
  obtain ⟨hr,hl⟩ := support hp hτ hS hs ht (q 1-GraphPhase.w (τ p) (x p) (q 0/τ p))
    (q 2-GraphPhase.z (τ p) (y p) (q 0/τ p)) (fun he => hq (by rw [he,mul_zero]; simp))
  have aux {a b : ℝ} (ha : |a-b| ≤ 1/2) (hb : |b| ≤ π/2) : |a| < π := by
    have h := abs_add_le (a-b) b
    rw [sub_add_cancel] at h
    linarith only [ha,hb,h,pi_gt_three]
  fin_cases i
  · change |q 0| < π
    obtain ⟨ha,hb⟩ := ht
    rw [le_div_iff₀ hτ] at ha
    rw [div_le_iff₀ hτ] at hb
    rw [abs_lt]
    constructor <;> linarith only [ha,hb,hτ,(rates hp).2.2.2.2,pi_gt_three]
  · exact aux hr (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩)
  · apply aux hl
    rw [GraphPhase.z,abs_neg]
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩

open scoped ContDiff
theorem radialContinuous : Continuous MatchedRoot.radial := by
  have h := SmoothPartition.disk_comp (Complex.reCLM.contDiff : ContDiff ℝ ∞ Complex.re)
    (Complex.imCLM.contDiff : ContDiff ℝ ∞ Complex.im)
  exact h.continuous

open Filter Topology

private theorem shiftContinuous {A : Type*} [TopologicalSpace A] {q : A}
    {d u : A → ℂ} (hd : ContinuousAt d q) (hu : ContinuousAt u q) (hn : d q ≠ 0) :
    ContinuousAt (fun a => MatchedRoot.shifted (d a) (u a)) q := by
  have hr := radialContinuous.continuousAt.comp hu
  have hs := radialContinuous.continuousAt.comp (hu.add hd)
  have ht := radialContinuous.continuousAt.comp (hu.sub hd)
  apply (hr.sub ((hs.add ht).div_const 2)).congr_of_eventuallyEq
  filter_upwards [hd.eventually_ne hn] with a ha
  rw [MatchedRoot.shifted,ite_eq_right ha]
  rfl

theorem physicalContinuous (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S) :
    Continuous (physical p S) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let θ := fun q : Centered.Angles => q 0/τ p
  have ha : Continuous θ := (continuous_apply 0).div_const _
  by_cases hu : θ u ∈ Parameters.window
  · have hs := (positive hp hu).1
    have hs' : 0 < sin (τ p * θ u) := by rw [← SymbolFamily.times_S]; exact mul_pos hτ hs
    have hw := (GraphPhase.w' (l := x p) (show 0 < cos (τ p*θ u) from
      (positive hp hu).2)).continuousAt
    have hz := (GraphPhase.z' (μ := y p) hs').continuousAt
    let r (q : Centered.Angles) := q 1 - GraphPhase.w (τ p) (x p) (θ q)
    let l (q : Centered.Angles) := q 2 - GraphPhase.z (τ p) (y p) (θ q)
    have hr : ContinuousAt r u := (continuous_apply 1).continuousAt.sub (hw.comp (f:=θ) ha.continuousAt)
    have hl : ContinuousAt l u := (continuous_apply 2).continuousAt.sub (hz.comp (f:=θ) ha.continuousAt)
    have hf : ContinuousAt (fun q => frame p S (r q) (l q)) u := by
      unfold frame
      fun_prop
    have hi : ContinuousAt (fun q => (p,θ q)) u := continuousAt_const.prodMk ha.continuousAt
    have h₁ : ContinuousAt (fun q => e₁ p (θ q)) u := (smooth hp hu).1.continuousAt.comp (f:=fun q => (p,θ q)) hi
    have h₂ : ContinuousAt (fun q => e₂ p (θ q)) u := (smooth hp hu).2.1.continuousAt.comp (f:=fun q => (p,θ q)) hi
    have hd : ContinuousAt (fun q => shift p (θ q)) u := by
      unfold shift
      fun_prop
    have hn : shift p (θ u) ≠ 0 := norm_pos_iff.mp (by rw [shiftNorm hp hu]; norm_num)
    have hc : ContinuousAt (fun q => SectorGate.cut (τ p) (θ q)) u :=
      SectorGate.cut_smooth.continuous.continuousAt.comp (f:=fun q => (τ p,θ q))
        (continuousAt_const.prodMk ha.continuousAt)
    rw [show physical p S = fun q => ↑(SectorGate.cut (τ p) (θ q) *
      raw p S (θ q) (r q) (l q)) from funext (physicalEq hp hτ hS)]
    have hh := hc.mul (shiftContinuous hd hf hn)
    exact Complex.continuous_ofReal.continuousAt.comp (f:=fun q => SectorGate.cut (τ p) (θ q) * raw p S (θ q) (r q) (l q)) hh
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  have he : Parameters.windowᶜ ∈ nhds (θ u) := isClosed_Icc.isOpen_compl.mem_nhds hu
  filter_upwards [ha.continuousAt (x := u) he] with q hq
  have hz : SectorGate.cut (τ p) (q 0/τ p) = 0 := not_ne_iff.mp (fun hh => hq (toWindow hh))
  rw [physicalEq hp hτ hS,hz,zero_mul,Complex.ofReal_zero]

theorem integrable (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (hs : MatchedRoot.Scale (τ p) S) : Integrable (mult p S) :=
  (inside hp hτ hS hs).integrable (physicalContinuous hp hτ hS)

theorem bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ box, 0 < τ p → ∀ S : ℝ, 0 < S →
      MatchedRoot.Scale (τ p) S →
      ∀ q : Localization.Point,
        ‖Reconstruction.kernel Reconstruction.centered (mult p S) q‖ ≤
          C/S^2/√(1+Q p S)/(width p S (Centered.X q) (Centered.Y q))^7 := by
  obtain ⟨C,hC,h⟩ := torusBound
  refine ⟨C,hC,?_⟩
  intro p hp hτ S hS hs
  have hi := inside hp hτ hS hs
  exact h p hp hτ S hS _ _ hi.lifted
    ((physicalContinuous hp hτ hS).integrable_of_hasCompactSupport hi.compact)

theorem multReal (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (q : Reconstruction.Torus) : conj (mult p S q) = mult p S q := by
  rw [mult,RadialIntegral.lift,physicalEq hp hτ hS,Complex.conj_ofReal]

theorem rawBound (p : Param) (S t r l : ℝ) : |raw p S t r l| ≤ 1 := by
  have h (u : ℂ) : 0 ≤ MatchedRoot.radial u ∧ MatchedRoot.radial u ≤ 1 :=
    SmoothPartition.disk_bounds _ _
  let d := shift p t
  let u := frame p S r l
  change |MatchedRoot.shifted d u| ≤ 1
  rw [MatchedRoot.shifted,abs_le]
  split
  · constructor <;> linarith only [h u]
  · constructor <;> linarith only [h u,h (u+d),h (u-d)]

theorem multBound (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (q : Reconstruction.Torus) : ‖mult p S q‖ ≤ 1 := by
  rw [mult,RadialIntegral.lift,physicalEq hp hτ hS,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (SectorGate.cut_bounds _ _).1]
  exact (mul_le_of_le_one_right (SectorGate.cut_bounds _ _).1 (rawBound _ _ _ _ _)).trans
    (SectorGate.cut_bounds _ _).2

theorem angle (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S) (hT : T ∈ Set.Ioc (-π) π)
    (w z : ℝ) :
    mult p S (Centered.angle T w z) =
      ↑(SectorGate.cut (τ p) (T/τ p) * raw p S (T/τ p)
        (ParityPatch.wrap w - w₀ (x p) (sin T) (cos T))
        (ParityPatch.wrap z - z₀ (y p) (sin T) (cos T))) := by
  rw [mult,RadialIntegral.lift,physicalEq hp hτ hS,ParityPatch.radians_angle]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,ParityPatch.wrap_eq hT,
    GraphPhase.w,GraphPhase.z,mul_div_cancel₀ _ hτ.ne',w₀,z₀]
  rfl

theorem four (hp : p ∈ box) (hτ : 0 < τ p) (hS : 0 < S)
    (hs : MatchedRoot.Scale (τ p) S)
    (hT : T ∈ Set.Ioc (-π) π) (hw : |w| ≤ 3*π/2) (hz : |z| ≤ 3*π/2) :
    SwapRestore.four (mult p S) (Centered.angle T w z) =
      ↑(SectorGate.cut (τ p) (T/τ p) *
        MatchedRoot.patch (x p) (y p) (sin T) (cos T) w z (raw p S (T/τ p))) := by
  by_cases ht : T/τ p ∈ Parameters.window
  · exact ParityPatch.four_eq_patch _ _ _ _ _ _ hw hz
      (support hp hτ hS hs ht) (angle hp hτ hS hT)
  have hh : SectorGate.cut (τ p) (T/τ p) = 0 := not_ne_iff.mp (fun he => ht (toWindow he))
  have he := ParityPatch.four_eq_patch (mult p S) T (x p) (y p) 0 (fun _ _ => 0) hw hz
    (by simp) (fun a b => by rw [angle hp hτ hS hT,hh]; simp)
  rw [he,hh,zero_mul,zero_mul]

theorem first {l μ q H : ℝ} {N : ℕ} (hl : l ∈ Set.Icc (0:ℝ) (9/10))
    (hm : μ ∈ Set.Icc (0:ℝ) (9/10)) (hq : 0 < q) (hu : q < μ)
    (hS : 0 < S) (hs : MatchedRoot.Scale q S)
    (hT : T ∈ Set.Ioc (-π) π) (hw : |w| ≤ 3*π/2) (hz : |z| ≤ 3*π/2) :
    SwapRestore.four (mult (l,μ,q/μ) S) (Centered.angle T w z) =
      ↑(SectorGate.cut q (T/q) *
        MatchedRoot.patch l μ (sin T) (cos T) w z (branch l μ T q S H N)) := by
  obtain ⟨hp,ht⟩ := encode hl hm hq hu.le
  have he := four hp (by rwa [ht]) hS (by rwa [ht]) hT hw hz
  rw [ht] at he
  rw [branch,ite_eq_right (not_le.mpr hu)]
  exact he

end NoncriticalTorus
