import RareSector

/-! Continuity, support, Haar integrability, and the kernel cost
of a complete pair of rare-rate regular chart families. -/
noncomputable section
namespace RareSector
open MeasureTheory Filter Topology Reconstruction Real Finset RadialIntegral
open Localization Oscillatory IntegerCounts
open AngularCount (tau)
open SmoothPartition (tau_pos tau_le_one)
open RareRoot (Rates Scale)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {a b x y S τ t u v : ℝ} {d e : ℝ → ℂ}
  {n j : ℕ} {f g : ℕ → ℝ → ℂ}

theorem inside (sw : Bool) (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) : Inside (physical sw x y S τ d) := by
  intro q hq i
  have hn : SectorGate.cut τ (q 0/τ) ≠ 0 :=
    fun he => hq (by rw [physical,he,zero_mul,Complex.ofReal_zero])
  have hw := window hn
  obtain ⟨hr,hl⟩ := support sw h ht hu hs hd hw (q 1-GraphPhase.w τ (axis sw x y) (q 0/τ))
    (q 2-GraphPhase.z τ (axis sw y x) (q 0/τ))
    (fun he => hq (by rw [physical,he,mul_zero,Complex.ofReal_zero]))
  have aux {p r : ℝ} (ha : |p-r| ≤ 1/2) (hb : |r| ≤ π/2) : |p| < π := by
    have h₀ := abs_add_le (p-r) r
    rw [sub_add_cancel] at h₀
    linarith only [ha,hb,h₀,pi_gt_three]
  fin_cases i
  · change |q 0| < π
    obtain ⟨ha,hb⟩ := hw
    rw [le_div_iff₀ ht] at ha
    rw [div_le_iff₀ ht] at hb
    rw [abs_lt]
    constructor <;> linarith only [ha,hb,ht,hu,pi_gt_three]
  · exact aux hr (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩)
  · apply aux hl
    rw [GraphPhase.z,abs_neg]
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩

open scoped ContDiff
private theorem radialContinuous : Continuous MatchedRoot.radial := by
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

theorem physicalContinuous (sw : Bool) (ht : 0 < τ) (hu : τ ≤ 1)
    (hd : Shift d) (hc : ContinuousOn d Parameters.window) :
    Continuous (physical sw x y S τ d) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let θ := fun q : Centered.Angles => q 0/τ
  have ha : Continuous θ := (continuous_apply 0).div_const _
  by_cases hw : θ u ∈ Set.Ioo (1/2:ℝ) (6/5)
  · have hw' : θ u ∈ Parameters.window := ⟨hw.1.le,hw.2.le⟩
    have hs := arc ht hu hw'
    have hw₀ := (GraphPhase.w' (l:=axis sw x y) hs.cp).continuousAt
    have hz₀ := (GraphPhase.z' (μ:=axis sw y x) hs.sp).continuousAt
    let r := fun q : Centered.Angles => q 1-GraphPhase.w τ (axis sw x y) (θ q)
    let l := fun q : Centered.Angles => q 2-GraphPhase.z τ (axis sw y x) (θ q)
    have hr : ContinuousAt r u := (continuous_apply 1).continuousAt.sub (hw₀.comp (f:=θ) ha.continuousAt)
    have hl : ContinuousAt l u := (continuous_apply 2).continuousAt.sub (hz₀.comp (f:=θ) ha.continuousAt)
    have hf : ContinuousAt (fun q => RareRoot.frame x y S τ (axis sw (r q) (l q))
      (axis sw (l q) (r q))) u := by
      cases sw <;> unfold RareRoot.frame axis <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        fun_prop
    have hi : ContinuousAt (fun q => d (θ q)) u :=
      (hc.continuousAt (Icc_mem_nhds hw.1 hw.2)).comp (f:=θ) ha.continuousAt
    have hn : d (θ u) ≠ 0 := norm_pos_iff.mp (by rw [hd _ hw']; norm_num)
    have hg : ContinuousAt (fun q => SectorGate.cut τ (θ q)) u :=
      SectorGate.cut_smooth.continuous.continuousAt.comp (f:=fun q => (τ,θ q))
        (continuousAt_const.prodMk ha.continuousAt)
    exact Complex.continuous_ofReal.continuousAt.comp (hg.mul (shiftContinuous hi hf hn))
  · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    have hn : θ u ∉ Set.Icc (21/40:ℝ) (23/20) := fun he =>
      hw ⟨by linarith only [he.1],by linarith only [he.2]⟩
    have he : (Set.Icc (21/40:ℝ) (23/20))ᶜ ∈ nhds (θ u) := isClosed_Icc.isOpen_compl.mem_nhds hn
    filter_upwards [ha.continuousAt (x:=u) he] with q hq
    have hz : SectorGate.cut τ (q 0/τ) = 0 :=
      not_ne_iff.mp (fun hh => hq (SectorGate.cut_support hh))
    rw [physical,hz,zero_mul,Complex.ofReal_zero]

theorem integrable (sw : Bool) (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) (hc : ContinuousOn d Parameters.window) :
    Integrable (physical sw x y S τ d) :=
  (physicalContinuous sw ht hu hd hc).integrable_of_hasCompactSupport
    (inside sw h ht hu hs hd).compact

theorem base_integrable (sw : Bool) (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) (hc : ContinuousOn d Parameters.window) :
    Integrable (base sw x y S τ d) :=
  (inside sw h ht hu hs hd).integrable (physicalContinuous sw ht hu hd hc)

theorem mult_integrable (sw : Bool) (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) (hc : ContinuousOn d Parameters.window) :
    Integrable (mult sw x y S τ d) := by
  have hi := base_integrable sw h ht hu hs hd hc
  unfold mult
  split
  · exact SwapRestore.swap_transport.mp.integrable_comp_of_integrable hi
  · exact hi

theorem real (sw : Bool) (x y S τ : ℝ) (d : ℝ → ℂ) : Sectors.IsReal (mult sw x y S τ d) := by
  have hr : Sectors.IsReal (base sw x y S τ d) := by
    intro s
    rw [base,lift,physical,Complex.conj_ofReal]
  unfold mult
  split
  · exact hr.comp _
  · exact hr

def Family (n : ℕ) (f : ℕ → ℝ → ℂ) : Prop :=
  ∀ j < n, Shift (f j) ∧ ContinuousOn (f j) Parameters.window

theorem Family.shift (hf : Family n f) (j : ℕ) (hj : j < n) :
    Shift (f j) := (hf _ hj).1

theorem Family.integrable (hf : Family n f) (sw : Bool)
    (h : Rates a b x y) (hs : Scale a (tau n) S) (hj : j < n) :
    Integrable (mult sw x y S (tau j) (f j)) :=
  mult_integrable sw h (tau_pos _) (tau_le_one _) (scaleAt hs h.a0 hj.le)
    (hf _ hj).1 (hf _ hj).2

theorem branch_integrable (sw : Bool) (h : Rates a b x y)
    (hs : Scale a (tau n) S) (hf : Family n f) :
    Integrable (branch sw x y S n f) :=
  SectorCover.regular_integrable fun _ hj => hf.integrable sw h hs (mem_range.mp hj)

theorem regular_integrable (h : Rates a b x y) (hs : Scale a (tau n) S)
    (hf : Family n f) (hg : Family n g) : Integrable (regular x y S n f g) :=
  (branch_integrable false h hs hf).add (branch_integrable true h hs hg)

end RareSector
