import RareGraph
import RareSlope
import RareStripCost
import SwapRestore

/-! Off-tangent longitudinal cancellation and the resulting pair of
physical estimates for both charts. The physical swap preserves the signs of the two
transverse coordinates and the longitudinal phase. -/
noncomputable section
namespace RareGraph
open Real Longitudinal RareRoot RareCoords RareBend RareProfile
open CriticalGeometry (D)

theorem far : ∃ C : ℝ, 0 < C ∧ ∀ {a b x y S τ : ℝ}, Rates a b x y →
    0 < τ → τ ≤ 1 → 0 < S → ∀ sw X Y d,
    10000*A sw x y S τ X Y*S*r x y < |left sw X Y + 2*D x y*d| →
    ‖integral sw x y S τ X Y d‖ ≤
      C/(r x y*S^2)/(S*r x y*τ)/(A sw x y S τ X Y)^7 := by
  obtain ⟨K,hK,hm⟩ := RareProfile.uniform
  have hk := zero_lt_one.trans_le (costGe 1)
  refine ⟨((6:ℝ)/5-1/2)*cost 1*K,
    mul_pos (mul_pos (by norm_num) hk) hK,?_⟩
  intro a b x y S τ h ht ht' hS sw X Y d hz
  let l := left sw x y
  let m := right sw x y
  let R := τ*|left sw X Y+2*D x y*d|/2
  have hr := h.rpos
  have ha : 1 ≤ A sw x y S τ X Y := axisGe _ _
  have ha' := zero_lt_one.trans_le ha
  have hR : S*r x y*τ ≤ R := by
    unfold R
    linarith only [mul_lt_mul_of_pos_right hz ht,
      mul_le_mul_of_nonneg_right ha (show 0 ≤ S*r x y*τ by positivity),
      mul_pos (mul_pos hS hr) ht]
  have hR' := (show 0 < S*r x y*τ by positivity).trans_le hR
  have hφ (t) (hw : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      HasDerivAt (GraphPhase.phase τ l m X Y d) (GraphPhase.v τ l m X Y d t) t :=
    GraphPhase.phase' (trig ht ht' hw).1 (trig ht ht' hw).2
  have hv (t) (hw : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      HasDerivAt (GraphPhase.v τ l m X Y d) (GraphPhase.accel τ l m X Y t) t :=
    GraphPhase.v' (trig ht ht' hw).1 (trig ht ht' hw).2
  have hbig (t) (hw : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      R ≤ |GraphPhase.v τ l m X Y d t| :=
    (RareSlope.far h ht ht' hS hw sw X Y d hz).1
  have hv' : Jet false (1/2) (6/5) R 0 (fun t => (GraphPhase.accel τ l m X Y t : ℂ)) := by
    refine ⟨?_,?_,by simp⟩
    · have hc : ContinuousOn (GraphPhase.accel τ l m X Y) (Set.Icc (1/2) (6/5)) :=
        fun t hw => (accelCont (trig ht ht' hw).1 (trig ht ht' hw).2 X Y).continuousWithinAt
      exact Complex.continuous_ofReal.comp_continuousOn hc
    · intro t hw
      rw [Complex.norm_real,Real.norm_eq_abs]
      apply (RareSlope.accel h ht ht' hS hw sw X Y).trans
      change 5000*A sw x y S τ X Y*S*r x y*τ ≤ τ*|left sw X Y+2*D x y*d|/2
      linarith only [mul_lt_mul_of_pos_right hz ht]
  have hf := (hm h ht ht' hS sw X Y).1
  have hc : 0 ≤ K/(A sw x y S τ X Y)^7 := by positivity
  have hi := nonstationary (m:=1) (by norm_num : (1/2:ℝ) ≤ 6/5) hR' hc hφ hv hbig hv' hf
  rw [pow_one] at hi
  rw [integral,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(r x y*S^2))]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (1:ℝ)/(r x y*S^2))).trans
  have hl := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6/5-1/2) hk.le) hc
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hl
    (by positivity : 0 < S*r x y*τ) hR) (by positivity : 0 ≤ (1:ℝ)/(r x y*S^2))).trans
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

end RareGraph

namespace RareFar
open Real RareRoot RareCoords Localization
open CriticalGeometry (D E)

theorem left_twice (sw : Bool) (X Y : ℝ) :
    left sw (left sw X Y) (right sw X Y) = X := by cases sw <;> rfl

theorem right_twice (sw : Bool) (X Y : ℝ) :
    right sw (left sw X Y) (right sw X Y) = Y := by cases sw <;> rfl

theorem axis_eq (sw : Bool) (x y S τ : ℝ) (h : 0 < S) (hr : 0 < r x y) (ht : 0 < τ)
    (q : Point) :
    RareProfile.A sw x y S τ (left sw (Centered.X q) (Centered.Y q))
      (right sw (Centered.X q) (Centered.Y q)) = RareStripCost.A x y S τ q := by
  rw [RareProfile.A,Longitudinal.axis,RareBend.ω,RareBend.η,left_twice,right_twice,
      abs_div,abs_div,abs_of_pos h,abs_of_pos (show 0 < S*r x y*τ by positivity)]
  rfl

/-- Exchanging the angles with their parity shifts exchanges the two
transverse dual coordinates, preserving the longitudinal coordinate. -/
theorem dual_eq (sw : Bool) (q : Point) :
    let z := if sw then SwapRestore.dual q else q
    Centered.X z = left sw (Centered.X q) (Centered.Y q) ∧
    Centered.Y z = right sw (Centered.X q) (Centered.Y q) ∧
    Centered.d z = Centered.d q := by
  cases sw
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨SwapRestore.dual_X q,SwapRestore.dual_Y q,SwapRestore.dual_d q⟩

theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ {a b x y S τ : ℝ}, Rates a b x y →
    0 < τ → τ ≤ 1 → 0 < S → ∀ sw : Bool,
    RareStripCost.Profile a x y S τ C (fun q =>
      RareGraph.integral sw x y S τ (left sw (Centered.X q) (Centered.Y q))
        (right sw (Centered.X q) (Centered.Y q)) (Centered.d q)) := by
  obtain ⟨C,hC,h₁⟩ := RareGraph.near
  obtain ⟨L,hL,h₂⟩ := RareGraph.far
  refine ⟨max C L,hC.trans_le (le_max_left _ _),?_⟩
  intro a b x y S τ h ht ht' hS sw
  have hr := h.rpos
  have ha := h.a0
  have hQ : 0 < 1+RareGain.Q a S τ := by unfold RareGain.Q; positivity
  constructor
  · intro q
    have hi := h₁ h ht ht' hS sw (left sw (Centered.X q) (Centered.Y q))
      (right sw (Centered.X q) (Centered.Y q)) (Centered.d q)
    rw [axis_eq sw x y S τ hS hr ht q] at hi
    have hA := zero_lt_one.trans_le (RareStripCost.one x y S τ q)
    apply hi.trans
    change C/(r x y*S^2)/√(1+RareGain.Q a S τ)/(RareStripCost.A x y S τ q)^7 ≤
      max C L/(r x y*S^2)/√(1+RareGain.Q a S τ)/(RareStripCost.A x y S τ q)^7
    gcongr
    exact le_max_left _ _
  · intro q hz
    have hi := h₂ h ht ht' hS sw (left sw (Centered.X q) (Centered.Y q))
      (right sw (Centered.X q) (Centered.Y q)) (Centered.d q)
    rw [axis_eq sw x y S τ hS hr ht q,left_twice] at hi
    have hA := zero_lt_one.trans_le (RareStripCost.one x y S τ q)
    apply (hi hz).trans
    gcongr
    exact le_max_right _ _

theorem dual_bound : ∃ C : ℝ, 0 < C ∧ ∀ {a b x y S τ : ℝ}, Rates a b x y →
    0 < τ → τ ≤ 1 → 0 < S → ∀ sw : Bool,
    RareStripCost.Profile a x y S τ C (fun q =>
      let z := if sw then SwapRestore.dual q else q
      RareGraph.integral sw x y S τ (Centered.X z) (Centered.Y z) (Centered.d z)) := by
  obtain ⟨C,hC,hp⟩ := bound
  refine ⟨C,hC,?_⟩
  intro a b x y S τ h ht ht' hS sw
  convert hp h ht ht' hS sw using 1
  funext q
  obtain ⟨h₁,h₂,h₃⟩ := dual_eq sw q
  dsimp only
  rw [h₁,h₂,h₃]

open Finset Oscillatory IntegerCounts

/-- A source estimate for the actual rare-rate graph integral. -/
theorem source : ∃ C : ℝ, 0 < C ∧ ∀ {N K F : ℕ} {a b x y S H τ : ℝ} {G : Finset Cell},
    Rates a b x y → 1 ≤ S → S ≤ H → 0 < τ → τ ≤ 1 → Scale a τ S → 1 ≤ a^5*S^2 →
    LocalMass.Cube N K F 2 H a b G → ∀ (sw : Bool) (tree : Tape.Tree) (z : Point),
    (∑ i ∈ G, fraction tree N i * ‖RareGraph.integral sw x y S τ
      (left sw (Centered.X (embed i-z)) (Centered.Y (embed i-z)))
      (right sw (Centered.X (embed i-z)) (Centered.Y (embed i-z))) (Centered.d (embed i-z))‖)
       ≤ C*(H/S)^2/S^((1:ℝ)/3) := by
  obtain ⟨C,hC,hp⟩ := bound
  refine ⟨RareStripCost.costC*C,mul_pos RareStripCost.costC_pos hC,?_⟩
  intro N K F a b x y S H τ G h hS hH ht ht' hs ha hc sw tree z
  exact RareStripCost.of_scale h hS hH ht hs ha hC
    (hp h ht ht' (zero_lt_one.trans_le hS) sw) hc tree z

end RareFar

