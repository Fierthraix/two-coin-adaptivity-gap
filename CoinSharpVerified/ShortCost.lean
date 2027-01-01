import ShortArc
import NoncriticalTorus
import Sectors
import Charges

noncomputable section
namespace ShortCost
open Real Oscillatory ShortArc RateBand Noncritical Finset Reconstruction
open MeasureTheory Localization IntegerCounts Charges

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def mult (p : Param) (S : ℝ) (sw : Bool) : Torus → ℂ :=
  if sw then NoncriticalTorus.mult p S ∘ SwapRestore.swap else NoncriticalTorus.mult p S

variable {p : Param} {S H a b : ℝ} {sw : Bool} {N K F : ℕ} {G : Finset Cell}

theorem int (h : Frame p S H a b sw) (hs : MatchedRoot.Scale (τ p) S) :
    Integrable (mult p S sw) := by
  have hi := NoncriticalTorus.integrable h.good h.hτ h.hS hs
  unfold mult
  split
  · exact SwapRestore.swap_transport.mp.integrable_comp_of_integrable hi
  · exact hi

theorem real (h : Frame p S H a b sw) :
    Sectors.IsReal (mult p S sw) := by
  have hr := NoncriticalTorus.multReal h.good h.hτ h.hS
  unfold mult
  split
  · exact fun s => hr (SwapRestore.swap s)
  · exact hr

/-- Uniform cost at a single source, incorporating the full exponential
and the sheared physical coordinates. -/
theorem source :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Param} {S H a b : ℝ} {sw : Bool} {N K F : ℕ}
      {G : Finset Cell}, Frame p S H a b sw → MatchedRoot.Scale (τ p) S →
      LocalMass.Cube N K F 2 H a b G → ∀ (tree : Tape.Tree) (z : Point),
      (∑ u ∈ G, fraction tree N u * ‖kernel centered (mult p S sw) (embed u-z)‖) ≤
        C * (H/S)^2 / S^((1:ℝ)/3) := by
  obtain ⟨C,hC,hk⟩ := NoncriticalTorus.bound
  refine ⟨2239488*C,by positivity,?_⟩
  intro p S H a b sw N K F G h hs hc tree z
  have hK := hk p h.good h.hτ S h.hS hs
  have ht := h.hτ
  have hS := h.hS
  have hh := hS.trans_le h.hH
  have hQ : 0 ≤ Q p S := by unfold Q; positivity
  let A := C/S^2/√(1+Q p S)
  have hn : 0 ≤ A := by unfold A; positivity
  have hz (u : Cell) : ‖kernel centered (mult p S sw) (embed u-z)‖ ≤
      A / (Frame.radius p S sw (hor sw z) (ver sw z) u)^7 := by
    obtain ⟨hx,hy,_⟩ := axes sw u z
    rw [Frame.radius,←hx,←hy]
    unfold mult
    cases sw
    · exact hK _
    · have hi := NoncriticalTorus.integrable h.good h.hτ h.hS hs
      have hw := hK (SwapRestore.dual (embed u-z))
      rw [SwapRestore.dual_X,SwapRestore.dual_Y] at hw
      rw [ite_eq_left rfl,SwapRestore.swap_transport.kernel hi]
      exact hw
  apply le_trans _ ((mul_le_mul_of_nonneg_left (h.tail hc tree (hor sw z) (ver sw z)) hn).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro u _
    exact (mul_le_mul_of_nonneg_left (hz u) (fractionNonneg _ _ _)).trans (le_of_eq (by ring))
  · apply le_trans (b:=2239488*C*(H/S)^2 * (τ p / √(1+Q p S)))
    · exact le_of_eq (by unfold A; ring)
    exact (mul_le_mul_of_nonneg_left h.gain (by positivity :
      0 ≤ 2239488*C*(H/S)^2)).trans (le_of_eq (by ring))

end ShortCost
