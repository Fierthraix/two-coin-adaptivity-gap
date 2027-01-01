import RareTransform
import RareSectorLift

/-! Both transformed integrals are actual Fourier coefficients of the
gated multipliers, with the same absolute normalization. -/
noncomputable section
namespace RareLift
open Real MeasureTheory RareCoords RareRoot RareTransform Reconstruction Localization
open AngularCount (tau)
open SwapRestore (swap_transport dual_X dual_Y dual_d)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {a b x y S τ : ℝ}

theorem shift (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1) (sw : Bool) :
    RareSector.Shift (d sw x y τ) ∧ ContinuousOn (d sw x y τ) Parameters.window := by
  have hp := good h ht hu sw
  refine ⟨fun _ hw => RareProfile.shiftNorm hp hw,?_⟩
  intro t hw
  obtain ⟨hs,ht',_⟩ := RareDirection.smooth hp hw
  let g := fun z : ℝ => (encode sw x y τ,z)
  have hg : ContinuousAt g t := continuousAt_const.prodMk_nhds continuousAt_id
  have h₁ : ContinuousAt (RareDirection.e₁ (encode sw x y τ)) t :=
    hs.continuousAt.comp hg
  have h₂ : ContinuousAt (RareDirection.e₂ (encode sw x y τ)) t :=
    ht'.continuousAt.comp hg
  unfold d RareProfile.shift
  apply ContinuousAt.continuousWithinAt
  fun_prop

def shifts (sw : Bool) (x y : ℝ) (j : ℕ) := d sw x y (tau j)

theorem family (h : Rates a b x y) (sw : Bool) (n : ℕ) :
    RareSector.Family n (shifts sw x y) :=
  fun j _ => shift h (SmoothPartition.tau_pos j) (SmoothPartition.tau_le_one j) sw

theorem base_norm (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (sw : Bool) (q : Point) :
    ‖kernel centered (RareSector.base sw x y S τ (d sw x y τ)) q‖ =
      ((2*π)^3)⁻¹ * ‖RareGraph.integral sw x y S τ (Centered.X q) (Centered.Y q)
        (Centered.d q)‖ := by
  have hS := hs.pos h.a0 ht
  obtain ⟨hd,hc⟩ := shift h ht hu sw
  have hl := (RareSector.inside sw h ht hu hs hd).lifted
  have hi := RareSector.integrable sw h ht hu hs hd hc
  rw [patch ht hS] at hi
  change Centered.Lift _ (RareSector.base sw x y S τ (d sw x y τ))
    (RareSector.physical sw x y S τ (d sw x y τ)) at hl
  rw [patch ht hS] at hl
  rw [Centered.torus_norm ht hS zero_lt_one (by norm_num) hl hi]
  simp_rw [surfPlane h ht hu hS]
  congr 2
  unfold Longitudinal.kernel RareGraph.integral
  simp only [mul_left_comm (Complex.exp _) (↑((r x y)⁻¹):ℂ)]
  rw [intervalIntegral.integral_const_mul,←mul_assoc]
  congr 1
  rw [←Complex.ofReal_mul]
  congr 1
  ring

theorem norm (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (sw : Bool) (q : Point) :
    ‖kernel centered (RareSector.mult sw x y S τ (d sw x y τ)) q‖ =
      ((2*π)^3)⁻¹ * ‖RareGraph.integral sw x y S τ
        (left sw (Centered.X q) (Centered.Y q)) (right sw (Centered.X q) (Centered.Y q))
        (Centered.d q)‖ := by
  cases sw
  · exact base_norm h ht hu hs false q
  · obtain ⟨hd,hc⟩ := shift h ht hu true
    simp only [RareSector.mult,ite_true]
    rw [swap_transport.kernel
      (RareSector.base_integrable true h ht hu hs hd hc),base_norm h ht hu hs,
      dual_X,dual_Y,dual_d]
    rfl

end RareLift
