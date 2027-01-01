import RareFar
import RareLift
import RareSectorCost
import RareAssembly

/-! Every required estimate for the intermediate empirical-rate strip. -/
noncomputable section
namespace RareCertificate
open Real MeasureTheory RareLift RareRoot RareTransform Reconstruction Localization
open IntegerCounts Oscillatory Finset RareAggregate
open AngularCount (tau)
open SmoothPartition (tau_pos tau_le_one)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem single :
    ∃ C : ℝ, 0 < C ∧ ∀ {N K F : ℕ} {a b x y S H τ : ℝ} {G : Finset Cell},
    Rates a b x y → 1 ≤ S → S ≤ H → 0 < τ → τ ≤ 1 → Scale a τ S → 1 ≤ a^5*S^2 →
    LocalMass.Cube N K F 2 H a b G → ∀ (sw : Bool) (tree : Tape.Tree) (z : Point),
    RareSector.policy N tree G z (RareSector.mult sw x y S τ (d sw x y τ)) ≤
      C*(H/S)^2/S^((1:ℝ)/3) := by
  obtain ⟨C,hC,h⟩ := RareFar.source
  refine ⟨((2*π)^3)⁻¹*C,by positivity,?_⟩
  intro N K F a b x y S H τ G hr hS hH ht hu hs ha hc sw tree z
  have hi := h hr hS hH ht hu hs ha hc sw tree z
  unfold RareSector.policy
  simp_rw [RareLift.norm hr ht hu hs,mul_left_comm (fraction tree N _) (((2*π)^3)⁻¹)]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((2*π)^3)⁻¹)).trans_eq
  ring

theorem available : ∃ C : ℝ, 0 < C ∧ Available C := by
  obtain ⟨C,hC,h⟩ := single
  refine ⟨64*C,by positivity,?_⟩
  intro a b x y S H n hr hS hH ha _ hh hs
  have hS' := zero_lt_one.trans_le hS
  have hn : 1 ≤ n := SectorComplete.turns hh
  have hf := family hr false n
  have hg := family hr true n
  refine ⟨RareSector.regular x y S n (shifts false x y) (shifts true x y),
    RareSector.regular_integrable hr hs hf hg,?_,?_,?_⟩
  · intro s
    apply (norm_add_le _ _).trans
    exact (add_le_add le_rfl (RareEndGeometry.end_bound n a b s)).trans
      (RareSector.norm_bound hr hn hs hf.shift hg.shift s)
  · intro s hsmall
    have hlo : SectorCover.Small a b S s := by
      rw [SectorCover.Small,le_div_iff₀ (by positivity),mul_comm]
      exact hsmall
    have he : 1/(100000*S) ≤ a * tau n ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold Scale at hs
      linarith only [hs]
    rw [RareEndGeometry.plateau hh hr.a0 hr.a1 hr.ab hr.b1 (le_trans hlo he)]
    exact RareSector.plateau hr hn hs hf.shift hg.shift hlo
  · intro N K F G hc tree z
    apply le_trans (b:=64*(n:ℝ)*(C*(H/S)^2/S^((1:ℝ)/3))) _ (by right;ring)
    apply RareSector.policy_bound hr hs hf hg
    intro sw j hj
    have hw := h hr hS hH (tau_pos j) (tau_le_one j)
      (RareSector.scaleAt hs hr.a0 hj.le) ha hc sw tree z
    cases sw <;> exact hw

theorem upper :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ}, 2 ≤ N → Gap.C N ≤ B*(N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,h⟩ := available
  exact RareAssembly.upper hC h

end RareCertificate
