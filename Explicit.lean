import PhaseBounds
import GraphPhase

/-! Equation (10) for the actual first arctangent graph, conditional only
    on the profile data and the displayed numerical scale conditions. -/
noncomputable section
namespace Explicit
open Real Longitudinal

theorem graphKernel {a b H τ l μ X Y d M r V : ℝ}
    {ω η : ℝ → ℝ} {G : ℕ → ℝ → ℝ → ℝ → ℂ}
    (hab : a ≤ b) (hlen : b-a ≤ 1) (hH : 0 < H) (hV : 0 ≤ V) (hM : 1 ≤ M)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hr : 1 ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ μ) (hm' : μ ≤ τ)
    (h₁ : H*l*τ ≤ M) (h₂ : H*μ/τ^2 ≤ M)
    (h₃ : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)))
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x))
    (hp : ProfileData a b V (spatial H τ X Y) (curvature H l μ r τ)
      (fun x => 1250*GraphPhase.accel τ l μ X Y x) ω η G) :
    ‖kernel H r a b (GraphPhase.phase τ l μ X Y d) (amplitude G ω η 0)‖ ≤
      constant 2 PhaseBounds.sizeConstant * (1250 * (3^7 * V)) * (r^2*√r) / (H^2*τ*√M) /
        (1+|X|/H+|Y|/(H*τ))^5 / (1+τ*|d|/M)^2 := by
  have hs₀ (x) (hx : x ∈ Set.Icc a b) : 0 < sin (τ*x) := (by positivity : 0 < τ/4).trans_le (hs x hx)
  have hc₀ (x) (hx : x ∈ Set.Icc a b) : 0 < cos (τ*x) := (by norm_num : (0:ℝ) < 1/4).trans_le (hc x hx)
  have hl₂ : l^2 ≤ 1 := by nlinarith
  have hm₂ : μ^2 ≤ 1 := by nlinarith
  obtain ⟨u,hu,hu₀,hu₂,hmono⟩ := GraphPhase.partition hab hτ hl₂ hm₂ hs₀ hc₀ X Y d
  obtain ⟨hsl,hbe⟩ := PhaseBounds.sizes (d:=d) hH hτ ht hl hl' hm hm' h₁ h₂
    (le_refl PhaseBounds.sizeConstant) (Eq.refl (spatial H τ X Y)) hs hs' hc
  have hl' : u 2 - u 0 ≤ 1 := by rwa [hu₀,hu₂]
  have hφ (x) (hx : x ∈ Set.Icc (u 0) (u 2)) :
      HasDerivAt (GraphPhase.phase τ l μ X Y d) (GraphPhase.v τ l μ X Y d x) x := by
    rw [hu₀,hu₂] at hx
    exact GraphPhase.phase' (hs₀ _ hx) (hc₀ _ hx)
  have hv (x) (hx : x ∈ Set.Icc (u 0) (u 2)) :
      HasDerivAt (GraphPhase.v τ l μ X Y d) (GraphPhase.accel τ l μ X Y x) x := by
    rw [hu₀,hu₂] at hx
    exact GraphPhase.v' (hs₀ _ hx) (hc₀ _ hx)
  rw [← hu₀,← hu₂] at hsl hbe hp ⊢
  have hW : 0 < spatial H τ X Y := by unfold spatial; positivity
  apply criticalKernel hH (by positivity) hM hτ ht PhaseBounds.sizeConstantGe hr hm h₃
    (Eq.refl (spatial H τ X Y)) u 2 hu hl' hφ hv hsl hbe hmono
  · apply (hp.jet hV hW).mono
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num))
      (by positivity)
  · intro hq x hx
    have h := hp.cancel hV hW hq x hx
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1250)] at h
    exact h.trans (le_of_eq (by ring))

end Explicit
