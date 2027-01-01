import Explicit
import AngularCount
import AtomSum
import CriticalGeometry

/-! The profile input for (10) can be stated without any phase estimates.
    The rotated projection, including its factor 1250, comes from geometry. -/
noncomputable section
namespace Profiles
open CriticalGeometry Longitudinal Oscillatory MeasureTheory Real

def omega (H r τ l μ X Y x : ℝ) :=
  let u := W τ l (sin (τ*x)) (cos (τ*x))
  let v := Z τ μ (sin (τ*x)) (cos (τ*x))
  (r/H)*(X*ex u v+Y/τ*ey u v)
def eta (H r τ l μ X Y x : ℝ) :=
  let u := W τ l (sin (τ*x)) (cos (τ*x))
  let v := Z τ μ (sin (τ*x)) (cos (τ*x))
  (r/H)*(Y/τ*ex u v-X*ey u v)

abbrev Fn := ℝ → ℝ → ℂ
structure Size (g : Fn) (V : ℝ) (cancel : Prop) : Prop where
  int : Integrable (fun t : ℝ => ∫ s : ℝ, ‖g t s‖)
  mass : (∫ t : ℝ, ∫ s : ℝ, ‖g t s‖) ≤ V
  moments : cancel →
    (∀ t, Integrable (g t)) ∧ (∀ t, (∫ s, g t s) = 0) ∧
    (∀ t, Integrable (fun s : ℝ => ‖s‖ * ‖g t s‖)) ∧
    Integrable (fun t : ℝ => ∫ s : ℝ, ‖s‖ * ‖g t s‖) ∧
    (∫ t : ℝ, ∫ s : ℝ, ‖s‖ * ‖g t s‖) ≤ V/2

structure Regular (g : Fn) (V : ℝ) (cancel : Prop) (N : ℕ) : Prop where
  raw : Size g V cancel
  along : ∃ F : ℕ → Fn, Chain F N ∧ F 0 = g ∧ Size (F N) V cancel
  across : ∃ F : ℕ → Fn, Chain F N ∧ F 0 = (fun t s => g s t) ∧ Size (fun t s => F N s t) V cancel

variable {a b H r τ l μ X Y d M V : ℝ} {G : ℕ → ℝ → Fn}
variable {g : Fn} {ω Q z : ℝ} {cancel : Prop} {N : ℕ}

theorem Size.toControl (h : Size g V cancel)
    (hp : 1 ≤ Q → cancel ∧ ∃ D : ℝ, Q ≤ |D| ∧ D*ω = z) :
    PlaneControl g ω 1 V Q z := by
  refine ⟨h.int,by simpa using h.mass,?_⟩
  intro hQ
  obtain ⟨hc,hd⟩ := hp hQ
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.moments hc
  exact ⟨h₁,h₂,h₃,h₄,by simpa using h₅,by simpa using hd⟩

theorem Regular.toControl (h : Regular g V cancel N)
    (hp : 1 ≤ Q → cancel ∧ ∃ D : ℝ, Q ≤ |D| ∧ D*ω = z) :
    RapidControl g ω 1 V Q z N := by
  obtain ⟨F,hF,h0,h1⟩ := h.along
  obtain ⟨L,hL,h2,h3⟩ := h.across
  exact ⟨h.raw.toControl hp,⟨F,hF,h0,h1.toControl hp⟩,⟨L,hL,h2,h3.toControl hp⟩⟩

structure Input (a b V : ℝ) (ω η : ℝ → ℝ) (G : ℕ → ℝ → Fn) : Prop where
  motion : ∀ k < 3, ∀ x ∈ Set.Icc a b, PlaneMotion (G k) (G (k+1)) ω η x
  zero : ∀ k ≤ 3, G k a = 0 ∧ G k b = 0
  regular : ∀ k ≤ 3, ∀ x ∈ Set.Icc a b,
    Regular (G k x) (V * (axis (ω x) (η x))^k) (k=0) (7+k)

theorem graph (hab : a ≤ b) (hlen : b-a ≤ 1) (hH : 0 < H) (hV : 0 ≤ V) (hM : 1 ≤ M)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hr : 1 ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ 9/10) (hm : 0 ≤ μ) (hm' : μ ≤ τ) (hm₉ : μ ≤ 9/10)
    (h₁ : H*l*τ ≤ M) (h₂ : H*μ/τ^2 ≤ M)
    (h₃ : M ≤ 4 * max (1/τ^2) (max (H*l*τ) (H*μ/τ^2)))
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x))
    (hp : Input a b V (omega H r τ l μ X Y) (eta H r τ l μ X Y) G) :
    ‖kernel H r a b (GraphPhase.phase τ l μ X Y d)
      (amplitude G (omega H r τ l μ X Y) (eta H r τ l μ X Y) 0)‖ ≤
      constant 2 PhaseBounds.sizeConstant * (1250 * (3^7 * V)) * (r^2*√r) / (H^2*τ*√M) /
        (1+|X|/H+|Y|/(H*τ))^5 / (1+τ*|d|/M)^2 := by
  apply Explicit.graphKernel hab hlen hH hV hM hτ ht hr hl (by linarith) hm hm'
    h₁ h₂ h₃ hs hs' hc
  have hf (x) (hx : x ∈ Set.Icc a b) :=
    (arc_trig hτ ht (hs x hx) (hs' x hx) (hc x hx) hl hl' hm hm₉ hm').fourier
      hH (by linarith : 0 < r) X Y
  refine ⟨fun x hx => spatialAxis hr (hf x hx).1 hH hτ, hp.motion,hp.zero,?_⟩
  intro k hk x hx
  apply (hp.regular k hk x hx).toControl
  by_cases he : k = 0
  · rw [ite_eq_left he]
    intro _
    exact ⟨he,(hf x hx).2⟩
  · rw [ite_eq_right he]
    intro h
    norm_num at h

/-- Put the actual dyadic scale from §4.5 into the pointwise form
    needed by Critical.Fit.kernel, with d the signed split displacement. -/
theorem envelope {i j : ℕ} (hab : a ≤ b) (hlen : b-a ≤ 1) (hH : 0 < H)
    (hV : 0 ≤ V) (hr : 1 ≤ r) (hl : 0 ≤ l) (hl' : l ≤ 9/10) (hm : 0 ≤ μ) (hm₉ : μ ≤ 9/10)
    (ht : τ = AngularCount.tau j) (hm' : μ ≤ τ) (h : AngularCount.scale H l μ j = i)
    (hs : ∀ x ∈ Set.Icc a b, τ/4 ≤ sin (τ*x))
    (hs' : ∀ x ∈ Set.Icc a b, sin (τ*x) ≤ 2*τ)
    (hc : ∀ x ∈ Set.Icc a b, 1/4 ≤ cos (τ*x))
    (hp : Input a b V (omega H r τ l μ X Y) (eta H r τ l μ X Y) G) :
    ‖kernel H r a b (GraphPhase.phase τ l μ X Y d)
      (amplitude G (omega H r τ l μ X Y) (eta H r τ l μ X Y) 0)‖ ≤
      ((constant 2 PhaseBounds.sizeConstant * (1250 * (3^7 * V)) * (r^2*√r)) *
        AtomSum.ker ((2^i)^2/τ) d / (H^2*τ*2^i)) /
        (1+|X|/H+|Y|/(H*τ))^5 := by
  have ht0 : 0 < τ := by rw [ht,AngularCount.tau]; positivity
  have ht1 : τ ≤ 1 := by
    rw [ht,AngularCount.tau]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  obtain ⟨ha,hb⟩ := AngularCount.band h
  rw [AngularCount.size_formula,← ht,max_assoc] at ha hb
  have hl1 := (max_le_iff.mp (max_le_iff.mp hb).2).1
  have hl2 := (max_le_iff.mp (max_le_iff.mp hb).2).2
  have he := graph (d:=d) hab hlen hH hV (one_le_pow₀ (by norm_num)) ht0 ht1 hr hl hl' hm hm' hm₉
    hl1 hl2 (by linarith only [ha]) hs hs' hc hp
  rw [AngularCount.sqrt_scale] at he
  apply he.trans
  have hpow : ((2:ℝ)^i)^2 = 4^i := by
    rw [← AngularCount.sqrt_scale,Real.sq_sqrt (by positivity)]
  rw [AtomSum.ker,hpow,show |d|/(4^i/τ)=τ*|d|/4^i by rw [div_div_eq_mul_div,mul_comm]]
  exact le_of_eq (by ring)

end Profiles
