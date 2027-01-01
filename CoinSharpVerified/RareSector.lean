import RareRootPatch
import SectorCover
import Parameters

/-! The gated rare-rate chart, including the second orientation and
all four quarter-turns. The coverage statements require only the size of
the transverse shifts on the fixed angular window. -/
noncomputable section
namespace RareSector
open Reconstruction Real Finset CriticalGeometry RadialIntegral SwapRestore
open AngularCount (tau)
open SmoothPartition (tau_pos tau_le_one)
open SectorCover (weight edges Small Fits)
open RareRoot (Rates Scale)
open ParityPatch (principal)
open Centered (angle)

def raw (x y S τ : ℝ) (d : ℝ → ℂ) (t u v : ℝ) := RareRoot.profile x y S τ (d t) u v

def axis (sw : Bool) (x y : ℝ) := if sw then y else x

def oriented (sw : Bool) (x y S τ : ℝ) (d : ℝ → ℂ) (t u v : ℝ) :=
  raw x y S τ d t (axis sw u v) (axis sw v u)

def physical (sw : Bool) (x y S τ : ℝ) (d : ℝ → ℂ) (q : Centered.Angles) : ℂ :=
  ↑(SectorGate.cut τ (q 0/τ) * oriented sw x y S τ d (q 0/τ)
    (q 1-GraphPhase.w τ (axis sw x y) (q 0/τ))
    (q 2-GraphPhase.z τ (axis sw y x) (q 0/τ)))

def base (sw : Bool) (x y S τ : ℝ) (d : ℝ → ℂ) :=
  lift (physical sw x y S τ d)

def mult (sw : Bool) (x y S τ : ℝ) (d : ℝ → ℂ) :=
  if sw then base sw x y S τ d ∘ swap else base sw x y S τ d

def pair (x y S τ : ℝ) (d e : ℝ → ℂ) := mult false x y S τ d + mult true x y S τ e

def branch (sw : Bool) (x y S : ℝ) (n : ℕ) (d : ℕ → ℝ → ℂ) :=
  SectorCover.regular (range n) (fun j => mult sw x y S (tau j) (d j))

def regular (x y S : ℝ) (n : ℕ) (d e : ℕ → ℝ → ℂ) (s : Torus) :=
  branch false x y S n d s + branch true x y S n e s

def Shift (d : ℝ → ℂ) : Prop := ∀ t ∈ Parameters.window, ‖d t‖ = 3

variable {a b x y S τ t T w z u v : ℝ} {d e : ℝ → ℂ}
  {n j : ℕ} {f g : ℕ → ℝ → ℂ}

theorem window (h : SectorGate.cut τ t ≠ 0) : t ∈ Parameters.window := by
  obtain ⟨hl,hr⟩ := SectorGate.cut_support h
  exact ⟨by linarith,by linarith⟩

theorem arc (ht : 0 < τ) (hu : τ ≤ 1) (hw : t ∈ Parameters.window) :
    RareRoot.Arc τ (sin (τ*t)) (cos (τ*t)) := by
  obtain ⟨h₁,h₂,h₃⟩ := Parameters.trig ⟨ht.le,hu⟩ hw
  exact ⟨ht,hu,h₁,h₂,h₃,cos_sq_add_sin_sq _⟩

theorem support (sw : Bool) (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) (hw : t ∈ Parameters.window) (u v : ℝ)
    (he : oriented sw x y S τ d t u v ≠ 0) : |u| ≤ 1/2 ∧ |v| ≤ 1/2 := by
  have hh := arc ht hu hw
  have hz := RareRoot.profileSupp h hh hs (Or.inr (hd _ hw)) he
  have hg : RareRoot.r x y*τ ≤ 1 := hh.t_le h
  cases sw <;> simp only [axis,Bool.false_eq_true,ite_false,ite_true] at hz <;>
    constructor <;> linarith only [hz.1,hz.2,hg]

theorem base_angle (sw : Bool) (ht : 0 < τ) (hT : T ∈ Set.Ioc (-π) π) (w z : ℝ) :
    base sw x y S τ d (angle T w z) =
      ↑(SectorGate.cut τ (T/τ) * oriented sw x y S τ d (T/τ)
        (ParityPatch.wrap w - w₀ (axis sw x y) (sin T) (cos T))
        (ParityPatch.wrap z - z₀ (axis sw y x) (sin T) (cos T))) := by
  rw [base,lift,physical,ParityPatch.radians_angle]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,ParityPatch.wrap_eq hT,
    GraphPhase.w,GraphPhase.z,mul_div_cancel₀ _ ht.ne',w₀,z₀]
  rfl

theorem base_four (sw : Bool) (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ 3*π/2) (hz : |z| ≤ 3*π/2) :
    four (base sw x y S τ d) (angle T w z) =
      ↑(SectorGate.cut τ (T/τ) *
        MatchedRoot.patch (axis sw x y) (axis sw y x) (sin T) (cos T) w z
          (oriented sw x y S τ d (T/τ))) := by
  by_cases hv : T/τ ∈ Parameters.window
  · exact ParityPatch.four_eq_patch _ _ _ _ _ _ hw hz
      (support sw h ht hu hs hd hv) (base_angle sw ht hT)
  have hh : SectorGate.cut τ (T/τ) = 0 := not_ne_iff.mp (fun he => hv (window he))
  have he := ParityPatch.four_eq_patch (base sw x y S τ d) T x y 0 (fun _ _ => 0) hw hz
    (by simp) (fun a b => by rw [base_angle sw ht hT,hh]; simp)
  rw [he,hh,zero_mul,zero_mul]

theorem pair_angle (h : Rates a b x y) (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Scale a τ S) (hd : Shift d) (he : Shift e) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ π) (hz : |z| ≤ π) :
    four (pair x y S τ d e) (angle T w z) =
      ↑(SectorGate.cut τ (T/τ) *
        RareRoot.both x y S τ T w z (d (T/τ)) (e (T/τ))) := by
  have half {t : ℝ} (h : |t| ≤ π) : |t-π/2| ≤ 3*π/2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,pi_pos]
  rw [pair,SectorCover.four_add]
  change four (base false x y S τ d) _ + four (base true x y S τ e ∘ swap) _ = _
  rw [ParityPatch.four_swap,base_four false h ht hu hs hd hT
    (by linarith only [hw,pi_pos]) (by linarith only [hz,pi_pos]),
    base_four true h ht hu hs he hT (half hz) (half hw),RareRoot.both,mul_add,Complex.ofReal_add]
  rfl

theorem pair_eq (h : Rates a b x y) (hs : Scale a (tau j) S) (hd : Shift d) (he : Shift e)
    (s : Torus) :
    four (pair x y S (tau j) d e) s = ↑(weight j s *
      RareRoot.both x y S (tau j) (radians s 0) (radians s 1) (radians s 2)
        (d (radians s 0/tau j)) (e (radians s 0/tau j))) := by
  have hh := pair_angle h (tau_pos j) (tau_le_one j) hs hd he (principal s 0)
    (SectorCover.principal_abs s 1) (SectorCover.principal_abs s 2)
  rw [show angle (radians s 0) (radians s 1) (radians s 2) = s from radian_radians s] at hh
  rw [SectorCover.weight_eq]
  exact hh

theorem fits (h : Rates a b x y) (hs : Scale a (tau j) S) (hd : Shift d) (he : Shift e) :
    Fits a b S j (pair x y S (tau j) d e) := by
  have hh (s : Torus) (hz : weight j s ≠ 0) :
      RareRoot.Arc (tau j) (sin (radians s 0)) (cos (radians s 0)) ∧
      ‖d (radians s 0/tau j)‖ = 3 ∧ ‖e (radians s 0/tau j)‖ = 3 := by
    rw [SectorCover.weight_eq] at hz
    have hw : radians s 0/tau j ∈ Parameters.window := window hz
    have ha := arc (tau_pos j) (tau_le_one j) hw
    rw [mul_div_cancel₀ _ (tau_pos j).ne'] at ha
    exact ⟨ha,hd _ hw,he _ hw⟩
  constructor
  · intro s
    rw [pair_eq h hs hd he]
    by_cases hz : weight j s = 0
    · rw [hz,zero_mul,Complex.ofReal_zero,norm_zero]
    have hn : 0 ≤ weight j s := (SectorGate.alpha_bounds _ _).1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
    obtain ⟨ha,h₁,h₂⟩ := hh s hz
    exact mul_le_of_le_one_right hn (RareRoot.bound h ha hs (Or.inr h₁) (Or.inr h₂) _ _)
  · intro s hp
    rw [pair_eq h hs hd he]
    by_cases hz : weight j s = 0
    · rw [hz,zero_mul]
    obtain ⟨ha,h₁,h₂⟩ := hh s hz
    rw [RareRoot.plateau h ha hs (Or.inr h₁) (Or.inr h₂) hp.pulled
      (SectorCover.principal_abs s 1) (SectorCover.principal_abs s 2),mul_one]

theorem scaleAt (hs : Scale a (tau n) S) (ha : 0 < a) (hj : j ≤ n) :
    Scale a (tau j) S := by
  have hp := hs.pos ha (tau_pos _)
  have ht : tau n ≤ tau j := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hj)
  exact le_trans hs (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_pos n).le ht 2) ha.le) hp.le)

theorem regular_eq (x y S : ℝ) (n : ℕ) (f g : ℕ → ℝ → ℂ) (s : Torus) :
    regular x y S n f g s = SectorCover.regular (range n)
      (fun j => pair x y S (tau j) (f j) (g j)) s := by
  simp only [regular,branch,SectorCover.regular,pair,SectorCover.extend_add,sum_add_distrib]

theorem norm_bound (h : Rates a b x y) (hn : 1 ≤ n) (hs : Scale a (tau n) S)
    (hf : ∀ j < n, Shift (f j)) (hg : ∀ j < n, Shift (g j)) (s : Torus) :
    ‖regular x y S n f g s‖ + edges n s ≤ 1 := by
  rw [regular_eq,← SectorCover.complete hn s]
  apply add_le_add_left
  exact SectorCover.regular_bound (fun j hj => fits h
    (scaleAt hs h.a0 (mem_range.mp hj).le) (hf _ (mem_range.mp hj)) (hg _ (mem_range.mp hj))) s

theorem plateau (h : Rates a b x y) (hn : 1 ≤ n) (hs : Scale a (tau n) S)
    (hf : ∀ j < n, Shift (f j)) (hg : ∀ j < n, Shift (g j)) {s : Torus} (hp : Small a b S s) :
    regular x y S n f g s + ↑(edges n s) = 1 := by
  rw [regular_eq,SectorCover.regular_eq (fun j hj => fits h
    (scaleAt hs h.a0 (mem_range.mp hj).le) (hf _ (mem_range.mp hj)) (hg _ (mem_range.mp hj))) hp,
    ← Complex.ofReal_add,SectorCover.complete hn,Complex.ofReal_one]

end RareSector
