import RareGain

/-! The shifted smooth disk along each rare-rate branch. -/
noncomputable section
namespace RareProfile
open Real Longitudinal Oscillatory RareRoot RareBend RareCoords RareGain
open Noncritical (base baseUniform pair planePair)
open RareDirection (Param box e₁ e₂ τ unit jetBound)
open MeasureTheory FixedKernel

variable {p : Param}

def dot (p : Param) (X Y t : ℝ) := X*e₁ p t + Y*e₂ p t

def shift (p : Param) (t : ℝ) : ℂ := ↑(3*e₁ p t) + ↑(3*e₂ p t)*Complex.I

theorem shiftNorm (hp : p ∈ box) (ht : t ∈ Parameters.window) : ‖shift p t‖ = 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [shift]
  linarith only [unit hp ht]

def profile (p : Param) (t : ℝ) : Fn := fun v u =>
  ↑(SectorGate.cut (τ p) t * MatchedRoot.shifted (shift p t) (↑u + ↑v*Complex.I))

theorem profileEq (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    profile p t = pair (base (τ p) t) (3*e₁ p t) (3*e₂ p t) := by
  have hs : shift p t ≠ 0 := norm_pos_iff.mp (by rw [shiftNorm hp ht]; norm_num)
  funext v u
  rw [profile,MatchedRoot.shifted,ite_eq_right hs]
  simp [MatchedRoot.radial,pair,base,shift]
  ring

theorem profileEqAll (hp : p ∈ box) (t : ℝ) :
    profile p t = pair (base (τ p) t) (3*e₁ p t) (3*e₂ p t) := by
  by_cases ht : t ∈ Parameters.window
  · exact profileEq hp ht
  have hh : SmoothPartition.α t = 0 := by
    by_contra he
    obtain ⟨hl,hr⟩ := SmoothPartition.α_range he
    exact ht ⟨by linarith,by linarith⟩
  funext v u
  simp [pair,profile,base,SectorGate.cut,hh]

def factor (p : Param) (X Y t : ℝ) : ℂ :=
  1 - Complex.cos (↑(3*dot p X Y t))

def amplitude (p : Param) (X Y t : ℝ) : ℂ :=
  plane (profile p t) X Y

theorem amplitudeEq (hp : p ∈ box) (X Y : ℝ) :
    amplitude p X Y =
      (fun t => plane (base (τ p) t) X Y) * factor p X Y := by
  funext t
  rw [amplitude,profileEqAll hp,planePair (baseUniform.1 (τ p) hp.1.1.1 t),Pi.mul_apply,factor,dot]
  congr 4
  ring

theorem factorBound (p : Param) (X Y t : ℝ) :
    ‖factor p X Y t‖ ≤ 2 ∧ ‖factor p X Y t‖ ≤ 3*|dot p X Y t| := by
  rw [factor,← Complex.ofReal_cos,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have h := abs_cos_sub_cos_le 0 (3*dot p X Y t)
  rw [cos_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  refine ⟨?_,h⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (abs_cos_le_one (3*dot p X Y t))]




theorem factorJet {C : ℝ} (hC : 1 ≤ C)
    (h₁ : Jet false (1/2) (6/5) C 3 (fun t => (e₁ p t:ℂ)))
    (h₂ : Jet false (1/2) (6/5) C 3 (fun t => (e₂ p t:ℂ))) (X Y : ℝ) :
    Jet false (1/2) (6/5) (6*axis X Y*C) 1 (factor p X Y) := by
  let a (t : ℝ) : ℂ := ↑(3*dot p X Y t)
  let b := FixedKernel.symbol (e₁ p) (e₂ p) X Y
  have he : a = fun t => 3*Complex.I*b t := by
    funext t
    simp only [a,b,FixedKernel.symbol,dot,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_ofNat]
    linear_combination (3*((↑X:ℂ)*↑(e₁ p t)+(↑Y:ℂ)*↑(e₂ p t))) *
      Complex.I_sq
  obtain ⟨g,hd,hg⟩ := (FixedKernel.symbolJet (by linarith : 0 ≤ C) h₁ h₂
    X Y).next
  have hx : Diff (1/2) (6/5) a (fun t => 3*Complex.I*g t) := by
    rw [he]
    exact fun t ht => (hd t ht).const_mul _
  have hf : Diff (1/2) (6/5) (factor p X Y)
      (fun t => -(-Complex.sin (a t) * (3*Complex.I*g t))) :=
    fun t ht => ((Complex.hasDerivAt_cos (a t)).comp t (hx t ht)).const_sub 1
  have ha : ContinuousOn a (Set.Icc (1/2) (6/5)) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hw := axisGe X Y
  refine ⟨⟨fun t ht => (hf t ht).continuousAt.continuousWithinAt,?_,by simp⟩,_,hf,
    ⟨?_,?_,by simp⟩⟩
  · exact fun t _ => (factorBound _ _ _ t).1.trans
      (by nlinarith only [hC,hw,mul_le_mul hw hC zero_le_one (by linarith)])
  · exact ((Complex.continuous_sin.comp_continuousOn ha).neg.mul
      (continuousOn_const.mul hg.level.cont)).neg
  · intro t ht
    have hs : ‖Complex.sin (a t)‖ ≤ 1 := by
      unfold a
      rw [← Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs]
      exact abs_sin_le_one _
    simp only [norm_neg,norm_mul,Complex.norm_I,mul_one]
    apply (mul_le_of_le_one_left (by positivity) hs).trans
    rw [show ‖(3:ℂ)‖ = 3 by norm_num]
    linarith only [hg.level.bound t ht]

def A (sw : Bool) (x y S t X Y : ℝ) := axis (ω sw S X Y) (η sw x y S t X Y)
def F (sw : Bool) (x y S t X Y : ℝ) :=
  amplitude (encode sw x y t) (ω sw S X Y) (η sw x y S t X Y)

theorem uniform : ∃ K : ℝ, 0 < K ∧ ∀ {a b x y S t : ℝ}, Rates a b x y →
    0 < t → t ≤ 1 → 0 < S → ∀ sw X Y,
    Jet true (1/2) (6/5) (K/(A sw x y S t X Y)^7) 1 (F sw x y S t X Y) ∧
    ∀ u ∈ Parameters.window, Q a S t * ‖F sw x y S t X Y u‖ ≤
      K/(A sw x y S t X Y)^7 *
        |GraphPhase.accel t (left sw x y) (right sw x y) X Y u| := by
  obtain ⟨B,hB,hb⟩ := baseUniform.2
  obtain ⟨C,hC,hc⟩ := jetBound
  have hb₀ : 0 < B := zero_lt_one.trans_le hB
  have hc₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨12*B*C,by positivity,?_⟩
  intro a b x y S t h ht ht' hS sw X Y
  have hp := good h ht ht' sw
  obtain ⟨h₁,h₂,h₃⟩ := hc _ hp
  let X' := ω sw S X Y
  let Y' := η sw x y S t X Y
  have hw := axisGe X' Y'
  have hw' := zero_lt_one.trans_le hw
  have h₀ := hb t ⟨ht.le,ht'⟩ X' Y'
  unfold F A
  rw [amplitudeEq hp]
  constructor
  · apply (h₀.lower.lower.mul (factorJet hC h₁ h₂ X' Y') (by positivity)
      (by positivity)).mono
    apply le_of_eq
    change 2 ^ 1 * (B / axis X' Y' ^ 8) * (6 * axis X' Y' * C) = 12*B*C/axis X' Y'^7
    field_simp
    ring
  · intro u hu
    rw [Pi.mul_apply,norm_mul,mul_left_comm]
    have ha := h.a0
    have hQ : 0 ≤ Q a S t := by unfold Q; positivity
    have h₄ : Q a S t * ‖factor (encode sw x y t) X' Y' u‖ ≤
        3*C*|GraphPhase.accel t (left sw x y) (right sw x y) X Y u| := by
      have hi := projection h ht ht' hS hu sw (h₃ u hu) X Y
      change Q a S t * |dot (encode sw x y t) X' Y' u| ≤ _ at hi
      linarith only [mul_le_mul_of_nonneg_left (factorBound (encode sw x y t) X' Y' u).2 hQ,hi]
    apply (mul_le_mul (h₀.level.bound u hu) h₄ (by positivity) (by positivity)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    change B / axis X' Y' ^ 8 * (3*C) ≤ 12*B*C/axis X' Y'^7
    field_simp
    linarith only [hw]

end RareProfile
