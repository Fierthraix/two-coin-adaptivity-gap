import SourceMass

/-! Tilted terminal geometry for a critical arc in the original orientation. -/
noncomputable section
namespace RateBand
open Real CriticalGeometry LocalMass GlobalMass Oscillatory

variable {t x y H a b : ℝ} {J i j n K F : ℕ}

/-- Dyadic short-tape range and an empirical-rate cube, measured at its frozen rates. -/
def Terminal (n K F : ℕ) (H a b : ℝ) (z : Cell) : Prop :=
  let k := z.1
  let l := n-k
  k ≤ n ∧ H^2 ≤ (k:ℝ) ∧ H^2 ≤ (l:ℝ) ∧
  k ≤ K ∧ l ≤ F ∧ (K:ℝ)-k ≤ H ∧ (F:ℝ)-l ≤ H ∧
  H * |(z.2.1:ℝ)/k-a| ≤ 2 ∧ H * |(z.2.2:ℝ)/l-b| ≤ 2

structure ArcData (t x y H a b : ℝ) (J i j : ℕ) : Prop where
  valid : Annuli.Valid t x y H J
  angle : t = AngularCount.tau j
  size : AngularCount.scale H x y j = i
  ha : a ∈ Set.Icc 0 1
  hb : b ∈ Set.Icc 0 1
  hd : 1-a-b = D x y
  he : b-a = E x y

variable (h : ArcData t x y H a b J i j)

namespace ArcData
include h

theorem rel :
    0 ≤ 1-a-b ∧ 1-a-b ≤ x ∧ 0 ≤ b-a ∧ b-a ≤ y := by
  obtain ⟨hs,hs',hc⟩ := Parameters.trig ⟨h.valid.ht.le,h.valid.ht'⟩
    (θ:=1) (by constructor <;> norm_num)
  have ha := arc_trig h.valid.ht h.valid.ht' hs hs' hc h.valid.hx.1 h.valid.hx.2
    h.valid.hy.1 h.valid.hy.2 h.valid.hy'
  rw [h.hd,h.he]
  exact ⟨ha.Dnonneg,ha.Dle,ha.Enonneg,ha.Ele⟩

theorem size_bounds :
    1 ≤ (2^i:ℝ)^2*t^2 ∧ H*x ≤ (2^i:ℝ)^2/t ∧ H*y ≤ (2^i:ℝ)^2*t^2 := by
  have hb := (AngularCount.band h.size).2
  have ht := h.valid.ht
  rw [AngularCount.size_formula,←h.angle,
    show (4:ℝ)^i = (2^i)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num,
    max_le_iff,max_le_iff] at hb
  exact ⟨(div_le_iff₀ (sq_pos_of_pos ht)).mp hb.1.1,
    (le_div_iff₀ ht).mpr hb.1.2,(div_le_iff₀ (sq_pos_of_pos ht)).mp hb.2⟩

theorem noise : 1 ≤ H*t^2 := by
  have ht := h.valid.ht
  have hh := h.valid.hH
  have hk := h.valid.small
  field_simp at hk
  linarith [Annuli.r_ge J]

theorem geometry : Geometry 2 H a b (8*H) t 1 := by
  have ht := h.valid.ht
  have ht' := h.valid.ht'
  have hh := h.valid.hH
  have hu : 1 ≤ H*t := by nlinarith [h.noise,mul_le_of_le_one_right (by positivity : 0 ≤ H*t) ht']
  apply Geometry.ofCube (by norm_num) hh.le h.ha.1 h.ha.2 h.hb.1 h.hb.2 ht ht'
    (by linarith) _ (by linarith)
  · rw [abs_sub_comm,abs_of_nonneg h.rel.2.2.1]
    exact h.rel.2.2.2.trans h.valid.hy'
  · apply (show √H ≤ H*t from (sqrt_le_iff.mpr ⟨by positivity,?_⟩)).trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h.noise hh.le]

end ArcData

def bias (sw : Bool) (b : ℝ) := if sw then 1-b else b
def sign (sw : Bool) : ℝ := if sw then -1 else 1

theorem sign_abs (sw : Bool) : |sign sw| = 1 := by cases sw <;> norm_num [sign]

theorem geom_oriented {sw : Bool} (h : ArcData t x y H a (bias sw b) J i j) :
    Geometry 2 H a b (8*H) t (sign sw) := by
  cases sw
  · exact h.geometry
  change ArcData t x y H a (1-b) J i j at h
  have hg := h.geometry
  refine ⟨hg.one,hg.time,hg.p0,hg.p1,by linarith [hg.q1],by linarith [hg.q0],
    hg.pos,hg.small,hg.scale,hg.noise,hg.span,?_,sign_abs _⟩
  rw [show a - sign true * b - (1-sign true)/2 = a - 1 * (1-b) - (1-1)/2 by
    simp [sign]; ring]
  exact hg.slow

namespace ArcData
include h
theorem band {z : Cell} (hz : Terminal n K F H a b z) :
    Band K n H (8*(2^i)^2/t) (8*(2^i*t)^2) (H/2) (H/2) 1 z := by
  obtain ⟨_,hk,hl,hK,_,_,_,h₁,h₂⟩ := hz
  obtain ⟨h₃,h₄,h₅⟩ := h.size_bounds
  obtain ⟨h₆,h₇,h₈,h₉⟩ := h.rel
  have ht := h.valid.ht
  have ht' := h.valid.ht'
  have hh := h.valid.hH
  have h₁₀ : (2^i:ℝ)^2*t^2 ≤ (2^i:ℝ)^2/t := by
    rw [le_div_iff₀ ht]
    apply (mul_le_of_le_one_right (by positivity) ht').trans
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht')
  rw [← abs_of_pos hh,← abs_mul] at h₁ h₂
  obtain ⟨p₁,q₁⟩ := abs_le.mp h₁
  obtain ⟨p₂,q₂⟩ := abs_le.mp h₂
  have h₁₁ := mul_le_mul_of_nonneg_left h₇ hh.le
  have h₁₂ := mul_le_mul_of_nonneg_left h₉ hh.le
  have h₁₃ := mul_nonneg hh.le h₆
  have h₁₄ := mul_nonneg hh.le h₈
  refine ⟨hK,hk,hl,?_,?_⟩
  · rw [mul_div_assoc]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [mul_pow]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end ArcData

theorem band_oriented {sw : Bool} (h : ArcData t x y H a (bias sw b) J i j)
    {z : Cell} (hz : Terminal n K F H a b z) :
    Band K n H (8*(2^i)^2/t) (8*(2^i*t)^2) (H/2) (H/2) (sign sw) z := by
  cases sw
  · exact h.band hz
  change ArcData t x y H a (1-b) J i j at h
  obtain ⟨_,hk,hl,hK,_,_,_,h₁,h₂⟩ := hz
  obtain ⟨h₃,h₄,h₅⟩ := h.size_bounds
  obtain ⟨h₆,h₇,h₈,h₉⟩ := h.rel
  have ht := h.valid.ht
  have ht' := h.valid.ht'
  have hh := h.valid.hH
  have h₁₀ : (2^i:ℝ)^2*t^2 ≤ (2^i:ℝ)^2/t := by
    rw [le_div_iff₀ ht]
    apply (mul_le_of_le_one_right (by positivity) ht').trans
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht')
  rw [← abs_of_pos hh,← abs_mul] at h₁ h₂
  obtain ⟨p₁,q₁⟩ := abs_le.mp h₁
  obtain ⟨p₂,q₂⟩ := abs_le.mp h₂
  have h₁₁ := mul_le_mul_of_nonneg_left h₇ hh.le
  have h₁₂ := mul_le_mul_of_nonneg_left h₉ hh.le
  have h₁₃ := mul_nonneg hh.le h₆
  have h₁₄ := mul_nonneg hh.le h₈
  refine ⟨hK,hk,hl,?_,?_⟩
  · rw [mul_div_assoc]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [mul_pow,sign]; simp only [ite_true]
    exact abs_le.mpr ⟨by linarith,by linarith⟩



theorem cube {s : Finset Cell} (hh : 1 ≤ H) (h : ∀ z ∈ s, Terminal n K F H a b z) :
    Cube n K F 2 H a b s := by
  intro k i j hz
  obtain ⟨hn,hk,hl,hK,hF,h₁,h₂,h₃,h₄⟩ := h _ hz
  have hm : H ≤ H^2 := by nlinarith
  have hk' : 1 ≤ (k:ℝ) := hh.trans (hm.trans hk)
  have hl' : 1 ≤ ((n-k:ℕ):ℝ) := hh.trans (hm.trans hl)
  exact ⟨hn,⟨hK,by exact_mod_cast hk',hm.trans hk,h₁,h₃⟩,
    ⟨hF,by exact_mod_cast hl',hm.trans hl,h₂,h₄⟩⟩

end RateBand
