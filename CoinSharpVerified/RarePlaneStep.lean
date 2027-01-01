import PlaneStep
import Mathlib.Tactic.GCongr

/-! Eighth moments with small reference rate. -/
noncomputable section
namespace RarePlaneStep

def poly (x : ℝ) := x^6 + 2*x^5 + 3*x^4 + 4*x^3 + 5*x^2 + 6*x + 7

def C : ℝ := 2*poly 4096

theorem C_pos : 0 < C := by unfold C poly; positivity

theorem C_ge : 8 ≤ C := by norm_num [C,poly]

theorem expansion (r q : ℝ) (hq : 0 < q) :
    r^8 / q^7 = q + 8*(r-q) + poly (r/q) * ((r-q)^2/q) := by
  unfold poly
  field_simp
  ring

theorem branch {p r q E : ℝ} (hp : 0 < p) (hp' : p ≤ q) (hr : 0 ≤ r)
    (he : |r-q| ≤ E) (he' : E ≤ 2052*p) :
    r^8 / q^7 ≤ q + 8*(r-q) + poly 4096*(E^2/p) := by
  have hq := hp.trans_le hp'
  have ht : r/q ≤ 4096 := (div_le_iff₀ hq).mpr (by
    linarith only [(abs_le.mp he).2,he',hp,hp'])
  have ht' : poly (r/q) ≤ poly 4096 := by
    unfold poly
    gcongr
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  rw [expansion r q hq]
  exact add_le_add_right (mul_le_mul ht' (div_le_div₀ (sq_nonneg _) hs hp hp')
    (by positivity) (by unfold poly; positivity)) _

theorem small {K d : ℕ} {p : ℝ} (_hp : 0 < p) (hd : 1 ≤ d) (hk : 1 ≤ K)
    (hK : (d:ℝ)^2 ≤ p*K) : (2*(d:ℝ)+2)/K ≤ 4*p/d := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h₃ : 0 < (K:ℝ) := by linarith only [h₂]
  have h₄ : 0 < (d:ℝ) := by linarith only [h₁]
  rw [div_le_div_iff₀ h₃ h₄]
  nlinarith only [h₁,hK,sq_nonneg ((d:ℝ)-1)]

theorem eighth {K d k i : ℕ} {p δ : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : K ≤ k) (hK : 1 ≤ K) (hi : i ≤ k) (hd : 1 ≤ d) (hd' : (d:ℝ)^2 ≤ p*K)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 2048*p)
    (he : |(i:ℝ)-(k:ℝ)*p| ≤ δ*K + 2*d+1) :
    ((k+1-i:ℝ)/(k+1))^8/(1-p)^7 + ((i+1:ℝ)/(k+1))^8/p^7 ≤
      1 + C*((δ + (2*d+2)/(K:ℝ))^2/p + 1/(K:ℝ)) := by
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast hK
  have hk' : (K:ℝ) ≤ k+1 := by linarith [show (K:ℝ) ≤ k by exact_mod_cast hk]
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  let E : ℝ := δ + (2*d+2)/(K:ℝ)
  have hE : δ*(K:ℝ) + 2*d + 2 ≤ E*(k+1) := by
    calc
      _ = E*K := by unfold E; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk' (by unfold E; positivity)
  obtain ⟨hm,hp1⟩ := abs_le.mp he
  have hpos : 0 < (k+1:ℝ) := by positivity
  have ha : |(k+1-i:ℝ)/(k+1) - (1-p)| ≤ E := by
    apply PlaneStep.deviation hpos
    rw [abs_le]
    constructor <;> linarith
  have hb : |(i+1:ℝ)/(k+1) - p| ≤ E := by
    apply PlaneStep.deviation hpos
    rw [abs_le]
    constructor <;> linarith
  have hE' : E ≤ 2052*p := by
    have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
    have h₂ := div_le_self (by positivity : 0 ≤ 4*p) h₁
    unfold E
    linarith only [small hp hd hK hd',hδ',h₂]
  have hleft := branch hp (show p ≤ 1-p by linarith only [hp'])
    (div_nonneg (by linarith only [hi']) hpos.le) ha hE'
  have hright := branch hp le_rfl (by positivity) hb hE'
  have hadd : (k+1-i:ℝ)/(k+1) + (i+1:ℝ)/(k+1) = 1 + 1/(k+1:ℝ) := by
    field_simp
    ring
  have hfinal : 1/(k+1:ℝ) ≤ 1/(K:ℝ) := one_div_le_one_div_of_le hK0 hk'
  change _ ≤ 1 + C*(E^2/p + 1/(K:ℝ))
  have hfinal' := mul_le_mul_of_nonneg_right C_ge
    (show 0 ≤ 1/(K:ℝ) by positivity)
  unfold C at hfinal' ⊢
  linarith only [hleft,hright,hadd,hfinal,hfinal']

end RarePlaneStep
