import Cutoffs
import RareGrid

/-! The rare-rate choice of last angular radius. The dyadic height and
the empirical rate enter jointly through a*S, where S=H/P. -/
noncomputable section
namespace RareCutoffs
open Real Finset
open Cutoffs (Chosen P rows)
open SplitScale (H)
open AngularCount (tau)

def scale (N r i : ℕ) := H N i/P r

structure Settings (N r i : ℕ) (a : ℝ) (j : ℕ) : Prop where
  one : 1 ≤ scale N r i
  high : scale N r i ≤ H N i
  moment : 1 ≤ a^5*scale N r i ^ 2
  sqrt : √(H N i) ≤ H N i*a
  small : tau j ≤ 1/16
  valid : RareRoot.Scale a (tau j) (scale N r i)
  count : (j:ℝ) ≤ 500*P r
  edge : 128 ≤ a*H N i*(tau j)^2
  price : H N i ^ 2 * (tau j)^((7:ℝ)/8) ≤ (2*10^20)*P r ^ 855

variable {N r i j : ℕ} {a : ℝ}

theorem lower (h : Chosen N r) (ha : (N:ℝ)^((-1:ℝ)/7) ≤ a) : 1 ≤ a*P r ^ 143 := by
  have hp := zero_lt_one.trans_le h.one
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) h.2.2
  have hu : (N:ℝ)^((1:ℝ)/7) ≤ P r ^ 143 := by
    apply (Real.rpow_le_rpow hn.le h.2.1 (by norm_num : (0:ℝ) ≤ 1/7)).trans
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast _ 143]
    exact Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)
  rw [neg_div,Real.rpow_neg hn.le] at ha
  exact le_trans (by rw [inv_mul_cancel₀ (by positivity : (N:ℝ)^((1:ℝ)/7) ≠ 0)] :
    1 ≤ ((N:ℝ)^((1:ℝ)/7))⁻¹*(N:ℝ)^((1:ℝ)/7))
    (mul_le_mul ha hu (by positivity) (le_trans (by positivity) ha))

theorem one (h : Chosen N r) (hi : i ∈ rows N r) : 1 ≤ scale N r i :=
  (one_le_pow₀ h.one).trans (h.scale hi).1

theorem high (h : Chosen N r) (i : ℕ) : scale N r i ≤ H N i :=
  div_le_self (by unfold H; positivity) h.one

theorem moment (h : Chosen N r) (hi : i ∈ rows N r) (ha : 0 < a)
    (hl : 1 ≤ a * P r ^ 143) : 1 ≤ a^5*scale N r i ^ 2 := by
  have hp := zero_lt_one.trans_le h.one
  have hm := one_le_pow₀ (n:=5) hl
  rw [mul_pow,← pow_mul] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (h.scale hi).1 2)
  rw [←pow_mul]
  exact pow_le_pow_right₀ h.one (by decide)

theorem sqrt_height (h : Chosen N r) (hi : i ∈ rows N r) (ha : 0 < a)
    (hl : 1 ≤ a * P r ^ 143) : √(H N i) ≤ H N i*a := by
  have hp := zero_lt_one.trans_le h.one
  have hh := zero_lt_one.trans_le ((one h hi).trans (high h i))
  have hm := one_le_pow₀ (n:=2) hl
  rw [mul_pow,← pow_mul] at hm
  have h₁ : 1 ≤ a^2 * H N i := hm.trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.one (by decide : 143*2 ≤ 420)).trans
      (h.membership hi).2) (by positivity))
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,(le_mul_of_one_le_right hh.le h₁).trans_eq (by ring)⟩

theorem huge (h : Chosen N r) (hi : i ∈ rows N r) (ha : 0 < a)
    (hl : 1 ≤ a * P r ^ 143) : 32*10^20 ≤ √(a*scale N r i) := by
  have hp := zero_lt_one.trans_le h.one
  have hs := zero_lt_one.trans_le (one h hi)
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.scale hi).1 ha.le)
  rw [show 419 = 143+276 by decide,pow_add,← mul_assoc]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hl)
  exact le_trans (by norm_num : (32*10^20:ℝ)^2 ≤ 2^160)
    ((pow_le_pow_left₀ (by norm_num) h.1 160).trans
      (pow_le_pow_right₀ h.one (by decide)))

theorem price (h : Chosen N r) (hi : i ∈ rows N r) (ha : 0 < a)
    (hl : 1 ≤ a * P r ^ 143) (hu : tau j ≤ (2*10^20) / √(a*scale N r i)) :
    H N i ^ 2 * (tau j)^((7:ℝ)/8) ≤ (2*10^20)*P r ^ 855 := by
  have hp := zero_lt_one.trans_le h.one
  have hs := zero_lt_one.trans_le (one h hi)
  have hh := hs.trans_le (high h i)
  have ht := SmoothPartition.tau_pos j
  have hr := pow_le_pow_left₀ (by positivity)
    ((le_div_iff₀ (by positivity)).mp hu) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),scale,← mul_div_assoc,
    ← mul_div_assoc,div_le_iff₀ hp] at hr
  have he : H N i * (tau j)^2 ≤ (2*10^20)^2 * P r^144 := by
    apply (le_mul_of_one_le_right (by positivity) hl).trans
    rw [show 144=1+143 by decide,pow_add,pow_one]
    linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le 143)]
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast ht.le,
    show (7:ℝ)/8*↑(16:ℕ) = ↑(14:ℕ) by norm_num,Real.rpow_natCast,← pow_mul]
  calc
    _ = H N i^25 * (H N i * (tau j)^2)^7 := by ring
    _ ≤ (P r ^ 500)^25 * ((2*10^20)^2 * P r^144)^7 :=
      mul_le_mul (pow_le_pow_left₀ hh.le (h.height i) 25)
        (pow_le_pow_left₀ (by positivity) he 7) (by positivity) (by positivity)
    _ = (2*10^20)^14 * P r ^ (500*25 + 144*7) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,pow_add]
      exact mul_left_comm _ _ _
    _ ≤ _ := by
      rw [mul_pow (2*10^20:ℝ) (P r^855) 16,← pow_mul (P r)]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
        (pow_le_pow_right₀ h.one (by decide)) (by positivity) (by positivity)

theorem settings (h : Chosen N r) (hi : i ∈ rows N r) (ha : 0 < a)
    (ha' : a ≤ 1/20) (hn : (N:ℝ)^((-1:ℝ)/7) ≤ a) : ∃ j, Settings N r i a j := by
  have hl := lower h hn
  have hp := zero_lt_one.trans_le h.one
  have hs := zero_lt_one.trans_le (one h hi)
  have ht := huge h hi ha hl
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ √(a*scale N r i)/(10^20) by linarith only [ht]) (by norm_num : (1:ℝ) < 2)
  have hw : (2:ℝ)^j ≤ scale N r i := by
    have hx : √(a*scale N r i) ≤ scale N r i := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hs.le,(mul_le_of_le_one_left hs.le (by linarith only [ha'])).trans
        (by nlinarith only [one h hi,sq_nonneg (scale N r i-1)])⟩
    exact hj.trans ((div_le_self (by positivity) (by norm_num)).trans hx)
  have hm := hw.trans (h.scale hi).2
  rw [P,←pow_mul] at hm
  have hj₁ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hm
  have hr : (r:ℝ) ≤ P r := by unfold P; exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have he : tau j ≤ (2*10^20) / √(a*scale N r i) := by
    rw [tau,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ _ j] at hj'
    linarith only [hj']
  have hz := SmoothPartition.tau_pos j
  have hv : RareRoot.Scale a (tau j) (scale N r i) := by
    have hm' : 10^20 ≤ tau j * √(a*scale N r i) := by
      rw [tau,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      linarith only [hj]
    have he' := pow_le_pow_left₀ (by positivity) hm' 2
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul] at he'
    exact he'.trans_eq (by ring)
  refine ⟨j,one h hi,high h i,moment h hi ha hl,sqrt_height h hi ha hl,
    he.trans ?_,hv,?_,?_,price h hi ha hl he⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  · have h₁ : (j:ℝ) ≤ r*500 := by exact_mod_cast hj₁
    linarith only [hr,h₁]
  · unfold RareRoot.Scale at hv
    linarith only [hv,mul_le_mul_of_nonneg_left (high h i)
      (by positivity : 0 ≤ a*(tau j)^2)]

set_option linter.concreteInstances false
variable [side : SplitScale.Side]

theorem grid (h : Chosen N r) (hi : i ∈ rows N r) :
    ∃ j : Localization.Point → ℕ, ∀ q ∈ RareGrid.selected N i,
      Settings N r i (RareGrid.a N i q) (j q) := by
  classical
  have he (q) (hq : q ∈ RareGrid.selected N i) :=
    settings h hi (RareGrid.rates hq).a0 (RareGrid.rates hq).a1 (RareGrid.floor hq)
  refine ⟨fun q => if hq : q ∈ RareGrid.selected N i then (he q hq).choose else 0,?_⟩
  intro q hq
  simp only [dite_eq_left hq]
  exact (he q hq).choose_spec

end RareCutoffs
