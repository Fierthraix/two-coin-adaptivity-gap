import PlaneParts
import PlaneStep
import PlaneMix
import Oscillatory

/-! A fourth-moment alternative to the common-prefixBound likelihood cutoff
    at the frequency ends. Exponent 5/4 in place of 1+o(1) in (5).
    This is enough for the stated n^(6/7) target. -/
noncomputable section
namespace Plane
open Tape Finset PlaneParts PlaneMix

variable {p δ A : ℝ} {K L a b d k i m : ℕ}

def factor (δ : ℝ) (K d : ℕ) :=
  1 + PlaneStep.C*((δ + (2*d+2)/(K:ℝ))^2 + 1/(K:ℝ))

structure Window (p δ A : ℝ) (K d : ℕ) : Prop where
  low : 1/20 ≤ p
  high : p ≤ 19/20
  radius : 0 ≤ δ
  base : 1 ≤ K
  span : d ≤ K
  moment : factor δ K d ≤ A

theorem Window.pos (h : Window p δ A K d) : 0 ≤ A := by
  have := PlaneStep.C_pos
  exact le_trans (by unfold factor; positivity) h.moment

def pot (p A : ℝ) (m r i : ℕ) := mix (pool p (1-p) m r i) (A^r)
theorem pot_nn (p A : ℝ) (m r i : ℕ) : 0 ≤ pot p A m r i := mix_nn _ _

theorem advance (h : Window p δ A K d) (hk : K ≤ k) (hi : i ≤ k)
    (a m r j : ℕ) :
    mass p δ K a d (k+1) i * pot p A m r j +
      mass p δ K a d (k+1) (i+1) * pot p A m r (j+1) ≤
      mass p δ K a d k i * pot p A m (r+1) j := by
  obtain ⟨he,hf⟩ := PlaneParts.step p δ K a d k i hi
  apply (add_le_add (mul_le_mul_of_nonneg_right he (pot_nn _ _ _ _ _))
    (mul_le_mul_of_nonneg_right hf (pot_nn _ _ _ _ _))).trans
  rw [mul_comm _ (mass p δ K a d k i),mul_comm _ (mass p δ K a d k i),
    mul_assoc,mul_assoc (mass p δ K a d k i),← mul_add]
  by_cases e : valid p δ K a d k i
  · have hp : 0 < p := by linarith [h.low]
    have hq : p < 1 := by linarith [h.high]
    have hw := PlaneStep.fourth h.low h.high hk h.base hi h.span h.radius
      (drift hp.le hq.le hk e)
    have h0 : (i:ℝ) ≤ k := by exact_mod_cast hi
    have ht := pool_nn hp.le (sub_nonneg.mpr hq.le) m r
    apply mul_le_mul_of_nonneg_left _ (mass_nn _ _ _ _ _ _ _)
    unfold pot
    rw [pool,pow_succ']
    exact PlaneMix.step hp hq (div_nonneg (by linarith) (by positivity))
      (by positivity) (ht _) (ht _) h.pos (pow_nonneg h.pos _) (hw.trans h.moment)
  · rw [show mass p δ K a d k i = 0 by simp [mass,e],zero_mul,zero_mul]

def reserve (p δ A : ℝ) (K L a b d m : ℕ) : Pay := fun k i l j =>
  if k+l ≤ K+L+d then
    mass p δ K a d k i * mass p δ L b d l j *
      pot p A m (K+L+d-(k+l)) (i+j)
  else 0

theorem reserve_nn (p δ A : ℝ) (K L a b d m k i l j : ℕ) :
    0 ≤ reserve p δ A K L a b d m k i l j := by
  unfold reserve
  split
  · exact mul_nonneg (mul_nonneg (mass_nn _ _ _ _ _ _ _) (mass_nn _ _ _ _ _ _ _))
      (pot_nn _ _ _ _ _)
  · exact le_rfl

theorem good (hK : Window p δ A K d) (hL : Window p δ A L d) (a b m : ℕ) :
    Super K L (reserve p δ A K L a b d m) := by
  constructor
  · exact fun _ _ _ _ _ _ _ _ => reserve_nn .. 
  · intro k i l j hk _ hi _
    by_cases h : k+1+l ≤ K+L+d
    · have ht := advance hK hk hi a m (K+L+d-(k+1+l)) (i+j)
      unfold reserve
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega : k+l ≤ K+L+d),
        show K+L+d-(k+l)=K+L+d-(k+1+l)+1 by omega,show i+1+j=i+j+1 by omega]
      linarith only [mul_le_mul_of_nonneg_left ht (mass_nn p δ L b d l j)]
    · simpa [reserve,h] using reserve_nn p δ A K L a b d m k i l j
  · intro k i l j _ hl _ hj
    by_cases h : k+(l+1) ≤ K+L+d
    · have ht := advance hL hl hj b m (K+L+d-(k+(l+1))) (i+j)
      unfold reserve
      rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega : k+l ≤ K+L+d),
        show K+L+d-(k+l)=K+L+d-(k+(l+1))+1 by omega,show i+(j+1)=i+j+1 by omega]
      linarith only [mul_le_mul_of_nonneg_left ht (mass_nn p δ K a d k i)]
    · simpa [reserve,h] using reserve_nn p δ A K L a b d m k i l j

theorem sumPot (hK : Window p δ A K d) (m i b : ℕ) :
    ∑ j ∈ Icc (b-d) (b+d), pot p A m d (i+j) ≤ mix 1 ((2*d+1:ℝ)*A^d) := by
  have hp : 0 ≤ p := by linarith [hK.low]
  have hq : 0 ≤ 1-p := by linarith [hK.high]
  have ha := hK.pos
  have hf := pool_nn hp hq m d
  have hs : ∑ j ∈ Icc (b-d) (b+d), pool p (1-p) m d (i+j) ≤ 1 := by
    apply (sum_le_sum_of_subset_of_nonneg
      (show Icc (b-d) (b+d) ⊆ range (b+d+1) from fun _ h =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)) (fun _ _ _ => hf _)).trans
    simpa using pool_sum hp hq m d i (b+d)
  apply (summed _ _ (fun _ _ => hf _) (pow_nonneg ha _) hs).trans
  apply PlaneMix.mono (by norm_num) (by positivity) le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (Icc (b-d) (b+d)).card ≤ 2*d+1 by rw [Nat.card_Icc]; omega)

theorem prefixBound (hK : Window p δ A K d) (L a b m : ℕ) :
    (∑ i ∈ range (K+1), ∑ j ∈ range (L+1),
      (K.choose i:ℝ) * (L.choose j:ℝ) * reserve p δ A K L a b d m K i L j) ≤
    (2*d+1:ℝ)*mix 1 ((2*d+1:ℝ)*A^d) := by
  let S := Icc (a-d) (a+d)
  let T := Icc (b-d) (b+d)
  calc
    _ ≤ ∑ i ∈ range (K+1), (if i ∈ S then (1:ℝ) else 0) * mix 1 ((2*d+1:ℝ)*A^d) := by
      apply sum_le_sum
      intro i _
      have hs : (∑ j ∈ range (L+1), (if j ∈ T then (1:ℝ) else 0)*pot p A m d (i+j)) ≤
          mix 1 ((2*d+1:ℝ)*A^d) := by
        simp only [ite_mul,one_mul,zero_mul,← sum_filter]
        apply le_trans _ (sumPot hK m i b)
        exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
          (fun _ _ _ => pot_nn _ _ _ _ _)
      apply le_trans _ (mul_le_mul_of_nonneg_left hs
        (show 0 ≤ if i ∈ S then (1:ℝ) else 0 by split <;> norm_num))
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      simp only [reserve,ite_eq_left (by omega : K+L ≤ K+L+d),
        show K+L+d-(K+L) = d by omega]
      have he := mul_le_mul (weighted p δ K a d i) (weighted p δ L b d j)
        (mul_nonneg (by positivity) (mass_nn _ _ _ _ _ _ _)) (by split <;> norm_num)
      dsimp [S,T]
      linarith only [mul_le_mul_of_nonneg_right he (pot_nn p A m d (i+j))]
    _ ≤ _ := by
      rw [← sum_mul,sum_boole]
      apply mul_le_mul_of_nonneg_right _ (mix_nn _ _)
      have h := card_le_card (show (range (K+1)).filter (· ∈ S) ⊆ S from
        fun _ hj => (mem_filter.mp hj).2)
      have he : S.card ≤ 2*d+1 := by unfold S; rw [Nat.card_Icc]; omega
      exact_mod_cast h.trans he

open Oscillatory

def InPlane (n K L a b d m : ℕ) (p δ : ℝ) (x : Cell) :=
  let k := x.1
  let i := x.2.1
  let j := x.2.2
  K ≤ k ∧ L ≤ n-k ∧ a ≤ i ∧ i ≤ a+d ∧ b ≤ j ∧ j ≤ b+d ∧
    i+j=m ∧ |(i:ℝ)-k*p| ≤ δ*K ∧ |(j:ℝ)-((n-k:ℕ):ℝ)*p| ≤ δ*L

theorem plane {n : ℕ} (hn : n = K+L+d)
    (hK : Window p δ A K d) (hL : Window p δ A L d)
    (t : Tree) (E : Finset Cell) (he : ∀ x ∈ E, InPlane n K L a b d m p δ x) :
    ∑ x ∈ E, fraction t n x ≤ (2*d+1:ℝ)*mix 1 ((2*d+1:ℝ)*A^d) := by
  unfold fraction
  rw [cellsLinear]
  apply le_trans _ (prefixBound hK L a b m)
  apply from_prefix (good hK hL a b m)
  · intro k i l j _ _ hk hl
    by_cases h : 0 < cellsPay n E k i l j
    · obtain ⟨hf,hw⟩ := cellsMem h
      have h' := he _ hw
      simp only [InPlane, show n-k=l by omega] at h'
      obtain ⟨_,_,u,v,w,z,hm,hi,hj⟩ := h'
      have hp : 0 ≤ p := by linarith [hK.low]
      have hq : p ≤ 1 := by linarith [hK.high]
      have e := terminal hp hq (by omega : k ≤ K+d) u v hi
      have f := terminal hp hq (by omega : l ≤ L+d) w z hj
      apply le_trans (cellsUpper ..)
      simp [reserve,mass,e,f,show k+l=K+L+d by omega,pot,hm,pool,mix_one]
    · exact (le_of_not_gt h).trans (reserve_nn ..)
  · intro k i l j h
    unfold cellsPay
    split
    next g =>
      have e := he _ g.2
      simp only [InPlane] at e
      have := g.1
      omega
    next => rfl

def penalty (R : ℝ) := PlaneStep.C*(2*R+33)

theorem window {R : ℝ} (hp : 1/20 ≤ p) (hp' : p ≤ 19/20) (hδ : 0 ≤ δ)
    (hd : 1 ≤ d) (hK : d^2 ≤ K) (hr : (d:ℝ)*δ^2 ≤ R) :
    Window p δ (Real.exp (penalty R/d)) K d := by
  have h1 : d ≤ K := (Nat.le_self_pow (by decide) _).trans hK
  have h2 : 1 ≤ K := hd.trans h1
  refine ⟨hp,hp',hδ,h2,h1,?_⟩
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (d:ℝ)^2 ≤ K := by exact_mod_cast hK
  have hdk : (d:ℝ) ≤ K := by exact_mod_cast h1
  have h0 : 0 < (d:ℝ) := by linarith
  have h0' : 0 < (K:ℝ) := by linarith
  have hx : (2*(d:ℝ)+2)/K ≤ 4/d := by
    rw [div_le_div_iff₀ h0' h0]
    nlinarith
  have hy : (d:ℝ)*((2*(d:ℝ)+2)/K)^2 ≤ 16 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) h0.le).trans
    field_simp
    linarith
  have hz : (d:ℝ)*(1/(K:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ h0']
    linarith
  have h : (d:ℝ)*((δ+(2*d+2)/K)^2+1/K) ≤ 2*R+33 := by
    linarith only [hr,hy,hz,mul_nonneg h0.le (sq_nonneg (δ-(2*(d:ℝ)+2)/K))]
  apply le_trans _ (Real.add_one_le_exp _)
  unfold factor penalty
  rw [add_comm 1]
  apply add_le_add_left
  rw [le_div_iff₀ h0]
  linarith only [mul_le_mul_of_nonneg_left h PlaneStep.C_pos.le]

/-- Uniform bound O_R(d^(5/4)). The rates may differ on the natural
    d^(-1/2) scale and the policy is unrestricted. -/
theorem uniform {n : ℕ} {R : ℝ} (hn : n = K+L+d)
    (hp : 1/20 ≤ p) (hp' : p ≤ 19/20) (hδ : 0 ≤ δ)
    (hd : 1 ≤ d) (hK : d^2 ≤ K) (hL : d^2 ≤ L) (hr : (d:ℝ)*δ^2 ≤ R)
    (t : Tree) (E : Finset Cell) (he : ∀ x ∈ E, InPlane n K L a b d m p δ x) :
    (∑ x ∈ E, fraction t n x)^4 ≤ (2*d+1:ℝ)^5 * Real.exp (penalty R) := by
  have ht := plane hn (window hp hp' hδ hd hK hr) (window hp hp' hδ hd hL hr) t E he
  have h0 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0.ne'] at ht
  have hn' : 0 ≤ ∑ x ∈ E, fraction t n x := sum_nonneg (fun x _ => fractionNonneg ..)
  apply (pow_le_pow_left₀ hn' ht 4).trans
  rw [mul_pow,mix,one_mul,one_mul,show 4 = 2*2 by rfl,pow_mul,pow_mul (Real.sqrt _),
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end Plane
