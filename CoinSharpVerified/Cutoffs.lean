import RegularCost

/-! Explicit loss parameters for the regular-rate upper bound.
The toss budget N lies between powers (P/2)^1000 and P^1000. -/
noncomputable section
namespace Cutoffs
open Real SplitScale Finset AngularCount

def P (r : ℕ) : ℝ := 2^r
def Chosen (N r : ℕ) := 2 ≤ P r ∧ (N:ℝ) ≤ P r ^ 1000 ∧ (P r/2)^1000 ≤ (N:ℝ)
def rows (N r : ℕ) := (range N).filter (fun i => P r ^ 420 ≤ H N i)

variable {N r i : ℕ}

private theorem near (hN : 0 < N) (k : ℕ) (hk : k ≠ 0) :
    ∃ r : ℕ, ((2:ℝ)^k)^r ≤ N ∧ (N:ℝ) < ((2:ℝ)^k)^(r+1) :=
  exists_nat_pow_near (show 1 ≤ (N:ℝ) by exact_mod_cast hN)
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hk)

private theorem choose_aux (hN : 0 < N) (k : ℕ) (hk : k ≠ 0) :
    ∃ r, 2 ≤ P r ∧ (N:ℝ) ≤ P r ^ k ∧ (P r / 2)^k ≤ (N:ℝ) := by
  obtain ⟨r,hl,hh⟩ := near hN k hk
  refine ⟨r+1,?_,?_,?_⟩
  · exact le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_ne_zero _)
  · rw [P,←pow_mul,mul_comm,pow_mul]
    exact hh.le
  · rw [P,pow_succ _ r,mul_div_cancel_right₀ _ (by norm_num),←pow_mul,mul_comm,pow_mul]
    exact hl

theorem choose (hN : 0 < N) : ∃ r, Chosen N r := choose_aux hN 1000 (by decide)

theorem Chosen.one (h : Chosen N r) : 1 ≤ P r := le_trans (by norm_num) h.1

theorem Chosen.size (h : Chosen N r) :
    P r ^ 856 ≤ 2^856 * (N:ℝ)^((6:ℝ)/7) := by
  have hr : 1 ≤ P r/2 := by linarith [h.1]
  have hp : 0 < P r/2 := zero_lt_one.trans_le hr
  have he : (P r/2)^856 ≤ ((P r/2)^1000)^((6:ℝ)/7) := by
    rw [←rpow_natCast_mul hp.le,← rpow_natCast _ 856]
    apply Real.rpow_le_rpow_of_exponent_le hr
    norm_num
  have hw := he.trans (Real.rpow_le_rpow (by positivity) h.2.2 (by norm_num))
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm] at hw
  exact hw

theorem Chosen.height (h : Chosen N r) (i : ℕ) : H N i ≤ P r ^ 500 := by
  have hp := zero_lt_one.trans_le h.one
  apply Real.sqrt_le_iff.mpr
  rw [←pow_mul]
  exact ⟨by positivity,(div_le_self (by positivity : (0:ℝ) ≤ N)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans h.2.1⟩

theorem Chosen.membership (h : Chosen N r) (hi : i ∈ rows N r) :
    i < (large N 10000).card ∧ P r ^ 420 ≤ H N i := by
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  refine ⟨?_,hh⟩
  rw [←mem_range,←large_eq]
  refine mem_filter.mpr ⟨hi,le_trans ?_ hh⟩
  apply le_trans (b:=(2:ℝ)^20) (by norm_num [AlignedCube.L])
  exact (pow_le_pow_right₀ (by norm_num) (by decide : 20 ≤ 420)).trans
    (pow_le_pow_left₀ (by norm_num) h.1 _)

theorem Chosen.count (h : Chosen N r) : ((rows N r).card:ℝ) ≤ 1000*P r := by
  have hb : rows N r ⊆ range (1000*r) := by
    intro i hi
    have hh : 1 ≤ H N i := (one_le_pow₀ h.one).trans (h.membership hi).2
    have hm : (2:ℝ)^(i+1) ≤ (N:ℝ) := by
      have hs : 1 ≤ (N:ℝ)/2^(i+1) := Real.one_le_sqrt.mp hh
      exact (one_le_div (by positivity)).mp hs
    have h₁ := hm.trans h.2.1
    rw [P,←pow_mul,mul_comm] at h₁
    exact mem_range.mpr ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h₁)
  have hs := card_le_card hb
  rw [card_range] at hs
  unfold P
  exact_mod_cast hs.trans (Nat.mul_le_mul_left 1000 (Nat.lt_two_pow_self (n:=r)).le)

theorem Chosen.scale (h : Chosen N r) (hi : i ∈ rows N r) :
    P r ^ 419 ≤ H N i / P r ∧ H N i / P r ≤ P r ^ 500 := by
  have hp := zero_lt_one.trans_le h.one
  rw [le_div_iff₀ hp,←pow_succ]
  exact ⟨(h.membership hi).2,(div_le_self (by unfold H; positivity) h.one).trans (h.height i)⟩


structure Settings (N r i j : ℕ) : Prop where
  pos : 0 < H N i/P r
  lo : 1700 / √(H N i/P r) ≤ tau j
  hi : tau j ≤ 3400 / √(H N i/P r)
  small : tau j ≤ 1/16
  count : (j:ℝ) ≤ 500*P r

theorem Chosen.lower (h : Chosen N r) (hi : i ∈ rows N r) :
    54400 ≤ √(H N i/P r) := by
  rw [le_sqrt (by norm_num) (by
    have hp := h.one
    unfold H
    positivity)]
  apply le_trans _ (h.scale hi).1
  apply le_trans (b:=(2:ℝ)^32) (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) (by decide : 32 ≤ 419)).trans
    (pow_le_pow_left₀ (by norm_num) h.1 _)

theorem Chosen.settings (h : Chosen N r) (hi : i ∈ rows N r) :
    ∃ j, Settings N r i j := by
  have hl := h.lower hi
  have hs : 0 < H N i/P r := (sqrt_pos.mp (by linarith))
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ √(H N i/P r)/1700 by linarith) (by norm_num : (1:ℝ) < 2)
  have hw : (2:ℝ)^j ≤ H N i/P r :=
    (hj.trans (by linarith : √(H N i/P r)/1700 ≤ √(H N i/P r))).trans
      (by nlinarith [sq_sqrt hs.le])
  have hm := hw.trans (h.scale hi).2
  rw [P,←pow_mul] at hm
  have hj₁ := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hm
  have hn : (r:ℝ) ≤ P r := by unfold P; exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have he : tau j ≤ 3400 / √(H N i/P r) := by
    rw [tau,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ] at hj'
    linarith
  refine ⟨j,hs,?_,he,he.trans ?_,?_⟩
  · rw [tau,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have h₁ : (j:ℝ) ≤ r*500 := by exact_mod_cast hj₁
    linarith

theorem Chosen.angles (h : Chosen N r) :
    ∃ A : ℕ → ℕ, ∀ i ∈ rows N r, Settings N r i (A i) := by
  classical
  exact ⟨fun i => if hi : i ∈ rows N r then (h.settings hi).choose else 0,
    fun i hi => by simp only [dite_eq_left hi]; exact (h.settings hi).choose_spec⟩

theorem Settings.edge {j : ℕ} (h : Settings N r i j) :
    128 ≤ H N i * tau j ^ 2 ∧ H N i * tau j ^ 2 ≤ 3400^2 * P r := by
  have hp : 0 < P r := by unfold P; positivity
  have hs := h.pos
  have hz := SmoothPartition.tau_pos j
  have hl := (div_le_iff₀ (by positivity)).mp h.lo
  have hh := (le_div_iff₀ (by positivity)).mp h.hi
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  have hv := pow_le_pow_left₀ (by norm_num) hl 2
  rw [mul_pow,sq_sqrt hs.le,←mul_div_assoc,div_le_iff₀ hp] at hu
  rw [mul_pow,sq_sqrt hs.le,←mul_div_assoc,le_div_iff₀ hp] at hv
  have h₁ : 1 ≤ P r := by unfold P; exact one_le_pow₀ (by norm_num)
  constructor <;> linarith


theorem Chosen.gain (h : Chosen N r) (hi : i ∈ rows N r) :
    H N i ^ 2 / (H N i / P r)^((1:ℝ)/3) ≤ P r ^ 834 := by
  have hp := zero_lt_one.trans_le h.one
  have hh : 0 < H N i := zero_lt_one.trans_le (valid (by decide) (h.membership hi).1).1.one
  have hs := div_pos hh hp
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [div_pow,← Real.rpow_mul_natCast hs.le,show (1:ℝ)/3*(↑(3:ℕ):ℝ)=1 by norm_num,
    Real.rpow_one,←pow_mul,←pow_mul,show 2*3 = 5+1 by decide,pow_succ,
    div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ hh.ne']
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (h.height i) 5) hp.le)
  rw [←pow_mul,←pow_succ]
  exact pow_le_pow_right₀ h.one (by decide)

theorem Chosen.regular {A : ℕ → ℕ} (h : Chosen N r) (hi : i ∈ rows N r)
    (ha : Settings N r i (A i)) :
    H N i ^ 2 * RegularCost.loss N i (fun _ => r) A ≤ 500 * P r ^ 837 := by
  have hp := zero_lt_one.trans_le h.one
  have hh : 0 < H N i := zero_lt_one.trans_le (valid (by decide) (h.membership hi).1).1.one
  have hs : SectorBridge.scale N (fun _ => r) i = H N i / P r := rfl
  rw [RegularCost.loss,hs,div_div_eq_mul_div,mul_div_cancel_left₀ _ hh.ne']
  calc
    _ = ((A i:ℝ)*P r^2) * (H N i ^ 2 / (H N i / P r)^((1:ℝ)/3)) := by ring
    _ ≤ (500*P r*P r^2) * P r ^ 834 :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha.count (sq_nonneg _)) (h.gain hi)
        (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc (500*P r),←pow_add,mul_assoc,←pow_succ']

theorem Chosen.smallError (h : Chosen N r) :
    ((N:ℝ)+1)^4 / P r ^ 10000 ≤ 16 := by
  have hp := zero_lt_one.trans_le h.one
  rw [div_le_iff₀ (by positivity)]
  have hb := one_le_pow₀ (n:=1000) h.one
  have he := pow_le_pow_left₀ (by positivity)
    (by linarith only [hb,h.2.1] : (N:ℝ)+1 ≤ 2*P r ^ 1000) 4
  rw [mul_pow,←pow_mul] at he
  exact he.trans (mul_le_mul (by norm_num) (pow_le_pow_right₀ h.one (by decide))
    (by positivity) (by norm_num))

theorem Settings.price {j : ℕ} (h : Settings N r i j) :
    tau j ^ ((3:ℝ)/4) ≤ 3400 / (H N i/P r)^((1:ℝ)/3) := by
  have hs := h.pos
  have ht := SmoothPartition.tau_pos j
  apply le_trans (b:=tau j ^ ((2:ℝ)/3))
  · exact Real.rpow_le_rpow_of_exponent_ge ht (by linarith [h.small]) (by norm_num)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [div_pow,← Real.rpow_mul_natCast hs.le,← Real.rpow_mul_natCast ht.le,
    show (1:ℝ)/3*(↑(3:ℕ):ℝ)=1 by norm_num,show (2:ℝ)/3*(↑(3:ℕ):ℝ)=2 by norm_num,
    Real.rpow_one,Real.rpow_two,le_div_iff₀ hs]
  have hh := pow_le_pow_left₀ (by positivity)
    ((le_div_iff₀ (by positivity)).mp h.hi) 2
  rw [mul_pow,sq_sqrt hs.le] at hh
  exact hh.trans (by norm_num)

end Cutoffs
