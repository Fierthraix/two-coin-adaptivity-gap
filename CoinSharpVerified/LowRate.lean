import PrefixDefect
import TapeSymmetry

/-! A small empirical first-tape rate costs at most 1 + 3AN + 2H_N.
The weight is one for i ≤ Ak and decays like (Ak+1)/(i+1) above it.
The deletion identity charges each change of split to the first-tape
head branch and to the small increase of the weight itself. -/
noncomputable section
namespace LowRate
open Finset Realize Comparison IntegerCounts Oscillatory TapeSymmetry
open PrefixDefect Score
open scoped Real

variable {A : ℝ} {N D k i : ℕ} {P : Pair D}

def gate (A : ℝ) (k i : ℕ) := min 1 ((A*k+1)/(i+1:ℝ))

theorem gate_nn (hA : 0 ≤ A) (k i : ℕ) : 0 ≤ gate A k i := by
  unfold gate; positivity

theorem gate_one (hi : (i:ℝ) ≤ A*k) : gate A k i = 1 :=
  min_eq_left ((one_le_div (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith only [hi]))

theorem gate_next (hA : 0 ≤ A) (k i j : ℕ) (hi : i ≤ j) :
    gate A (k+1) j ≤ gate A k i + A := by
  unfold gate
  rw [← min_add_add_right]
  apply le_min
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right hA)
  · apply (min_le_right _ _).trans
    have h₁ : (i:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi 1
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) h₁).trans
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith only [mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) i)]

def weighted (A : ℝ) (P : Pair D) : Table := fun a b c d =>
  gate A (a+b) a * tv P a b c d

def charge (A : ℝ) (P : Pair D) : Table := fun a b c d =>
  A * (tv P a (b+1) c d + tv P (a+1) b c d) +
  2 * gate A (a+b) a * tv P (a+1) b c d

theorem tv_nn (P : Pair D) (a b c d : ℕ) : 0 ≤ tv P a b c d := by
  unfold tv; positivity

theorem law_step (P : Pair D) (a b c d : ℕ) :
    diff P a (b+1) c d + diff P (a+1) b c d =
      diff P a b c (d+1) + diff P a b (c+1) d := by
  simp only [diff,law,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [word,pow_succ]
  ring

theorem tv_step (P : Pair D) (a b c d : ℕ) :
    tv P a (b+1) c d + tv P (a+1) b c d ≤
      tv P a b c (d+1) + tv P a b (c+1) d + 2*tv P (a+1) b c d := by
  have h₁ := abs_sub (diff P a b c (d+1)+diff P a b (c+1) d) (diff P (a+1) b c d)
  rw [← law_step,add_sub_cancel_right,law_step] at h₁
  have h₂ := abs_add_le (diff P a b c (d+1)) (diff P a b (c+1) d)
  unfold tv
  linarith only [h₁,h₂]

theorem good (hA : 0 ≤ A) (P : Pair D) : Good (weighted A P) (charge A P) := by
  constructor
  · intro a b c d
    exact mul_nonneg (gate_nn hA _ _) (tv_nn _ _ _ _ _)
  · intro a b c d
    unfold charge
    have h₁ := tv_nn P a (b+1) c d
    have h₂ := tv_nn P (a+1) b c d
    have h₃ := gate_nn hA (a+b) a
    positivity
  · intro a b c d
    have h₁ := mul_le_mul_of_nonneg_right (gate_next hA (a+b) a a le_rfl) (tv_nn P a (b+1) c d)
    have h₂ := mul_le_mul_of_nonneg_right (gate_next hA (a+b) a (a+1) (by omega)) (tv_nn P (a+1) b c d)
    have h₃ := mul_le_mul_of_nonneg_left (tv_step P a b c d) (gate_nn hA (a+b) a)
    simp only [weighted,charge,y,show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
    linarith only [h₁,h₂,h₃]

theorem sum_tv (P : Pair D) (k l : ℕ) : sumXY (tv P) k l = fixed (k+l) P k := by
  rw [fixed,show k+l-k=l by omega,cost,sumXY]
  unfold tv
  simp only [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹,roll_mul]

theorem sum_first (P : Pair D) (k l : ℕ) :
    sumXY (fun a b c d => tv P a (b+1) c d + tv P (a+1) b c d) k l =
    sumXY (tv P) (k+1) l := by
  simp only [sumXY,roll_sum]
  rw [← roll_sum]
  exact roll_step (fun a b => roll (tv P a b) l 0 0) k 0 0

theorem choose_step (hA : 0 ≤ A) (k i : ℕ) :
    (k.choose i:ℝ)*gate A k i ≤
      (A+1/(k+1:ℝ))*((k+1).choose (i+1):ℝ) := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) (Nat.add_one_mul_choose_eq k i)
  push_cast at he
  apply (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) ((A*k+1)/(i+1:ℝ)))
    (Nat.cast_nonneg (α:=ℝ) (k.choose i))).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_assoc,← he]
  rw [← mul_assoc (A+1/((k:ℝ)+1)) ((k:ℝ)+1)]
  apply (mul_comm _ _).le.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_mul,one_div,inv_mul_cancel₀ (by positivity)]
  linarith only [hA]

theorem sum_head (hA : 0 ≤ A) (P : Pair D) (k l : ℕ) :
    sumXY (fun a b c d => gate A (a+b) a * tv P (a+1) b c d) k l ≤
      (A+1/(k+1:ℝ)) * sumXY (tv P) (k+1) l := by
  let f := fun i j => roll (tv P i j) l 0 0
  have hf (i j : ℕ) : 0 ≤ f i j := roll_nn _ (tv_nn _ _ _) _ _ _
  change roll (fun a b => roll (fun c d => gate A (a+b) a * tv P (a+1) b c d) l 0 0)
    k 0 0 ≤ (A+1/(k+1:ℝ)) * roll f (k+1) 0 0
  rw [rollFormula,rollFormula,sum_range_succ' _ (k+1),mul_add]
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hf _ _))))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hm : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [roll_mul,Nat.add_sub_of_le hm,show k+1-(i+1)=k-i by omega,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (choose_step hA k i) (hf _ _)

theorem sum_charge (hA : 0 ≤ A) (P : Pair D) (k l : ℕ) :
    sumXY (charge A P) k l ≤ (3*A+2/(k+1:ℝ))*fixed (k+1+l) P (k+1) := by
  have he : sumXY (charge A P) k l =
      A * sumXY (fun a b c d => tv P a (b+1) c d + tv P (a+1) b c d) k l +
      2 * sumXY (fun a b c d => gate A (a+b) a * tv P (a+1) b c d) k l := by
    unfold charge
    simp only [sumXY,mul_assoc,roll_sum,roll_mul]
  rw [he,sum_first,← sum_tv]
  rw [show (2:ℝ)/(k+1:ℝ) = 2*(1/(k+1:ℝ)) by ring]
  linarith only [sum_head hA P k l]

theorem budget (hA : 0 ≤ A) (N : ℕ) (P : Pair D) (tree : Tape.Tree) :
    (∑ z ∈ cells N, fraction tree N z * countWeight (weighted A P) N z) ≤
      (1+3*A*N+2*∑ k ∈ range N, 1/(k+1:ℝ))*best N P := by
  apply ((good hA P).adaptive N tree).trans
  have hg : sumXY (weighted A P) 0 N ≤ best N P := by
    have he : sumXY (weighted A P) 0 N = sumXY (tv P) 0 N := by
      unfold weighted
      simp only [sumXY,roll,gate_one (A:=A) (k:=0) (i:=0) (by simp),zero_add,one_mul]
    rw [he,sum_tv,zero_add]
    exact fixed_le P (Nat.zero_le N)
  have he (k : ℕ) (hk : k ∈ range N) :
      sumXY (charge A P) k (N-1-k) ≤ (3*A+2/(k+1:ℝ))*best N P := by
    have hk' := mem_range.mp hk
    apply (sum_charge hA P k (N-1-k)).trans
    rw [show k+1+(N-1-k) = N by omega]
    exact mul_le_mul_of_nonneg_left (fixed_le P hk') (by positivity)
  apply (add_le_add hg (sum_le_sum he)).trans
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have he' : (∑ k ∈ range N, 2/(k+1:ℝ)) = 2*∑ k ∈ range N, 1/(k+1:ℝ) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [he']
  exact le_of_eq (by ring)

theorem cutoff (hA : 0 ≤ A) (hp : eligible N P) (tree : Tape.Tree)
    {E : Finset Cell} (he : E ⊆ cells N)
    (ht : ∀ z ∈ E, firstRate z ≤ A) :
    mass N P tree E ≤ 1+3*A*N+2*∑ k ∈ range N, 1/(k+1:ℝ) := by
  have hg (z : Cell) (hz : z ∈ E) :
      |U N P (embed z)| * best N P = countWeight (weighted A P) N z := by
    obtain ⟨k,i,j⟩ := z
    obtain ⟨hk,hi,_⟩ := valid (he hz)
    change k ≤ N at hk
    change i ≤ k at hi
    have hrate : (i:ℝ)/k ≤ A := ht (k,i,j) hz
    have hl : (i:ℝ) ≤ A*k := by
      by_cases hk' : k=0
      · have hi' : i=0 := by omega
        simp [hi',hk']
      · exact (div_le_iff₀ (show 0 < (k:ℝ) by positivity)).mp hrate
    rw [abs_U hp hk,div_mul_cancel₀ _ (best_pos hp).ne']
    simp only [countWeight,weighted,Nat.add_sub_of_le hi,gate_one hl,one_mul]
  apply le_of_mul_le_mul_right _ (best_pos hp)
  apply le_trans _ (budget hA N P tree)
  rw [mass,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun z =>
    fraction tree N z * countWeight (weighted A P) N z) he ?_)
  · apply sum_le_sum
    intro z hz
    rw [mul_assoc,hg z hz]
  · intro z _ _
    apply mul_nonneg (fractionNonneg tree N z)
    unfold countWeight
    exact mul_nonneg (by positivity) ((good hA P).cost _ _ _ _)

theorem harmonic_le (N : ℕ) :
    (∑ k ∈ range N, 1/(k+1:ℝ)) ≤ 2*√(N:ℝ) := by
  have he (k : ℕ) : 1/(k+1:ℝ) ≤ 2*(√((k+1:ℕ):ℝ)-√(k:ℝ)) := by
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have hl : (k:ℝ) ≤ (k:ℝ)+1 := by linarith
    have hr := Real.sqrt_le_sqrt hl
    have hv : √((k:ℝ)+1) ≤ (k:ℝ)+1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [sq_nonneg (k:ℝ),hk]⟩
    have hd : (√((k:ℝ)+1)-√(k:ℝ))*(√((k:ℝ)+1)+√(k:ℝ)) = 1 := by
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt hk]
      ring
    rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ (by positivity)]
    linarith only [hd,mul_le_mul_of_nonneg_left
      (by linarith only [hr,hv] : √((k:ℝ)+1)+√(k:ℝ) ≤ 2*((k:ℝ)+1)) (sub_nonneg.mpr hr)]
  apply (sum_le_sum (s:=range N) (fun k _ => he k)).trans
  rw [← mul_sum,sum_range_sub (fun k => √(k:ℝ))]
  simp

theorem sqrt_bound (hA : 0 ≤ A) (hp : eligible N P) (tree : Tape.Tree)
    {E : Finset Cell} (he : E ⊆ cells N)
    (ht : ∀ z ∈ E, firstRate z ≤ A) :
    mass N P tree E ≤ 1+3*A*N+4*√(N:ℝ) := by
  apply (cutoff hA hp tree he ht).trans
  linarith only [harmonic_le N]

theorem power {C : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hp : eligible N P)
    (tree : Tape.Tree) {E : Finset Cell} (he : E ⊆ cells N)
    (ht : ∀ z ∈ E, firstRate z ≤ C*(N:ℝ)^((-1:ℝ)/7)) :
    mass N P tree E ≤ (5+3*C)*(N:ℝ)^((6:ℝ)/7) := by
  have h₀ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₁ : 0 < (N:ℝ) := by linarith only [h₀]
  have h₂ : 1 ≤ (N:ℝ)^((6:ℝ)/7) := Real.one_le_rpow h₀ (by norm_num)
  have h₃ : √(N:ℝ) ≤ (N:ℝ)^((6:ℝ)/7) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h₀ (by norm_num)
  have h₄ : (N:ℝ)^((-1:ℝ)/7)*(N:ℝ) = (N:ℝ)^((6:ℝ)/7) := by
    rw [show (6:ℝ)/7 = (-1:ℝ)/7 + 1 by norm_num,Real.rpow_add h₁,Real.rpow_one]
  apply (sqrt_bound (by positivity) hp tree he ht).trans
  rw [show 3*(C*(N:ℝ)^((-1:ℝ)/7))*(N:ℝ) = 3*C*((N:ℝ)^((-1:ℝ)/7)*(N:ℝ)) by ring,h₄]
  linarith only [h₂,h₃]

theorem sixth (hN : 1 ≤ N) (hp : eligible N P) (tree : Tape.Tree)
    {E : Finset Cell} (he : E ⊆ cells N)
    (ht : ∀ z ∈ E, firstRate z ≤ (N:ℝ)^((-1:ℝ)/7)) :
    mass N P tree E ≤ 8*(N:ℝ)^((6:ℝ)/7) := by
  simpa only [show (5:ℝ)+3*1=8 by norm_num] using
    power (C:=1) zero_le_one hN hp tree he (by simpa only [one_mul] using ht)

def boundary (N : ℕ) (z : Cell) :=
  min (min (firstRate z) (1-firstRate z))
    (min (secondRate N z) (1-secondRate N z))

theorem to_first (hA : 0 ≤ A) {z : Cell} (hz : z ∈ cells N)
    (ht : boundary N z ≤ A) : ∃ o, firstRate (orient N o z) ≤ A := by
  by_cases hk : 0 < z.1
  · by_cases hl : z.1 < N
    · obtain ⟨sw,f,hs⟩ := TapeSymmetry.sort hz hk hl
      exact ⟨(sw,f,false),hs.1.le.trans ht⟩
    · refine ⟨(true,false,false),?_⟩
      change (z.2.2:ℝ) / ((N-z.1:ℕ):ℝ) ≤ A
      simpa only [Nat.sub_eq_zero_of_le (le_of_not_gt hl),Nat.cast_zero,div_zero] using hA
  · refine ⟨(false,false,false),?_⟩
    change (z.2.1:ℝ) / (z.1:ℝ) ≤ A
    simpa only [show z.1=0 by omega,Nat.cast_zero,div_zero] using hA

theorem boundary_power {C : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hp : eligible N P)
    (tree : Tape.Tree) {E : Finset Cell} (he : E ⊆ cells N)
    (ht : ∀ z ∈ E, boundary N z ≤ C*(N:ℝ)^((-1:ℝ)/7)) :
    mass N P tree E ≤ 8*((5+3*C)*(N:ℝ)^((6:ℝ)/7)) := by
  let G := (cells N).filter fun z => firstRate z ≤ C*(N:ℝ)^((-1:ℝ)/7)
  apply cover_uniform (G:=G) hp tree he
  · intro z hz
    obtain ⟨o,ho⟩ := to_first (by positivity) (he hz) (ht z hz)
    exact ⟨o,mem_filter.mpr ⟨orient_mem o (he hz),ho⟩⟩
  · intro Q hQ t
    exact power hC hN hQ t (filter_subset _ _) fun _ hx => (mem_filter.mp hx).2

end LowRate
