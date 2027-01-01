import Cutoffs
import TapeSymmetry

/-! Endpoint split costs and dyadic coverage for all remaining terminals. -/
noncomputable section
namespace SmallSplit
open Oscillatory Realize Comparison IntegerCounts Finset SplitScale Cutoffs

def small (N r : ℕ) := (cells N).filter fun u =>
  (u.1:ℝ) < 2*P r^840 ∨ ((N-u.1:ℕ):ℝ) < 2*P r^840

variable {N D r : ℕ} {R : Pair D} {u : Cell}

theorem mem_small :
    u ∈ small N r ↔ u ∈ cells N ∧
      ((u.1:ℝ) < 2*P r^840 ∨ ((N-u.1:ℕ):ℝ) < 2*P r^840) := mem_filter

theorem cost (hp : eligible N R) (tree : Tape.Tree) (r : ℕ) :
    TapeSymmetry.mass N R tree (small N r) ≤ 4*P r^840 := by
  let M : ℕ := 2*(2^r)^840
  have hm : (M:ℝ) = 2*P r^840 := by simp only [M,P,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  let K := (range M).image (fun i : ℕ => (i:ℤ)) ∪ (range M).image (fun i => ((N-i:ℕ):ℤ))
  have hk (x) (hx : x ∈ (small N r).image embed) : x.1 ∈ K := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hc,hv⟩ := mem_small.mp hv
    rw [← hm] at hv
    have hn := (TapeSymmetry.valid hc).1
    apply mem_union.mpr
    rcases hv with h|h
    · exact Or.inl (mem_image.mpr ⟨v.1,mem_range.mpr (by exact_mod_cast h),rfl⟩)
    · exact Or.inr (mem_image.mpr ⟨N-v.1,mem_range.mpr (by exact_mod_cast h),
        by simp only [embed,Nat.sub_sub_self hn]⟩)
  have hb := mass_by_splits hp _ K hk
  rw [sum_image (Set.injOn_of_injective embed_inj)] at hb
  have hc : K.card ≤ M+M := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (card_range _).le)
      (card_image_le.trans (card_range _).le)
  refine le_trans ?_ ((hb.trans (Nat.cast_le.mpr hc)).trans ?_)
  · exact sum_le_sum fun x _ => mul_le_of_le_one_left (abs_nonneg _) (fractionLeOne tree N x)
  · rw [Nat.cast_add,hm]
    exact le_of_eq (by ring)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D r : ℕ} {P : Pair D}, eligible N P → Chosen N r →
      ∀ tree, TapeSymmetry.mass N P tree (small N r) ≤ C*(N:ℝ)^((6:ℝ)/7) := by
  refine ⟨4*2^856,by positivity,?_⟩
  intro N D r R hp h tree
  apply (cost hp tree r).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.one (by decide : 840 ≤ 856)).trans
    h.size) (by norm_num)

private theorem dyadic {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hn : m < N) :
    ∃ i < N, H N i ^ 2 ≤ (m:ℝ) ∧ (m:ℝ) < 2*H N i ^ 2 := by
  have hN : 0 < N := by omega
  have h : H N (N-1) ^ 2 ≤ (m:ℝ) := by
    rw [H,Real.sq_sqrt (by positivity),Nat.sub_add_cancel hN]
    apply le_trans _ hm
    exact (div_le_one (by positivity)).mpr
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le)
  have hx : ∃ i, H N i ^ 2 ≤ (m:ℝ) := ⟨N-1,h⟩
  refine ⟨Nat.find hx,?_,Nat.find_spec hx,?_⟩
  · exact (Nat.find_min' hx h).trans_lt (by omega)
  · cases hi : Nat.find hx with
    | zero =>
      rw [H,Real.sq_sqrt (by positivity),pow_one,mul_div_cancel₀ _ (by norm_num)]
      exact_mod_cast hn
    | succ i =>
      have hv : (m:ℝ) < H N i ^ 2 :=
        lt_of_not_ge (Nat.find_min hx (show i < Nat.find hx by omega))
      rw [H,Real.sq_sqrt (by positivity)] at hv ⊢
      rw [pow_succ _ (i+1),show ∀ x y : ℝ, 2 * (x / (y * 2)) = x/y from fun x y => by ring]
      exact hv

theorem outside (h : Chosen N r) (hu : u ∈ cells N) (hs : u ∉ small N r) :
    ∃ i ∈ rows N r, H N i ^ 2 ≤ ((min u.1 (N-u.1):ℕ):ℝ) ∧
      ((min u.1 (N-u.1):ℕ):ℝ) < 2*H N i ^ 2 := by
  have hm : 2*P r^840 ≤ ((min u.1 (N-u.1):ℕ):ℝ) := by
    rw [Nat.cast_min]
    rw [mem_small,not_and] at hs
    obtain ⟨h₁,h₂⟩ := not_or.mp (hs hu)
    exact le_min (not_lt.mp h₁) (not_lt.mp h₂)
  have h₁ : 1 ≤ ((min u.1 (N-u.1):ℕ):ℝ) :=
    le_trans (by linarith only [one_le_pow₀ (n:=840) h.one]) hm
  have h₂ : 1 ≤ min u.1 (N-u.1) := by exact_mod_cast h₁
  obtain ⟨i,hi,hl,hh⟩ := dyadic h₁ (show min u.1 (N-u.1) < N by omega)
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,hl,hh⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by unfold H; positivity)
  rw [← pow_mul]
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp (hm.trans hh.le)

end SmallSplit

