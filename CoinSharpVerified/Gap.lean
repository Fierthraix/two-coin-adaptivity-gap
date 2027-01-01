import Decay

/-! A literal supremum of ratios over finite mixing laws of arbitrary support size. -/
noncomputable section
namespace Gap
open Realize Score Comparison Steering Finset
variable {n D : ℕ}

def best (n : ℕ) (P : Pair D) : ℝ :=
  (range (n+1)).sup' (by simp) (fixed n P)

theorem bound (P : Pair D) {k : ℕ} (hk : k ≤ n) : fixed n P k ≤ best n P :=
  le_sup' (fixed n P) (mem_range.mpr (by omega))

theorem winner (n : ℕ) (P : Pair D) :
    ∃ k ≤ n, best n P = fixed n P k := by
  obtain ⟨k,h,e⟩ := exists_mem_eq_sup' (show (range (n+1)).Nonempty by simp) (fixed n P)
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp h),e⟩

theorem pos {P : Pair D} (h : eligible n P) : 0 < best n P := by
  obtain ⟨k,hk,hv⟩ := h
  exact hv.trans_le (bound P hk)

theorem leOpt (F : Table) (t : Policy n) (s : S) (hs : s.valid) :
    leaves F t s.i (s.k-s.i) s.j (s.l-s.j) ≤ opt F n s := by
  induction t generalizing s with
  | leaf => exact le_rfl
  | first _ _ hl hr =>
    rw [opt]
    apply le_max_of_le_left
    have h := add_le_add (hl _ (validNext hs true 0 (by decide)))
      (hr _ (validNext hs true 1 le_rfl))
    unfold S.valid at hs
    simpa [leaves,S.next,show s.k+1-s.i=s.k-s.i+1 by omega] using h
  | second _ _ hl hr =>
    rw [opt]
    apply le_max_of_le_right
    have h := add_le_add (hl _ (validNext hs false 0 (by decide)))
      (hr _ (validNext hs false 1 le_rfl))
    unfold S.valid at hs
    simpa [leaves,S.next,show s.l+1-s.j=s.l-s.j+1 by omega] using h

def ratios (n : ℕ) : Set ℝ :=
  {r | ∃ (D : ℕ) (P : Pair D), eligible n P ∧ r = opt (tv P) n start / best n P}

/-- Supremal optimal transcript TV divided by the optimal fixed-split TV. -/
def C (n : ℕ) : ℝ := sSup (ratios n)

def split (F : Table) (k l a b c d : ℕ) :=
  roll (fun i j => roll (F i j) l c d) k a b

theorem split_nn {F : Table} (h : ∀ i j s u, 0 ≤ F i j s u) (k l a b c d : ℕ) :
    0 ≤ split F k l a b c d :=
  roll_nn _ (fun _ _ => roll_nn _ (h _ _) _ _ _) _ _ _

theorem split1 (F : Table) (k l a b c d : ℕ) :
    split F (k+1) l a b c d = split F k l a (b+1) c d + split F k l (a+1) b c d := rfl

theorem split2 (F : Table) (k l a b c d : ℕ) :
    split F k (l+1) a b c d = split F k l a b c (d+1) + split F k l a b (c+1) d := by
  simp only [split,roll,roll_sum]

theorem treeSum {F : Table} (h : ∀ i j s u, 0 ≤ F i j s u) (t : Policy n) (a b c d : ℕ) :
    leaves F t a b c d ≤ ∑ k ∈ range (n+1), split F k (n-k) a b c d := by
  induction t generalizing a b c d with
  | leaf => simp [leaves,split,roll]
  | @first m t u ht hu =>
    rw [leaves,sum_range_succ']
    apply (add_le_add (ht _ _ _ _) (hu _ _ _ _)).trans
    rw [← sum_add_distrib]
    simp only [Nat.add_sub_add_right,split1]
    exact le_add_of_nonneg_right (split_nn h _ _ _ _ _ _)
  | @second m t u ht hu =>
    rw [leaves,sum_range_succ]
    apply (add_le_add (ht _ _ _ _) (hu _ _ _ _)).trans
    rw [← sum_add_distrib]
    apply le_add_of_le_of_nonneg _ (split_nn h _ _ _ _ _ _)
    apply sum_le_sum
    intro k hk
    have hkm := mem_range.mp hk
    rw [show m+1-k=m-k+1 by omega,split2]

theorem splitTV (P : Pair D) (k l : ℕ) :
    split (tv P) k l 0 0 0 0 = cost (diff P) k l / 2 := by
  unfold split cost tv
  simp only [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,roll_mul]

theorem endpoints (n : ℕ) (P : Pair D) : fixed n P 0 = 0 ∧ fixed n P n = 0 := by
  have hl (i j : ℕ) : diff P i j 0 0 = 0 := by
    simp only [diff,law,word,pow_zero,mul_one,← sum_mul,P.rows,sub_self]
  have hr (i j : ℕ) : diff P 0 0 i j = 0 := by
    unfold diff law
    rw [sum_comm, sum_comm (f := fun i j => P.ν i j * _ * _)]
    simp only [word,pow_zero,mul_one,← sum_mul,P.cols,sub_self]
  have hz (r a b : ℕ) : roll (fun _ _ => 0) r a b = 0 := by
    induction r generalizing a b with
    | zero => rfl
    | succ _ ih => simp [roll,ih]
  simp [fixed,cost,roll,hl,hr,hz]

theorem crude (hn : 2 ≤ n) : (n:ℝ)-1 ∈ upperBounds (ratios n) := by
  rintro _ ⟨D,P,hp,rfl⟩
  obtain ⟨t,ht⟩ := achieve (tv P) n start ⟨le_rfl,le_rfl⟩
  apply (div_le_iff₀ (pos hp)).mpr
  rw [ht]
  have h := treeSum (F:=tv P) (fun _ _ _ _ => by unfold tv; positivity) t 0 0 0 0
  apply h.trans
  simp only [splitTV]
  change ∑ k ∈ range (n+1), fixed n P k ≤ _
  have he := endpoints n P
  rw [sum_range_succ,he.2,add_zero]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [hm,sum_range_succ',(endpoints _ P).1,add_zero]
  apply (sum_le_sum (fun k (hk : k ∈ range m) =>
    bound P (show k+1 ≤ m+1 by have := mem_range.mp hk; omega))).trans
  simp

theorem realizeSplit (F : Table) (k l : ℕ) :
    ∃ t : Policy (k+l), ∀ a b c d, leaves F t a b c d = split F k l a b c d := by
  induction k with
  | zero =>
    induction l with
    | zero => exact ⟨.leaf,fun _ _ _ _ => rfl⟩
    | succ l ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨.second t t, fun a b c d => by simp only [leaves,ht,split2]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    rw [Nat.succ_add]
    exact ⟨.first t t, fun a b c d => by simp only [leaves,ht,split1]⟩

theorem fixedOpt (P : Pair D) {k : ℕ} (hk : k ≤ n) :
    fixed n P k ≤ opt (tv P) n start := by
  obtain ⟨t,ht⟩ := realizeSplit (tv P) k (n-k)
  have h := leOpt (tv P) t start ⟨le_rfl,le_rfl⟩
  change leaves (tv P) t 0 0 0 0 ≤ _ at h
  rw [ht,splitTV,Nat.add_sub_of_le hk] at h
  exact h

theorem possible (hn : 2 ≤ n) : ∃ P : Pair n, eligible n P := by
  let F : Table := fun _ b _ d => if b=0 ∧ d=0 then 1 else 0
  have hf : Coherent n F := by constructor <;> intro a b c d _ _ <;> simp [F]
  obtain ⟨P,x,hx,he⟩ := correctedPair F hf
  refine ⟨P,1,by omega,?_⟩
  have h1 := (he 1 0 (n-1) 0 (by omega) (by omega)).2 (by omega) (by omega)
  have hu : 0 < |diff P 1 0 (n-1) 0| := by
    unfold diff
    simp only [F, and_self, ite_true,abs_one,mul_one] at h1
    linarith
  apply half_pos
  apply hu.trans_le
  apply le_trans _ (roll_point _ (fun _ _ => roll_nn _ (fun _ _ => abs_nonneg _) _ _ _)
    _ _ _ 1 0 (by omega) (by omega) (by omega))
  exact roll_point _ (fun _ _ => abs_nonneg _) _ _ _ (n-1) 0 (by omega) (by omega) (by omega)

theorem one (hn : 2 ≤ n) : Witness n 1 := by
  obtain ⟨P,hp⟩ := possible hn
  obtain ⟨t,ht⟩ := achieve (tv P) n start ⟨le_rfl,le_rfl⟩
  refine ⟨P,t,hp,fun k hk => ?_⟩
  rw [one_mul]
  exact (fixedOpt P hk).trans ht.le

theorem le_C (hn : 2 ≤ n) {b : ℝ} (hw : Witness n b) : b ≤ C n := by
  obtain ⟨P,t,hp,h⟩ := hw
  obtain ⟨k,hk,he⟩ := winner n P
  apply le_trans _ (le_csSup (s:=ratios n) ⟨_,crude hn⟩
    (show opt (tv P) n start / best n P ∈ ratios n from ⟨n,P,hp,rfl⟩))
  rw [le_div_iff₀ (pos hp),he]
  exact (h _ hk).trans (leOpt _ t start ⟨le_rfl,le_rfl⟩)

theorem upper_iff (hn : 2 ≤ n) {B : ℝ} (hb : 0 ≤ B) :
    C n ≤ B ↔ Upper n B := by
  constructor
  · intro h d P hp t
    obtain ⟨k,hk,he⟩ := winner n P
    refine ⟨k,hk,?_⟩
    have hl := (le_csSup (s:=ratios n) ⟨_,crude hn⟩
      (show opt (tv P) n start / best n P ∈ ratios n from ⟨d,P,hp,rfl⟩)).trans h
    rw [div_le_iff₀ (pos hp),he] at hl
    exact (leOpt _ t start ⟨le_rfl,le_rfl⟩).trans hl
  · intro h
    obtain ⟨P,hp⟩ := possible hn
    apply csSup_le (s:=ratios n) ⟨_,n,P,hp,rfl⟩
    rintro _ ⟨d,Q,hq,rfl⟩
    obtain ⟨t,ht⟩ := achieve (tv Q) n start ⟨le_rfl,le_rfl⟩
    obtain ⟨k,hk,hu⟩ := h d Q hq t
    rw [div_le_iff₀ (pos hq),ht]
    exact hu.trans (mul_le_mul_of_nonneg_left (bound Q hk) hb)

def c : ℝ := min Decay.lowerConstant (1 / ((1000:ℝ)^14)^(6/7:ℝ))

theorem c_pos : 0 < c :=
  lt_min Decay.lowerConstant_pos (by positivity)

theorem allBudgets (hn : 2 ≤ n) : Witness n (c * (n:ℝ)^(6/7:ℝ)) := by
  have step (a b : ℝ) (h : a ≤ b) (hw : Witness n b) : Witness n a := by
    obtain ⟨P,t,hp,ht⟩ := hw
    refine ⟨P,t,hp,fun k hk => ?_⟩
    exact (mul_le_mul_of_nonneg_right h (div_nonneg (roll_nn _
      (fun _ _ => roll_nn _ (fun _ _ => abs_nonneg _) _ _ _) _ _ _) (by norm_num))).trans (ht k hk)
  by_cases h : 1000^14 ≤ n
  · exact step _ _ (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (Decay.lower n h)
  apply step _ _ _ (one hn)
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (n:ℝ)^(6/7:ℝ))).trans
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (le_of_not_ge h)) (by norm_num)

/-- Unconditional bounds for the actual supremum. -/
theorem bounds (hn : 2 ≤ n) : c * (n:ℝ)^(6/7:ℝ) ≤ C n ∧ C n ≤ (n:ℝ)-1 := by
  obtain ⟨P,hp⟩ := possible hn
  exact ⟨le_C hn (allBudgets hn),csSup_le (s:=ratios n) ⟨_,n,P,hp,rfl⟩ (crude hn)⟩

theorem lower : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 2 ≤ n → b * (n:ℝ)^(6/7:ℝ) ≤ C n :=
  ⟨c,c_pos,fun _ hn => (bounds hn).1⟩

/-- In particular the supremum eventually exceeds every real bound. -/
theorem beyond (B : ℝ) : ∃ N : ℕ, ∀ n ≥ N, B < C n := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((|B|/c)^7)
  refine ⟨m+2,fun n hn => ?_⟩
  have hc := c_pos
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by linarith
  have h : |B|/c < (n:ℝ)^(6/7:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (7:ℕ) ≠ 0)).mp
    rw [show ((n:ℝ)^(6/7:ℝ))^7 = (n:ℝ)^6 by simpa using Dyadic.root_seven hp 6]
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    exact hm.trans_le (hmn.trans (le_self_pow₀ h1 (by decide : (6:ℕ) ≠ 0)))
  apply lt_of_lt_of_le _ (bounds (n:=n) (by omega)).1
  rw [mul_comm]
  exact (le_abs_self _).trans_lt ((div_lt_iff₀ hc).mp h)

end Gap
