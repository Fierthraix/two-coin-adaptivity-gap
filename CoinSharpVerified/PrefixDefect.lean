import IntegerCounts

/-! An absolute-word majorant for arbitrary adaptive tape policies.
If the cost of the two first-tape children exceeds that of the second-tape
children by at most e per word pair, then all adaptive policies are
controlled by the all-second budget plus one fixed sum of e per split. -/
noncomputable section
namespace PrefixDefect
open Realize Score Tape Finset Oscillatory

def x (g : Table) (s : ℕ) : Table :=
  fun a b c d => roll (fun i j => g i j c d) s a b

def y (g : Table) : Table :=
  fun a b c d => g a b c (d+1) + g a b (c+1) d

def sumXY (g : Table) (k l : ℕ) : ℝ :=
  roll (fun a b => roll (g a b) l 0 0) k 0 0

def envelope (g e : Table) : ℕ → Table
  | 0 => g
  | s+1 => fun a b c d => y (envelope g e s) a b c d + x e s a b c d

structure Good (g e : Table) : Prop where
  cost : ∀ a b c d, 0 ≤ g a b c d
  error : ∀ a b c d, 0 ≤ e a b c d
  step : ∀ a b c d, g a (b+1) c d + g (a+1) b c d ≤ y g a b c d + e a b c d

variable {g e : Table}

theorem Good.nn (h : Good g e) (s a b c d : ℕ) : 0 ≤ envelope g e s a b c d := by
  induction s generalizing c d with
  | zero => exact h.cost a b c d
  | succ s ih =>
    exact add_nonneg (add_nonneg (ih c (d+1)) (ih (c+1) d))
      (roll_nn _ (fun i j => h.error i j c d) s a b)

theorem Good.snd (h : Good g e) (s a b c d : ℕ) :
    envelope g e s a b c (d+1) + envelope g e s a b (c+1) d ≤
    envelope g e (s+1) a b c d :=
  le_add_of_nonneg_right (roll_nn _ (fun i j => h.error i j c d) s a b)

theorem Good.fst (h : Good g e) (s a b c d : ℕ) :
    envelope g e s a (b+1) c d + envelope g e s (a+1) b c d ≤
    envelope g e (s+1) a b c d := by
  induction s generalizing c d with
  | zero => exact h.step a b c d
  | succ s ih =>
    have h₁ := ih c (d+1)
    have h₂ := ih (c+1) d
    simp only [envelope,y,x,roll] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

def pay (g : Table) (N : ℕ) : Pay :=
  fun k i l j => if k+l=N then g i (k-i) j (l-j) else 0

theorem beyond (g : Table) (N : ℕ) (tree : Tree) (k i l j : ℕ) (h : N < k+l) :
    total (pay g N) tree k i l j = 0 := by
  induction tree generalizing k i l j with
  | leaf => simp [total,pay,ne_of_gt h]
  | first t u ht hu | second t u ht hu =>
    simp only [total]
    rw [ht _ _ _ _ (by omega),hu _ _ _ _ (by omega),add_zero]

theorem Good.bound (h : Good g e) (N : ℕ) (tree : Tree) (s a b c d : ℕ)
    (hh : a+b+c+d+s=N) :
    total (pay g N) tree (a+b) a (c+d) c ≤ envelope g e s a b c d := by
  induction tree generalizing s a b c d with
  | leaf =>
    rw [total,pay]
    split
    next he =>
      rw [show s=0 by omega,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      exact le_rfl
    next => exact h.nn _ _ _ _ _
  | first t u ht hu =>
    simp only [total]
    cases s with
    | zero =>
      rw [beyond _ _ _ _ _ _ _ (by omega),beyond _ _ _ _ _ _ _ (by omega),add_zero]
      exact h.nn _ _ _ _ _
    | succ s =>
      apply le_trans _ (h.fst s a b c d)
      rw [show a+b+1=a+(b+1) by omega]
      apply add_le_add (ht s a (b+1) c d (by omega))
      rw [show a+(b+1)=a+1+b by omega]
      exact hu s (a+1) b c d (by omega)
  | second t u ht hu =>
    simp only [total]
    cases s with
    | zero =>
      rw [beyond _ _ _ _ _ _ _ (by omega),beyond _ _ _ _ _ _ _ (by omega),add_zero]
      exact h.nn _ _ _ _ _
    | succ s =>
      apply le_trans _ (h.snd s a b c d)
      rw [show c+d+1=c+(d+1) by omega]
      apply add_le_add (ht s a b c (d+1) (by omega))
      rw [show c+(d+1)=c+1+d by omega]
      exact hu s a b (c+1) d (by omega)

theorem commute (g : Table) (k l c d : ℕ) :
    roll (x g k 0 0) l c d = roll (fun a b => roll (g a b) l c d) k 0 0 := by
  induction l generalizing c d with
  | zero => rfl
  | succ l ih => simp only [roll,ih,roll_sum]

theorem roll_step (f : Score.Line) (l c d : ℕ) :
    roll (fun i j => f i (j+1) + f (i+1) j) l c d = roll f (l+1) c d := by
  induction l generalizing c d with
  | zero => rfl
  | succ l ih =>
    simp only [roll,ih]

theorem formula (g e : Table) (s l : ℕ) :
    roll (envelope g e s 0 0) l 0 0 =
      sumXY g 0 (s+l) + ∑ k ∈ range s, sumXY e k (s+l-1-k) := by
  induction s generalizing l with
  | zero => simp [envelope,sumXY,roll]
  | succ s ih =>
    change roll (fun c d => y (envelope g e s) 0 0 c d + x e s 0 0 c d) l 0 0 = _
    rw [roll_sum]
    unfold y
    rw [roll_step,ih,commute,sum_range_succ]
    rw [show s+1+l=s+(l+1) by omega,show s+(l+1)-1-s=l by omega,add_assoc (sumXY g 0 _)]
    rfl

theorem exact_pay (g : Table) (N : ℕ) (tree : Tree) (k i l j : ℕ)
    (hi : i ≤ k) (hj : j ≤ l) :
    (∑ z ∈ cells N, total (cellPay N z) tree k i l j * countWeight g N z) =
      total (pay g N) tree k i l j := by
  induction tree generalizing k i l j with
  | leaf =>
    by_cases h : k+l=N
    · have hm : (k,i,j) ∈ cells N := by
        simp only [cells,mem_filter,mem_product,mem_range]
        omega
      rw [sum_eq_single_of_mem (k,i,j) hm]
      · simp only [total,cellPay,pay,h,and_self,ite_true,countWeight,show N-k=l by omega]
        have hk : 0 < (k.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
        have hl : 0 < (l.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
        unfold Tape.inv
        field_simp
      · intro z _ hz
        simp [total,cellPay,Ne.symm hz]
    · simp [total,pay,cellPay,h]
  | first t u ht hu | second t u ht hu =>
    simp only [total,add_mul,sum_add_distrib]
    rw [ht _ _ _ _ (by omega) (by omega),hu _ _ _ _ (by omega) (by omega)]

/-- The fixed all-second payoff plus the sum of positive defect bounds
at the preceding layer controls the absolute payoff for any decision tree. -/
theorem Good.adaptive (h : Good g e) (N : ℕ) (tree : Tree) :
    (∑ z ∈ cells N, fraction tree N z * countWeight g N z) ≤
      sumXY g 0 N + ∑ k ∈ range N, sumXY e k (N-1-k) := by
  unfold fraction
  rw [exact_pay _ _ _ _ _ _ _ le_rfl le_rfl]
  apply (h.bound N tree N 0 0 0 0 (by omega)).trans
  exact (formula g e N 0).le

end PrefixDefect
