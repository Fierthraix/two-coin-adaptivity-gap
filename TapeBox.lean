import Tape
noncomputable section
namespace Tape
open Finset

/-- A nonnegative upper estimate on the sum over all leaves, valid
    after at least K and L tosses on the respective tapes. -/
structure Super (K L : ℕ) (w : Pay) : Prop where
  nn : ∀ k i l j, K ≤ k → L ≤ l → i ≤ k → j ≤ l → 0 ≤ w k i l j
  fst : ∀ k i l j, K ≤ k → L ≤ l → i ≤ k → j ≤ l →
    w (k+1) i l j + w (k+1) (i+1) l j ≤ w k i l j
  snd : ∀ k i l j, K ≤ k → L ≤ l → i ≤ k → j ≤ l →
    w k i (l+1) j + w k i (l+1) (j+1) ≤ w k i l j

theorem control {w g : Pay} (h : Super 0 0 w)
    (hw : ∀ k i l j, i ≤ k → j ≤ l → g k i l j ≤ w k i l j)
    (t : Tree) (k i l j : ℕ) (hi : i ≤ k) (hj : j ≤ l) :
    total g t k i l j ≤ w k i l j := by
  induction t generalizing k i l j with
  | leaf => exact hw _ _ _ _ hi hj
  | first u v hu hv =>
    apply le_trans _ (h.fst k i l j (by omega) (by omega) hi hj)
    exact add_le_add (hu _ _ _ _ (by omega) hj) (hv _ _ _ _ (by omega) hj)
  | second u v hu hv =>
    apply le_trans _ (h.snd k i l j (by omega) (by omega) hi hj)
    exact add_le_add (hu _ _ _ _ hi (by omega)) (hv _ _ _ _ hi (by omega))

def inside (a b d : ℕ) (k i : ℕ) := k ≤ a ∧ a ≤ k+d ∧ b ≤ i ∧ i ≤ b+d

instance (a b d k i : ℕ) : Decidable (inside a b d k i) := by
  unfold inside; infer_instance

def boxPay (K L a b d : ℕ) : Pay := fun k i l j =>
  if inside K a d k i ∧ inside L b d l j then inv k i * inv l j else 0

theorem box (K L a b d : ℕ) (t : Tree) :
    total (boxPay K L a b d) t 0 0 0 0 ≤ ((2:ℝ)*d+1)^2 := by
  let S := Icc a (a+2*d)
  let T := Icc b (b+2*d)
  let w : Pay := fun k i l j => budget S K k i * budget T L l j
  have h : Super 0 0 w := by
    constructor
    · intro k i l j _ _ _ _
      exact mul_nonneg (budget_nn _ _ _ _) (budget_nn _ _ _ _)
    · intro k i l j _ _ _ _
      unfold w
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (budget_decr _ _ _ _) (budget_nn _ _ _ _)
    · intro k i l j _ _ _ _
      unfold w
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (budget_decr _ _ _ _) (budget_nn _ _ _ _)
  have he (k i l j : ℕ) (hi : i ≤ k) (hj : j ≤ l) :
      boxPay K L a b d k i l j ≤ w k i l j := by
    unfold boxPay inside
    split
    · apply mul_le_mul _ _ (inv_nn _ _) (budget_nn _ _ _ _)
      · exact budget_lb _ _ _ _ hi (by omega) (fun u hu hv => mem_Icc.mpr (by omega))
      · exact budget_lb _ _ _ _ hj (by omega) (fun u hu hv => mem_Icc.mpr (by omega))
    · exact h.nn _ _ _ _ (by omega) (by omega) hi hj
  apply le_trans (control h he t 0 0 0 0 le_rfl le_rfl)
  apply le_trans (mul_le_mul (budget_start S K) (budget_start T L)
    (budget_nn _ _ _ _) (by positivity))
  simp [S,T,Nat.card_Icc,sq,show a+2*d+1-a=2*d+1 by omega,show b+2*d+1-b=2*d+1 by omega]

def swap (w : Pay) : Pay := fun k i l j => w l j k i

theorem Super.swap {K L : ℕ} {w : Pay} (h : Super K L w) : Super L K (Tape.swap w) :=
  ⟨fun k i l j hl hk hi hj => h.nn l j k i hk hl hj hi,
   fun k i l j hl hk hi hj => h.snd l j k i hk hl hj hi,
   fun k i l j hl hk hi hj => h.fst l j k i hk hl hj hi⟩

def extend (K : ℕ) (w : Pay) : Pay := fun k i l j =>
  if K ≤ k then w k i l j else extSum (fun u => w K u l j) (K-k) i

theorem extend_eq (K : ℕ) (w : Pay) (k i l j : ℕ) (hk : k ≤ K) :
    extend K w k i l j = extSum (fun u => w K u l j) (K-k) i := by
  unfold extend
  split
  · have : K = k := by omega
    subst k
    simp [extSum]
  · rfl

theorem Super.extend {K L : ℕ} {w : Pay} (h : Super K L w) :
    Super 0 L (Tape.extend K w) := by
  have e (k i l j : ℕ) (hk : k < K) :
      Tape.extend K w k i l j = Tape.extend K w (k+1) i l j +
        Tape.extend K w (k+1) (i+1) l j := by
    rw [extend_eq _ _ k _ _ _ hk.le,extend_eq _ _ (k+1) _ _ _ hk,
      extend_eq _ _ (k+1) _ _ _ hk,show K-k=K-(k+1)+1 by omega,extSum]
  constructor
  · intro k i l j _ hl hi hj
    unfold Tape.extend
    split
    next hk => exact h.nn _ _ _ _ hk hl hi hj
    next =>
      rw [binom]
      apply sum_nonneg
      intro r hr
      rw [mem_range] at hr
      exact mul_nonneg (by positivity) (h.nn _ _ _ _ le_rfl hl (by omega) hj)
  · intro k i l j _ hl hi hj
    by_cases hk : k < K
    · exact (e k i l j hk).ge
    · simp only [Tape.extend,ite_eq_left (by omega : K ≤ k+1),ite_eq_left (by omega : K ≤ k)]
      exact h.fst _ _ _ _ (by omega) hl hi hj
  · intro k i l j _ hl hi hj
    unfold Tape.extend
    split
    next hk => exact h.snd _ _ _ _ hk hl hi hj
    next =>
      rw [binom,binom,binom,← sum_add_distrib]
      apply sum_le_sum
      intro r hr
      rw [mem_range] at hr
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h.snd _ _ _ _ le_rfl hl (by omega) hj) (by positivity)

theorem from_prefix {K L : ℕ} {w g : Pay} (h : Super K L w)
    (hw : ∀ k i l j, i ≤ k → j ≤ l → K ≤ k → L ≤ l → g k i l j ≤ w k i l j)
    (hz : ∀ k i l j, k < K ∨ l < L → g k i l j = 0) (t : Tree) :
    total g t 0 0 0 0 ≤ ∑ i ∈ range (K+1), ∑ j ∈ range (L+1),
      (K.choose i:ℝ) * (L.choose j:ℝ) * w K i L j := by
  have h' := h.swap.extend.swap.extend
  have e (k i l j : ℕ) (hi : i ≤ k) (hj : j ≤ l) :
      g k i l j ≤ extend K (swap (extend L (swap w))) k i l j := by
    by_cases a : k < K ∨ l < L
    · rw [hz k i l j a]
      exact h'.nn _ _ _ _ (by omega) (by omega) hi hj
    · simp only [extend, swap,ite_eq_left (by omega : K ≤ k),ite_eq_left (by omega : L ≤ l)]
      exact hw _ _ _ _ hi hj (by omega) (by omega)
  apply le_trans (control h' e t 0 0 0 0 le_rfl le_rfl)
  rw [extend_eq _ _ _ _ _ _ (Nat.zero_le _),binom]
  simp only [zero_add,Nat.sub_zero,swap,extend_eq _ _ _ _ _ _ (Nat.zero_le _),
    binom,mul_sum,← mul_assoc]
  exact le_rfl

end Tape
