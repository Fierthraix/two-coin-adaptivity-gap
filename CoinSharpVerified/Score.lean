import Realize
import Mathlib.Tactic.Linarith

/-! Total variation for fixed splits and full adaptive trees.
    The budgets are exact. The two branches at each toss are tail and head. -/
noncomputable section
namespace Score
open Realize

abbrev Line := ℕ → ℕ → ℝ

def roll (f : Line) : ℕ → Line
  | 0 => f
  | k+1 => fun a b => roll f k a (b+1) + roll f k (a+1) b

theorem roll_le (f g : Line) (k a b : ℕ)
    (h : ∀ i j, i+j = a+b+k → f i j ≤ g i j) :
    roll f k a b ≤ roll g k a b := by
  induction k generalizing a b with
  | zero => exact h a b (by omega)
  | succ k ih =>
    rw [roll, roll]
    exact add_le_add (ih _ _ (fun i j e => h i j (by omega)))
      (ih _ _ (fun i j e => h i j (by omega)))

theorem roll_sum (f g : Line) (k a b : ℕ) :
    roll (fun i j => f i j + g i j) k a b = roll f k a b + roll g k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [roll, ih]; ring

theorem roll_mul (f : Line) (x : ℝ) (k a b : ℕ) :
    roll (fun i j => x * f i j) k a b = x * roll f k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [roll, ih]; ring

theorem roll_nn (f : Line) (h : ∀ i j, 0 ≤ f i j) (k a b : ℕ) :
    0 ≤ roll f k a b := by
  induction k generalizing a b with
  | zero => exact h _ _
  | succ k ih => rw [roll]; exact add_nonneg (ih _ _) (ih _ _)

theorem roll_point (f : Line) (h : ∀ i j, 0 ≤ f i j) (k a b i j : ℕ)
    (hi : a ≤ i) (hj : b ≤ j) (he : i+j = a+b+k) :
    f i j ≤ roll f k a b := by
  induction k generalizing a b with
  | zero => rw [show a=i by omega, show b=j by omega, roll]
  | succ k ih =>
    rw [roll]
    by_cases hb : b < j
    · exact (ih a (b+1) hi hb (by omega)).trans (le_add_of_nonneg_right (roll_nn f h _ _ _))
    · exact (ih (a+1) b (by omega) hj (by omega)).trans
        (le_add_of_nonneg_left (roll_nn f h _ _ _))

theorem roll_atom (x : ℝ) (k a b : ℕ) :
    roll (fun i _ => if i=0 then x else 0) k a b = if a=0 then x else 0 := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [roll, ih]

theorem roll_mass (f : Line) (k a b : ℕ)
    (h : ∀ i j, i+j < a+b+k → f i j = f (i+1) j + f i (j+1)) :
    |f a b| ≤ roll (fun i j => |f i j|) k a b := by
  induction k generalizing a b with
  | zero => exact le_rfl
  | succ k ih =>
    rw [roll, h a b (by omega), add_comm (f _ _)]
    apply (abs_add_le _ _).trans
    exact add_le_add (ih _ _ (fun i j e => h i j (by omega)))
      (ih _ _ (fun i j e => h i j (by omega)))

def cost (F : Table) (k l : ℕ) : ℝ :=
  roll (fun i j => roll (fun s t => |F i j s t|) l 0 0) k 0 0

def flip (F : Table) : Table := fun a b c d => F c d a b

theorem exchange (F : Table) (k l : ℕ) :
    cost (flip F) l k = cost F k l := by
  suffices h : ∀ c d, roll (fun s t => roll (fun i j => |F i j s t|) k 0 0) l c d =
      roll (fun i j => roll (fun s t => |F i j s t|) l c d) k 0 0 from h 0 0
  induction l with
  | zero => intro c d; rfl
  | succ l ih =>
    intro c d
    simp only [roll, ih, roll_sum]

def erase (F : Table) : Table :=
  fun a b c d => F a b c d - (if c = 0 then F a b 0 0 else 0)

variable {n : ℕ}

/-- Erasing the second marginal costs at most a factor two. -/
theorem eraseCost (F : Table) (k l : ℕ)
    (h : ∀ a b c d, a+b = k → c+d < l → F a b c d = F a b (c+1) d + F a b c (d+1)) :
    cost (erase F) k l ≤ 2 * cost F k l := by
  rw [cost, cost, ← roll_mul]
  apply roll_le
  intro a b hab
  have hs := roll_mass (F a b) l 0 0 (fun i j hij =>
    h a b i j (by omega) (by omega))
  calc
    _ ≤ roll (fun i j => |F a b i j| + if i=0 then |F a b 0 0| else 0) l 0 0 := by
      apply roll_le
      intro i j _
      unfold erase
      split
      · exact abs_sub _ _
      · simp
    _ ≤ _ := by rw [roll_sum, roll_atom, ite_eq_left rfl]; linarith

theorem correction (F : Table) (hf : Coherent n F) (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) :
    cost (correct F) k l ≤ 4 * cost F k l := by
  have e : correct F = flip (erase (flip (erase F))) := by
    funext a b c d
    by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [flip, correct, erase, ha, hc]
    ring
  have s := eraseCost F k l (fun a b c d ab cd => hf.second a b c d (by omega) (by omega))
  have t : cost (erase (flip (erase F))) l k ≤ 2 * cost (flip (erase F)) l k := by
    apply eraseCost
    intro a b c d ab cd
    have u := hf.first c d a b (by omega) (by omega)
    have v := hf.first c d 0 0 (by omega) (by omega)
    unfold flip erase
    split <;> linarith
  rw [exchange] at t
  rw [e, exchange]
  linarith

inductive Policy : ℕ → Type
  | leaf : Policy 0
  | first {m} (t h : Policy m) : Policy (m+1)
  | second {m} (t h : Policy m) : Policy (m+1)

def leaves (f : Table) : {m : ℕ} → Policy m → Table
  | _, .leaf => f
  | _, .first t h => fun a b c d => leaves f t a (b+1) c d + leaves f h (a+1) b c d
  | _, .second t h => fun a b c d => leaves f t a b c (d+1) + leaves f h a b (c+1) d

theorem policy_le (f g : Table) (x : ℝ) {m : ℕ} (t : Policy m) (a b c d : ℕ)
    (h : ∀ i j s u, i+j+s+u = a+b+c+d+m → x * f i j s u ≤ g i j s u) :
    x * leaves f t a b c d ≤ leaves g t a b c d := by
  induction t generalizing a b c d with
  | leaf => exact h a b c d (by omega)
  | first t u ih it | second t u ih it =>
    simp only [leaves, mul_add]
    exact add_le_add (ih _ _ _ _ (fun i j s u e => h i j s u (by omega)))
      (it _ _ _ _ (fun i j s u e => h i j s u (by omega)))

theorem positive_leaf (f : Table) {m : ℕ} (t : Policy m) (a b c d : ℕ)
    (h : 0 < leaves f t a b c d) :
    ∃ i j s u, i+j+s+u = a+b+c+d+m ∧ 0 < f i j s u := by
  induction t generalizing a b c d with
  | leaf => exact ⟨a,b,c,d,by omega,h⟩
  | first t u ih it | second t u ih it =>
    simp only [leaves] at h
    have pos : ∀ x y : ℝ, 0 < x+y → 0 < x ∨ 0 < y := by
      intro x y hx
      by_cases hp : 0 < x
      · exact Or.inl hp
      · exact Or.inr (by linarith)
    rcases pos _ _ h with h₁ | h₁
    · obtain ⟨i,j,s,u,e,hp⟩ := ih _ _ _ _ h₁
      exact ⟨i,j,s,u,by omega,hp⟩
    · obtain ⟨i,j,s,u,e,hp⟩ := it _ _ _ _ h₁
      exact ⟨i,j,s,u,by omega,hp⟩

def diff (P : Pair n) : Table := fun a b c d =>
  law P.x P.μ a b c d - law P.x P.ν a b c d

def tv (P : Pair n) : Table := fun a b c d => |diff P a b c d| / 2

def fixedTV (P : Pair n) (k : ℕ) := cost (diff P) k (n-k) / 2

def adaptiveTV (P : Pair n) (t : Policy n) := leaves (tv P) t 0 0 0 0

def useful (F : Table) : Table := fun a b c d =>
  if 0 < a ∧ 0 < c then |F a b c d| else 0

theorem positiveFixed (P : Pair n) (t : Policy n) (h : 0 < adaptiveTV P t) :
    ∃ k ≤ n, 0 < fixedTV P k := by
  obtain ⟨i,j,s,u,e,hp⟩ := positive_leaf (tv P) t 0 0 0 0 h
  refine ⟨i+j,by omega,?_⟩
  unfold tv at hp
  unfold fixedTV cost
  apply hp.trans_le
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (roll_point _ (fun _ _ => roll_nn _ (fun _ _ => abs_nonneg _) _ _ _)
    _ _ _ i j (by omega) (by omega) (by omega))
  exact roll_point _ (fun _ _ => abs_nonneg _) _ _ _ s u (by omega) (by omega) (by omega)

/-- Fixed cost and useful adaptive score suffice to produce genuine laws.
    In particular the source denominator is strictly positive. -/
theorem transfer (F : Table) (hf : Coherent n F) (t : Policy n)
    (A B : ℝ) (ha : 0 < A) (hb : 0 < B)
    (had : A ≤ leaves (useful F) t 0 0 0 0)
    (hfix : ∀ k ≤ n, cost F k (n-k) ≤ B) :
    ∃ P : Pair n, (∃ k ≤ n, 0 < fixedTV P k) ∧
        ∀ k ≤ n, A * fixedTV P k ≤ 4 * B * adaptiveTV P t := by
  obtain ⟨P,x,hx,h⟩ := correctedPair F hf
  have hl : x*A ≤ adaptiveTV P t := by
    apply (mul_le_mul_of_nonneg_left had hx.le).trans
    apply policy_le
    intro i j s u e
    unfold useful tv diff
    split
    next hv => exact ((h i j s u (by omega) (by omega)).2 hv.1 hv.2).ge
    next => rw [mul_zero]; positivity
  refine ⟨P, positiveFixed P t ((mul_pos hx ha).trans_le hl), ?_⟩
  intro k hk
  have hu : fixedTV P k ≤ 4*x*B := by
    have hr : cost (diff P) k (n-k) ≤ 2*x * cost (correct F) k (n-k) := by
      rw [cost, cost, ← roll_mul]
      apply roll_le
      intro i j e
      rw [← roll_mul]
      apply roll_le
      intro s u e'
      rw [diff, (h i j s u (by omega) (by omega)).1, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < 2*x)]
    have hs := (correction F hf k (n-k) hk (by omega)).trans
      (mul_le_mul_of_nonneg_left (hfix k hk) (by norm_num))
    unfold fixedTV
    linarith [mul_le_mul_of_nonneg_left hs hx.le]
  linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hl hb.le]

end Score
