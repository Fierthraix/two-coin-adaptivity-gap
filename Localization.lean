import TapeDelete
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.Basic

/-!
All-order localization for the deletion equation in §1 of SharpUpper.md.

A jet records actual scaled forward differences on the four elementary
translations.  The proofs are local on a finite box.  In particular no
assumption on a Fourier transform or on powers of the operator is needed.
-/
noncomputable section
namespace Localization
open Finset

abbrev Point := ℤ × ℤ × ℤ
abbrev Dir := Bool × Bool
abbrev Arr := Point → ℝ

/-- The four terms are ordered by the two tapes and then by their counts. -/
def step : Dir → Point
  | (true, true) => (0, 0, 0)
  | (true, false) => (0, 1, 0)
  | (false, true) => (-1, 0, 0)
  | (false, false) => (-1, 0, 1)

def offsets (n : ℕ) : Finset Point :=
  Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n

theorem offsets_card (n : ℕ) : (offsets n).card = (2*n+1)^3 := by
  simp only [offsets, card_product, Int.card_Icc]
  rw [show ((n:ℤ)+1 - (-(n:ℤ))).toNat = 2*n+1 by omega]
  ring

def Near (n : ℕ) (x : Point) (P : Point → Prop) : Prop :=
  ∀ u ∈ offsets n, P (x+u)

variable {n : ℕ} {x : Point} {P : Point → Prop} {H A B : ℝ} {f g : Arr}

theorem Near.here (h : Near n x P) : P x := by
  have h0 : (0:Point) ∈ offsets n := by simp [offsets]
  simpa using h 0 h0

theorem Near.trim (h : Near (n+1) x P) : Near n x P := by
  intro u hu
  apply h
  simp only [offsets, mem_product, mem_Icc] at hu ⊢
  omega

theorem Near.translate (h : Near (n+1) x P) (i : Dir) :
    Near n x (fun y => P (y + step i)) := by
  intro u hu
  rw [add_assoc]
  apply h
  rcases i with ⟨_|_, _|_⟩ <;>
    simp only [offsets, mem_product, mem_Icc, step, Prod.fst_add, Prod.snd_add] at hu ⊢ <;>
    omega

def tr (i : Dir) (f : Arr) : Arr := fun x => f (x + step i)
def diff (H : ℝ) (i : Dir) (f : Arr) : Arr := fun x => H * (tr i f x - f x)

def Jet (H : ℝ) (x : Point) : ℕ → Arr → ℝ → Prop
  | 0, f, A => |f x| ≤ A
  | n+1, f, A => Jet H x n f A ∧
    ∀ i, Jet H x n (tr i f) A ∧ Jet H x n (diff H i f) A

theorem Jet.value (h : Jet H x n f A) : |f x| ≤ A := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih h.1

theorem Jet.nn (h : Jet H x n f A) : 0 ≤ A :=
  (abs_nonneg _).trans h.value

theorem Jet.weaken (h : Jet H x n f A) (hab : A ≤ B) : Jet H x n f B := by
  induction n generalizing f with
  | zero => exact h.value.trans hab
  | succ _ ih => exact ⟨ih h.1, fun i => ⟨ih (h.2 i).1, ih (h.2 i).2⟩⟩

theorem Jet.const (c : ℝ) (hc : |c| ≤ A) : Jet H x n (fun _ => c) A := by
  induction n generalizing c with
  | zero => exact hc
  | succ _ ih =>
    refine ⟨ih _ hc, fun i => ⟨ih _ hc, ?_⟩⟩
    rw [show diff H i (fun _ => c) = (fun _ => 0) by funext y; simp [diff, tr]]
    exact ih 0 (by simpa using (abs_nonneg _).trans hc)

theorem Jet.add (hf : Jet H x n f A) (hg : Jet H x n g B) :
    Jet H x n (fun y => f y + g y) (A+B) := by
  induction n generalizing f g with
  | zero => exact (abs_add_le _ _).trans (add_le_add hf.value hg.value)
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, fun i => ⟨ih (hf.2 i).1 (hg.2 i).1, ?_⟩⟩
    have e : diff H i (fun y => f y + g y) =
        fun y => diff H i f y + diff H i g y := by
      funext y
      simp only [diff, tr]
      ring
    rw [e]
    exact ih (hf.2 i).2 (hg.2 i).2

theorem Jet.mul (hf : Jet H x n f A) (hg : Jet H x n g B) :
    Jet H x n (fun y => f y * g y) (2^n * A * B) := by
  have ha := hf.nn
  have hb := hg.nn
  induction n generalizing f g with
  | zero =>
    simp only [Jet, pow_zero, one_mul, abs_mul]
    exact mul_le_mul hf.value hg.value (abs_nonneg _) ha
  | succ n ih =>
    have bound : (2:ℝ)^n*A*B ≤ 2^(n+1)*A*B := by
      rw [show (2:ℝ)^(n+1)*A*B = 2^n*A*B + 2^n*A*B by ring]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨(ih hf.1 hg.1).weaken bound, fun i =>
      ⟨(ih (hf.2 i).1 (hg.2 i).1).weaken bound, ?_⟩⟩
    have e : diff H i (fun y => f y * g y) =
        fun y => diff H i f y * tr i g y + f y * diff H i g y := by
      funext y
      simp only [diff, tr]
      ring
    rw [e, show (2:ℝ)^(n+1)*A*B = 2^n*A*B + 2^n*A*B by ring]
    exact (ih (hf.2 i).2 (hg.2 i).1).add (ih hf.1 (hg.2 i).2)

theorem Jet.scale (hf : Jet H x n f A) (c : ℝ) (hc : |c| ≤ B) :
    Jet H x n (fun y => c * f y) (B*A) := by
  induction n generalizing f with
  | zero =>
    simp only [Jet, abs_mul]
    exact mul_le_mul hc hf.value (abs_nonneg _) ((abs_nonneg _).trans hc)
  | succ n ih =>
    refine ⟨ih hf.1, fun i => ⟨ih (hf.2 i).1, ?_⟩⟩
    have e : diff H i (fun y => c * f y) = fun y => c * diff H i f y := by
      funext y
      simp only [diff, tr]
      ring
    rw [e]
    exact ih (hf.2 i).2

theorem Jet.congr (hf : Jet H x n f A) (eq : Near n x (fun y => f y = g y)) :
    Jet H x n g A := by
  induction n generalizing f g with
  | zero => simpa only [Jet, eq.here] using hf.value
  | succ n ih =>
    refine ⟨ih hf.1 eq.trim, fun i => ⟨ih (hf.2 i).1 (eq.translate i), ?_⟩⟩
    apply ih (hf.2 i).2
    intro v hv
    simp only [diff, tr, eq.translate i v hv, eq.trim v hv]

/-- An affine function with bounded scaled first differences has all jets. -/
theorem jet_affine (hf : Near n x (fun y => |f y| ≤ A))
    (hd : ∀ i, ∃ c, |c| ≤ A ∧ diff H i f = fun _ => c) :
    Jet H x n f A := by
  induction n generalizing f with
  | zero => exact hf.here
  | succ n ih =>
    refine ⟨ih hf.trim hd, fun i => ⟨ih (hf.translate i) ?_, ?_⟩⟩
    · intro j
      obtain ⟨c, hc, he⟩ := hd j
      refine ⟨c, hc, ?_⟩
      funext y
      have h := congrFun he (y + step i)
      simpa only [diff, tr, add_right_comm y (step i)] using h
    · obtain ⟨c, hc, he⟩ := hd i
      rw [he]
      exact Jet.const c hc

/-- Explicit inverse-affine jet bounds. They need only depend on the order. -/
def invBound : ℕ → ℝ
  | 0 => 1
  | n+1 => invBound n + 2^n * invBound n * invBound n

theorem invBound_pos (n : ℕ) : 0 < invBound n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [invBound]; positivity

theorem jet_inv (hf : Near n x (fun y => 1 ≤ f y))
    (hd : ∀ i, ∃ c, |c| ≤ 1 ∧ diff H i f = fun _ => c) :
    Jet H x n (fun y => (f y)⁻¹) (invBound n) := by
  induction n generalizing f with
  | zero =>
    have h : 1 ≤ f x := hf.here
    change |(f x)⁻¹| ≤ 1
    rw [abs_inv, abs_of_nonneg (zero_le_one.trans h)]
    exact inv_le_one_of_one_le₀ h
  | succ n ih =>
    have ha := invBound_pos n
    have le : invBound n ≤ invBound (n+1) := by
      rw [invBound]
      exact le_add_of_nonneg_right (by positivity)
    have A := ih hf.trim hd
    refine ⟨A.weaken le, fun i => ?_⟩
    have ht : Jet H x n (fun y => (tr i f y)⁻¹) (invBound n) := by
      apply ih (hf.translate i)
      intro j
      obtain ⟨c, hc, he⟩ := hd j
      refine ⟨c, hc, ?_⟩
      funext y
      have h := congrFun he (y + step i)
      simpa only [diff, tr, add_right_comm y (step i)] using h
    refine ⟨ht.weaken le, ?_⟩
    obtain ⟨c, hc, he⟩ := hd i
    have hp := (A.mul ht).scale (-c) (show |-c| ≤ 1 by simpa using hc)
    apply (hp.weaken (show (1:ℝ)*(2^n * invBound n * invBound n) ≤ invBound (n+1) by
      rw [invBound, one_mul]; exact le_add_of_nonneg_left ha.le)).congr
    intro v hv
    have h1 : 1 ≤ f (x+v) := hf.trim v hv
    have h2 : 1 ≤ f (x+v+step i) := hf.translate i v hv
    have h3 : f (x+v) ≠ 0 := by linarith
    have h4 : f (x+v+step i) ≠ 0 := by linarith
    have hc' := congrFun he (x+v)
    simp only [diff, tr] at hc' ⊢
    rw [← hc']
    field_simp
    ring

/-- The operator with an arbitrary frozen row of four weights. -/
def op (w : Dir → ℝ) (f : Arr) : Arr := fun x => ∑ i, w i * tr i f x
def power (w : Dir → ℝ) (n : ℕ) (f : Arr) : Arr := (op w)^[n] f

variable {w : Dir → ℝ}

theorem power_congr (w : Dir → ℝ) (he : Near n x (fun y => f y = g y)) :
    power w n f x = power w n g x := by
  induction n generalizing f g with
  | zero => exact he.here
  | succ n ih =>
    simp only [power, Function.iterate_succ_apply]
    apply ih
    intro v hv
    exact sum_congr rfl (fun i _ => congrArg (w i * ·) (he.translate i v hv))

theorem power_sum (w : Dir → ℝ) (n : ℕ) (g : Dir → Arr) (x : Point) :
    power w n (fun z => ∑ i, g i z) x = ∑ i, power w n (g i) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [power, Function.iterate_succ_apply', op, tr] at ih ⊢
    simp_rw [ih, mul_sum]
    exact sum_comm

theorem power_scaled (w : Dir → ℝ) (n : ℕ) (H : ℝ) (f : Arr) (x : Point) :
    power (fun i => H * w i) n f x = H^n * power w n f x := by
  induction n generalizing x with
  | zero => simp [power]
  | succ n ih =>
    simp only [power, Function.iterate_succ_apply', op, tr] at ih ⊢
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih, pow_succ]
    ring

theorem op_translate (w : Dir → ℝ) (i : Dir) (g : Arr) (x : Point) :
    op w (tr i g) x = op w g (x + step i) := by
  apply sum_congr rfl
  intro j _
  simp only [tr, add_right_comm x (step j)]

/-- One application of the operator propagates an amplitude by differences
    and zeroth-order error coefficients. -/
def next (H : ℝ) (w : Dir → ℝ) (E : Dir → Arr) (f : Arr) (i : Dir) : Arr :=
  fun y => w i * diff H i f y + f y * E i y

theorem decompose (E : Dir → Arr) (f g : Arr)
    (he : H * op w g x = ∑ i, E i x * tr i g x) :
    op (fun i => H * w i) (fun y => f y * g y) x =
      ∑ i, next H w E f i x * tr i g x := by
  simp only [op, tr] at he
  simp only [op, next, diff, tr, add_mul, sum_add_distrib]
  simp_rw [mul_assoc (f x) (E _ x)]
  rw [← mul_sum, ← he, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def cost (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 4 * cost B n * (1 + 2^n * B)

theorem cost_pos (n : ℕ) (hb : 0 ≤ B) : 0 < cost B n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [cost]; positivity

/-- Every order of localization. The only structural equation on the data is
    the *first*-order approximate deletion identity on a finite neighborhood. -/
theorem jet_power {E : Dir → Arr} {M : ℝ}
    (hw : ∀ i, |w i| ≤ 1)
    (hf : Jet H x n f A)
    (hg : Near n x (fun y => |g y| ≤ M))
    (he : Near n x (fun y => H * op w g y = ∑ i, E i y * tr i g y))
    (hj : ∀ i, Jet H x n (E i) B) :
    |power (fun i => H * w i) n (fun y => f y * g y) x| ≤ cost B n * A * M := by
  induction n generalizing f g E A with
  | zero =>
    simp only [power, Function.iterate_zero_apply, cost, one_mul, abs_mul]
    exact mul_le_mul hf.value hg.here (abs_nonneg _) hf.nn
  | succ n ih =>
    let u := fun i => H * w i
    let v := fun i y => next H w E f i y * tr i g y
    have hex : power u (n+1) (fun y => f y * g y) x = ∑ i, power u n (v i) x := by
      refine (power_congr (n := n) (x := x) (f := op u (fun y => f y * g y))
        (g := fun y => ∑ i, v i y) u ?_).trans (power_sum u n v x)
      intro y hy
      exact decompose E f g (he.trim y hy)
    rw [hex]
    apply (abs_sum_le_sum_abs _ _).trans
    have each (i : Dir) : |power u n (v i) x| ≤ cost B n * (1*A + 2^n*A*B) * M := by
      have hn : Jet H x n (next H w E f i) (1*A + 2^n*A*B) :=
        ((hf.2 i).2.scale (w i) (hw i)).add (hf.1.mul (hj i).1)
      apply ih (g := tr i g) (E := fun j => tr i (E j)) hn (hg.translate i)
      · intro y hy
        rw [op_translate]
        exact (he.translate i y hy).trans (sum_congr rfl fun j _ => by
          simp only [tr, add_right_comm (x+y) (step i)])
      · intro j
        exact ((hj j).2 i).1
    apply (sum_le_card_nsmul _ _ _ (fun i _ => each i)).trans
    simp only [card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, cost]
    exact le_of_eq (by ring)

/-! The concrete coefficients, including the shifts by one at the two heads. -/
def weights (a b : ℝ) : Dir → ℝ
  | (true, true) => 1-a
  | (true, false) => a
  | (false, true) => -(1-b)
  | (false, false) => -b

def length (N : ℕ) (i : Dir) (y : Point) : ℝ :=
  if i.1 then (y.1:ℝ) else (N:ℝ)-y.1+1

def errorNum (N : ℕ) (a b : ℝ) : Dir → Arr
  | (true, true) => fun y => (y.2.1:ℝ)-a*y.1
  | (true, false) => fun y => a*y.1-y.2.1-1
  | (false, true) => fun y => b*((N:ℝ)-y.1+1)-y.2.2
  | (false, false) => fun y => (y.2.2:ℝ)+1-b*((N:ℝ)-y.1+1)

def scaledErr (N : ℕ) (a b H : ℝ) (i : Dir) : Arr := fun y =>
  errorNum N a b i y / H * (length N i y / H^2)⁻¹

def Aligned (N : ℕ) (a b H L : ℝ) (y : Point) : Prop :=
  H^2 ≤ (y.1:ℝ) ∧ H^2 ≤ (N:ℝ) - y.1 ∧
  |(y.2.1:ℝ) - a * y.1| ≤ L*H ∧ |(y.2.2:ℝ) - b * ((N:ℝ) - y.1)| ≤ L*H

variable {a b L : ℝ} {N : ℕ}

theorem weights_abs (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    ∀ i, |weights a b i| ≤ 1 := by
  rintro ⟨_|_, _|_⟩ <;> simp only [weights, abs_le] <;> constructor <;> linarith

theorem length_diff (hH : 1 ≤ H) (N : ℕ) (i d : Dir) :
    ∃ c, |c| ≤ 1 ∧ diff H d (fun y => length N i y / H^2) = fun _ => c := by
  have hp : 0 < H := by linarith
  have h1 := inv_le_one_of_one_le₀ hH
  have h2 : 0 ≤ H⁻¹ := by positivity
  let c := if d.1 then (0:ℝ) else if i.1 then -H⁻¹ else H⁻¹
  refine ⟨c, ?_, ?_⟩
  · unfold c
    split
    · simp
    · split <;> rw [abs_le] <;> constructor <;> linarith
  · funext y
    rcases i with ⟨_|_, _|_⟩ <;> rcases d with ⟨_|_, _|_⟩ <;>
      simp [diff, tr, length, step, c] <;> field_simp <;> ring

theorem num_diff (hH : 1 ≤ H) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (N : ℕ) (i d : Dir) :
    ∃ c, |c| ≤ 2 ∧ diff H d (fun y => errorNum N a b i y / H) = fun _ => c := by
  have hp : 0 < H := by linarith
  refine ⟨errorNum N a b i (step d) - errorNum N a b i 0, ?_, ?_⟩
  · rcases i with ⟨_|_, _|_⟩ <;> rcases d with ⟨_|_, _|_⟩ <;>
      simp only [errorNum, step, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, Int.cast_one,
        Int.cast_neg, abs_le] <;> constructor <;> linarith
  · funext y
    simp only [diff, tr]
    field_simp
    rcases i with ⟨_|_, _|_⟩ <;>
      simp only [errorNum, Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.fst_zero,
        Prod.snd_zero, Int.cast_zero] <;> ring

def errBound (n : ℕ) (L : ℝ) := 2^n * (L+2) * invBound n

theorem scaledErr_jet (hH : 1 ≤ H) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : Near n x (Aligned N a b H L)) (i : Dir) :
    Jet H x n (scaledErr N a b H i) (errBound n L) := by
  have hp : 0 < H := by linarith
  apply Jet.mul (f := fun y => errorNum N a b i y / H)
    (g := fun y => (length N i y / H^2)⁻¹)
  · apply jet_affine
    · intro v hv
      obtain ⟨_,_,h1,h2⟩ := hy v hv
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      rw [abs_le] at h1 h2 ⊢
      have h3 := mul_nonneg hL hp.le
      rcases i with ⟨_|_, _|_⟩ <;> simp only [errorNum] <;>
        constructor <;> linarith
    · intro d
      obtain ⟨c, hc, he⟩ := num_diff hH ha hb N i d
      exact ⟨c, by linarith, he⟩
  · apply jet_inv _ (length_diff hH N i)
    intro v hv
    obtain ⟨h1,h2,_⟩ := hy v hv
    rw [le_div_iff₀ (by positivity : 0 < H^2)]
    unfold length
    split <;> linarith

/-- Deletion on the integer lattice, including one step beyond the count boundary. -/
def Deletion (N : ℕ) (g : Arr) (x : Point) : Prop :=
  (1 - (x.2.1:ℝ) / x.1) * g x +
      ((x.2.1:ℝ)+1) / x.1 * g (x+(0,1,0)) =
  (1 - (x.2.2:ℝ) / ((N:ℝ)-x.1+1)) * g (x+(-1,0,0)) +
      ((x.2.2:ℝ)+1) / ((N:ℝ)-x.1+1) * g (x+(-1,0,1))

theorem scaled_identity (hH : 1 ≤ H) (hy : Aligned N a b H L x)
    (hd : Deletion N g x) :
    H * op (weights a b) g x = ∑ i, scaledErr N a b H i x * tr i g x := by
  have hp : 0 < H := by linarith
  obtain ⟨h1,h2,_⟩ := hy
  have hk : (x.1:ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < H^2) h1)
  have hl : (N:ℝ)-x.1+1 ≠ 0 := by linarith [sq_nonneg H]
  simp only [op, Fintype.sum_prod_type, Fintype.sum_bool, weights, tr, step, scaledErr,
    errorNum, length, ↓reduceIte, Bool.false_eq_true, show ((0,0,0):Point) = 0 from rfl,
    add_zero]
  unfold Deletion at hd
  field_simp at hd ⊢
  linear_combination hd

variable {ι : Type} [Fintype ι]

def counts (N : ℕ) (p q w : ι → ℝ) : Arr := fun y =>
  if 0 ≤ y.1 ∧ y.1 ≤ N ∧ 0 ≤ y.2.1 ∧ 0 ≤ y.2.2 then
    Tape.signedCounts p q w y.1.toNat y.2.1.toNat (N-y.1.toNat) y.2.2.toNat
  else 0

theorem counts_nat (p q w : ι → ℝ) (k i l j : ℕ) (hk : N = k+l) :
    counts N p q w (k,i,j) = Tape.signedCounts p q w k i l j := by
  subst N
  simp [counts]

theorem counts_deletion (p q w : ι → ℝ) (hk : 1 ≤ x.1) (hl : x.1 ≤ N) :
    Deletion N (counts N p q w) x := by
  rcases x with ⟨k,i,j⟩
  simp only at hk hl
  by_cases hi : i < 0
  · unfold Deletion
    have h0 (a b : ℤ) : counts N p q w (a,i,b) = 0 := by
      simp [counts, not_le.mpr hi]
    have he : ((i:ℝ)+1) / (k:ℝ) * counts N p q w (k,i+1,j) = 0 := by
      by_cases h : i = -1
      · simp [h]
      · simp [counts, show ¬0 ≤ i+1 by omega]
    simpa [Prod.mk_add_mk, h0] using he
  by_cases hj : j < 0
  · unfold Deletion
    have h0 (a b : ℤ) : counts N p q w (a,b,j) = 0 := by
      simp [counts, not_le.mpr hj]
    have he : ((j:ℝ)+1) / ((N:ℝ)-k+1) * counts N p q w (k + -1,i,j+1) = 0 := by
      by_cases h : j = -1
      · simp [h]
      · simp [counts, show ¬0 ≤ j+1 by omega]
    simpa [Prod.mk_add_mk, h0] using he.symm
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k-1)
  have e : k = ((k'+1:ℕ):ℤ) := by omega
  subst k
  obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hj)
  let l := N-(k'+1)
  have he : N = (k'+1)+l := by unfold l; omega
  have hN : (N:ℝ) = (k':ℝ)+1+l := by exact_mod_cast he
  unfold Deletion
  rw [counts_nat p q w _ _ _ _ he]
  have hu : N = k'+(l+1) := by omega
  simp only [Prod.mk_add_mk, add_zero, show ((k'+1:ℕ):ℤ) + -1 = k' by omega,
    show (i':ℤ)+1 = ((i'+1:ℕ):ℤ) by omega, show (j':ℤ)+1 = ((j'+1:ℕ):ℤ) by omega]
  rw [counts_nat p q w _ _ _ _ he, counts_nat p q w _ _ _ _ hu, counts_nat p q w _ _ _ _ hu]
  push_cast
  rw [show (N:ℝ) - ((k':ℝ)+1) + 1 = (l:ℝ)+1 by linarith]
  exact Tape.deletion p q w k' i' l j'

/-- The constant depends on order n, alignment width L, and the cutoff jet A. -/
def constant (n : ℕ) (L A : ℝ) := cost (errBound n L) n * A

theorem constant_nn (n : ℕ) (hL : 0 ≤ L) (hA : 0 ≤ A) : 0 ≤ constant n L A := by
  have hi := invBound_pos n
  exact mul_nonneg (cost_pos n (by unfold errBound; positivity)).le hA

/-- Pointwise bound in §1 for any local solution of the deletion equation. -/
theorem pointwise_of_deletion (hH : 1 ≤ H) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hf : Jet H x n f A) (hy : Near n x (Aligned N a b H L))
    (hd : Near n x (Deletion N g)) :
    H^n * |power (weights a b) n (fun y => f y * g y) x| ≤
      constant n L A * ∑ v ∈ offsets n, |g (x+v)| := by
  have hg : Near n x (fun y => |g y| ≤ ∑ v ∈ offsets n, |g (x+v)|) := by
    intro v hv
    exact single_le_sum (f := fun u => |g (x+u)|) (fun _ _ => abs_nonneg _) hv
  have h := jet_power (weights_abs ha hb) hf hg
    (fun u hu => scaled_identity hH (hy u hu) (hd u hu)) (scaledErr_jet hH hL ha hb hy)
  have hp : 0 ≤ H := zero_le_one.trans hH
  rw [power_scaled, abs_mul, abs_of_nonneg (pow_nonneg hp _)] at h
  exact h

/-- Pointwise bound for finite signed mixtures. No assumptions on weights or
    the biases in the mixture are required. The frozen rates are in [0,1]. -/
theorem pointwise (p q w : ι → ℝ)
    (hH : 1 ≤ H) (hL : 0 ≤ L) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hf : Jet H x n f A) (hy : Near n x (Aligned N a b H L)) :
    H^n * |power (weights a b) n (fun y => f y * counts N p q w y) x| ≤
      constant n L A * ∑ v ∈ offsets n, |counts N p q w (x+v)| := by
  apply pointwise_of_deletion hH hL ha hb hf hy
  intro v hv
  obtain ⟨h1,h2,_⟩ := hy v hv
  apply counts_deletion
  · have e : 1 ≤ ((x+v).1:ℝ) := by nlinarith
    exact_mod_cast e
  · have e : ((x+v).1:ℝ) ≤ N := by nlinarith [sq_nonneg H]
    exact_mod_cast e

/-- Summation over an arbitrary set of output cells. The hypothesis hM can be
    discharged using an enlarged box, or by the input mass per split when all
    the output cells have the same first coordinate. -/
theorem mass (p q w : ι → ℝ) (s : Finset Point) {M : ℝ}
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hf : ∀ x ∈ s, Jet H x n f A)
    (hy : ∀ x ∈ s, Near n x (Aligned N a b H L))
    (hM : ∀ v ∈ offsets n, ∑ y ∈ s.image (· + v), |counts N p q w y| ≤ M) :
    H^n * ∑ x ∈ s, |power (weights a b) n (fun y => f y * counts N p q w y) x| ≤
      constant n L A * (2*(n:ℝ)+1)^3 * M := by
  rw [mul_sum]
  apply (sum_le_sum (fun x hx => pointwise p q w hH hL ha hb (hf x hx) (hy x hx))).trans
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (constant_nn n hL hA)
  have hbnd (v : Point) (hv : v ∈ offsets n) :
      ∑ x ∈ s, |counts N p q w (x+v)| ≤ M := by
    have he := hM v hv
    rw [sum_image (Set.injOn_of_injective (add_left_injective v))] at he
    exact he
  apply (sum_le_card_nsmul _ _ M hbnd).trans
  rw [offsets_card, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-- The enlarged-box ℓ¹ localization estimate, valid for every power. -/
theorem l1 (p q w : ι → ℝ) (s t : Finset Point)
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hf : ∀ x ∈ s, Jet H x n f A)
    (hy : ∀ x ∈ s, Near n x (Aligned N a b H L))
    (hst : ∀ x ∈ s, ∀ v ∈ offsets n, x+v ∈ t) :
    H^n * ∑ x ∈ s, |power (weights a b) n (fun y => f y * counts N p q w y) x| ≤
      constant n L A * (2*(n:ℝ)+1)^3 * ∑ y ∈ t, |counts N p q w y| := by
  apply mass p q w s hH hL hA ha hb hf hy
  intro v hv
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  exact hst y hy v hv


/-! A compact discrete cutoff with a plateau. Each pass averages along all
    three nonzero directions. Telescoping trades one pass for a derivative. -/

variable {m : ℕ}

theorem Jet.translate {u : Point} (h : Jet H (x+u) n f A) :
    Jet H x n (fun y => f (y+u)) A := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih h.1, fun i => ?_⟩
    constructor
    · have e : tr i (fun y => f (y+u)) = (fun y => tr i f (y+u)) := by
        funext y
        simp only [tr, add_right_comm y (step i)]
      rw [e]
      exact ih (h.2 i).1
    · have e : diff H i (fun y => f (y+u)) = (fun y => diff H i f (y+u)) := by
        funext y
        simp only [diff, tr, add_right_comm y (step i)]
      rw [e]
      exact ih (h.2 i).2

theorem jet_sum (F : ℕ → Arr) (hF : ∀ j, Jet H x n (F j) A) (m : ℕ) :
    Jet H x n (fun y => ∑ j ∈ range m, F j y) (m*A) := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul]
    exact Jet.const _ (by simp)
  | succ m ih =>
    simp only [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.add (hF m)

def avg (m : ℕ) (i : Dir) (f : Arr) : Arr := fun y =>
  (m:ℝ)⁻¹ * ∑ j ∈ range m, f (y+j • step i)

def Glob (H : ℝ) (n : ℕ) (f : Arr) (A : ℝ) : Prop := ∀ x, Jet H x n f A

theorem Glob.avg (hf : Glob H n f A) (hm : 0 < m) (i : Dir) :
    Glob H n (avg m i f) A := by
  intro x
  have hs := jet_sum (fun j y => f (y+j • step i))
    (fun j => (hf (x+j • step i)).translate) m
  have ht := hs.scale (m:ℝ)⁻¹ (show |(m:ℝ)⁻¹| ≤ (m:ℝ)⁻¹ by
    rw [abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹)])
  rw [inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)] at ht
  exact ht

theorem diff_avg_comm (H : ℝ) (i j : Dir) (m : ℕ) (g : Arr) :
    diff H j (avg m i g) = avg m i (diff H j g) := by
  funext y
  simp only [diff, tr, avg, add_right_comm y (step j), ← mul_sub, ← sum_sub_distrib,
    ← mul_sum]
  ring

theorem diff_avg (hm : 0 < m) (i : Dir) (g : Arr) :
    diff m i (avg m i g) = fun y => g (y+m • step i) - g y := by
  funext y
  simp only [diff, tr, avg, ← mul_sub, mul_inv_cancel_left₀ (by positivity : (m:ℝ) ≠ 0),
    ← sum_sub_distrib]
  simpa only [succ_nsmul, ← add_assoc, add_right_comm y (step i), zero_smul, add_zero]
    using sum_range_sub (fun j => g (y+j • step i)) m

theorem Glob.diff_avg (hf : Glob (m:ℝ) n f A) (hm : 0 < m) (i : Dir) :
    Glob m n (diff m i (Localization.avg m i f)) (2*A) := by
  rw [Localization.diff_avg hm]
  intro x
  have ht := (hf (x+m • step i)).translate
  have hs := (hf x).scale (-1) (show |(-1:ℝ)| ≤ 1 by simp)
  have he := ht.add hs
  simpa only [neg_one_mul, one_mul, ← sub_eq_add_neg, two_mul] using he

def blur (m : ℕ) (f : Arr) : Arr :=
  avg m (true,false) (avg m (false,true) (avg m (false,false) f))

theorem Glob.blur (hf : Glob (m:ℝ) n f A) (hm : 0 < m) :
    Glob m (n+1) (blur m f) (2*A) := by
  have hg := hf.avg hm (false,false)
  have hj := hg.avg hm (false,true)
  have hk := hj.avg hm (true,false)
  have ha := (hf 0).nn
  have hle : A ≤ 2*A := by linarith
  intro x
  refine ⟨(hk x).weaken hle, fun i => ⟨(hk (x+step i)).translate.weaken hle, ?_⟩⟩
  rcases i with ⟨_|_, _|_⟩
  · rw [Localization.blur, diff_avg_comm, diff_avg_comm]
    exact (((hf.diff_avg hm (false,false)).avg hm (false,true)).avg hm (true,false)) x
  · rw [Localization.blur, diff_avg_comm]
    exact ((hg.diff_avg hm (false,true)).avg hm (true,false)) x
  · exact hj.diff_avg hm (true,false) x
  · have hz : diff m (true,true) (Localization.blur m f) = fun _ => 0 := by
      funext y
      simp [diff, tr, step, show ((0,0,0):Point) = 0 from rfl]
    rw [hz]
    exact Jet.const _ (by rw [abs_zero]; positivity)

def cutoff (m n : ℕ) (s : Finset Point) : Arr :=
  (blur m)^[n] (fun x => if x ∈ s then 1 else 0)

theorem cutoff_jet (hm : 0 < m) (n : ℕ) (s : Finset Point) :
    Glob m n (cutoff m n s) (2^n) := by
  induction n with
  | zero =>
    intro x
    simp only [Jet, cutoff, Function.iterate_zero_apply, pow_zero]
    split <;> simp
  | succ n ih =>
    rw [pow_succ', cutoff, Function.iterate_succ_apply']
    exact ih.blur hm

theorem offsets_add {u v : Point} (hu : u ∈ offsets m) (hv : v ∈ offsets n) :
    u+v ∈ offsets (m+n) := by
  simp only [offsets, mem_product, mem_Icc, Prod.fst_add, Prod.snd_add] at hu hv ⊢
  omega

theorem offsets_nsmul {j : ℕ} (i : Dir) (hj : j < m) : j • step i ∈ offsets m := by
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [offsets, step] <;> omega

theorem avg_const (hm : 0 < m) (i : Dir) (c : ℝ)
    (h : Near m x (fun y => f y = c)) : avg m i f x = c := by
  have e : ∑ j ∈ range m, f (x+j • step i) = ∑ _j ∈ range m, c :=
    sum_congr rfl fun _ hj => h _ (offsets_nsmul i (mem_range.mp hj))
  rw [avg, e, sum_const, card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]

theorem cutoff_const (hm : 0 < m) (s : Finset Point) (c : ℝ)
    (h : Near (n*(m+m+m)) x (fun y => (if y ∈ s then (1:ℝ) else 0) = c)) :
    cutoff m n s x = c := by
  induction n generalizing x with
  | zero => exact h.here
  | succ n ih =>
    rw [cutoff, Function.iterate_succ_apply', blur]
    apply avg_const hm
    intro u hu
    apply avg_const hm
    intro v hv
    apply avg_const hm
    intro w hw
    apply ih
    intro d hd
    rw [add_assoc, add_assoc, add_assoc]
    apply h
    have hh := offsets_add (offsets_add (offsets_add hu hv) hw) hd
    rw [show (n+1)*(m+m+m) = (m+m+m)+n*(m+m+m) by ring]
    simpa only [add_assoc] using hh

theorem plateau (hm : 0 < m) (s : Finset Point)
    (h : Near (n*(m+m+m)) x (· ∈ s)) : cutoff m n s x = 1 := by
  apply cutoff_const hm
  intro v hv
  exact ite_eq_left (h v hv)

theorem outside (hm : 0 < m) (s : Finset Point)
    (h : Near (n*(m+m+m)) x (· ∉ s)) : cutoff m n s x = 0 := by
  apply cutoff_const hm
  intro v hv
  exact ite_eq_right (h v hv)

def grow (s : Finset Point) (n : ℕ) : Finset Point :=
  (s ×ˢ offsets n).image (fun z => z.1 + z.2)

theorem mem_grow {s : Finset Point} : x ∈ grow s n ↔
    ∃ y ∈ s, ∃ v ∈ offsets n, y + v = x := by
  constructor
  · intro h
    obtain ⟨⟨y,v⟩, hv, rfl⟩ := mem_image.mp h
    exact ⟨y, (mem_product.mp hv).1, v, (mem_product.mp hv).2, rfl⟩
  · rintro ⟨y,hy,v,hv,rfl⟩
    exact mem_image.mpr ⟨(y,v), mem_product.mpr ⟨hy,hv⟩, rfl⟩

theorem shift_grow {s : Finset Point} {v : Point}
    (hx : x ∈ grow s n) (hv : v ∈ offsets m) : x+v ∈ grow s (n+m) := by
  obtain ⟨y, hy, u, hu, rfl⟩ := mem_grow.mp hx
  exact mem_grow.mpr ⟨y, hy, u+v, offsets_add hu hv, (add_assoc y u v).symm⟩

theorem reverse_grow {s : Finset Point} {v : Point}
    (hx : x+v ∈ grow s n) (hv : v ∈ offsets m) : x ∈ grow s (n+m) := by
  have hn : -v ∈ offsets m := by
    simp only [offsets, mem_product, mem_Icc, Prod.fst_neg, Prod.snd_neg] at hv ⊢
    omega
  simpa using shift_grow hx hn

def radius (m n : ℕ) := n*(m+m+m)

/-- A finite mask for localizing to the original set of cells. -/
def mask (m n : ℕ) (s : Finset Point) : Arr :=
  cutoff m n (grow s (radius m n))

theorem mask_one (hm : 0 < m) (s : Finset Point) (hx : x ∈ s) (n : ℕ) :
    mask m n s x = 1 := by
  apply plateau hm
  intro v hv
  exact mem_grow.mpr ⟨x, hx, v, hv, rfl⟩

def output (s : Finset Point) (m n : ℕ) :=
  grow s (radius m n + radius m n + n)

def input (s : Finset Point) (m n : ℕ) :=
  grow s (radius m n + radius m n + n + n)

theorem mask_power_zero_far (hm : 0 < m) {s : Finset Point} {j : ℕ}
    (hx : x ∉ grow s (radius m n + radius m n + j)) (g : Arr) (w : Dir → ℝ) :
    power w j (fun y => mask m n s y * g y) x = 0 := by
  have e : power w j (fun _ => 0) x = 0 := by
    clear hx
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [power, Function.iterate_succ_apply', op]
      apply sum_eq_zero
      intro i _
      simp only [tr]
      rw [show (op w)^[j] (fun _ => 0) (x + step i) = 0 by exact ih, mul_zero]
  apply Eq.trans _ e
  apply power_congr
  intro v hv
  have hn : x+v ∉ grow s (radius m n + radius m n) :=
    fun he => hx (reverse_grow he hv)
  have h0 : mask m n s (x+v) = 0 := by
    apply outside hm
    intro u hu
    exact fun he => hn (reverse_grow he hu)
  rw [h0, zero_mul]

theorem mask_power_zero (hm : 0 < m) (s : Finset Point)
    (hx : x ∉ output s m n) (g : Arr) (w : Dir → ℝ) :
    power w n (fun y => mask m n s y * g y) x = 0 :=
  mask_power_zero_far hm hx g w

/-- For a fixed positive integer spatial scale m and any order n, this is
    the total ℓ¹ estimate for an explicit cutoff. The left sum includes the
    entire support by mask_power_zero. All constants are independent of the
    budget N, the number of cells, m, and the signed mixture. -/
theorem localized (p q w : ι → ℝ) (s : Finset Point)
    (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y) :
    (m:ℝ)^n * ∑ x ∈ output s m n,
        |power (weights a b) n (fun y => mask m n s y * counts N p q w y) x| ≤
      constant n L (2^n) * (2*(n:ℝ)+1)^3 * ∑ y ∈ input s m n, |counts N p q w y| := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply l1 p q w _ _ h1 hL (by positivity) ha hb
  · intro x _
    exact cutoff_jet hm n _ x
  · intro x hx v hv
    exact hy _ (shift_grow hx hv)
  · exact fun _ hx _ hv => shift_grow hx hv


/-- Translation of a finite set in a split stays in a split. In particular,
    it is enough to have an input absolute-mass bound on each split. -/
theorem per_split (p q w : ι → ℝ) (s : Finset Point) {M : ℝ} {k : ℤ}
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hf : ∀ x ∈ s, Jet H x n f A)
    (hy : ∀ x ∈ s, Near n x (Aligned N a b H L))
    (hk : ∀ x ∈ s, x.1 = k)
    (hM : ∀ (k' : ℤ) (t : Finset Point), (∀ y ∈ t, y.1 = k') →
      ∑ y ∈ t, |counts N p q w y| ≤ M) :
    H^n * ∑ x ∈ s, |power (weights a b) n (fun y => f y * counts N p q w y) x| ≤
      constant n L A * (2*(n:ℝ)+1)^3 * M := by
  apply mass p q w s hH hL hA ha hb hf hy
  intro v _
  apply hM (k + v.1)
  intro y h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [Prod.fst_add, hk x hx]

theorem Jet.lower {j : ℕ} (h : Jet H x n f A) (hj : j ≤ n) : Jet H x j f A := by
  induction n with
  | zero => simpa [show j = 0 by omega] using h
  | succ n ih =>
    rcases eq_or_lt_of_le hj with e|e
    · exact e.symm ▸ h
    · exact ih h.1 (by omega)

theorem offsets_mono {j : ℕ} (hj : j ≤ n) : offsets j ⊆ offsets n := by
  intro v hv
  simp only [offsets, mem_product, mem_Icc] at hv ⊢
  omega

/-- A common cutoff works for all orders up to and including n. -/
theorem localized_lower (p q w : ι → ℝ) (s : Finset Point) {j : ℕ} (hj : j ≤ n)
    (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y) :
    (m:ℝ)^j * ∑ x ∈ output s m n,
        |power (weights a b) j (fun y => mask m n s y * counts N p q w y) x| ≤
      constant j L (2^n) * (2*(j:ℝ)+1)^3 * ∑ y ∈ input s m n, |counts N p q w y| := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply l1 p q w _ _ h1 hL (by positivity) ha hb
  · intro x _
    exact (cutoff_jet hm n _ x).lower hj
  · intro x hx v hv
    exact hy _ (shift_grow hx (offsets_mono hj hv))
  · exact fun _ hx _ hv => shift_grow hx (offsets_mono hj hv)


/-! Frequency suppression for the exact finite Fourier sum, tested at any
    unitary character. The sign convention uses χ(-x) in the transform. -/

def transform (χ : Point → ℂ) (s : Finset Point) (g : Arr) : ℂ :=
  ∑ x ∈ s, χ (-x) * (g x : ℂ)

def symbol (χ : Point → ℂ) (w : Dir → ℝ) : ℂ :=
  ∑ i, (w i : ℂ) * χ (step i)

variable {χ : Point → ℂ} {s : Finset Point}

theorem transform_translate (hc : ∀ x y, χ (x+y) = χ x * χ y)
    (i : Dir) (hg : ∀ y, g y ≠ 0 → y ∈ s ∧ y-step i ∈ s) :
    transform χ s (tr i g) = χ (step i) * transform χ s g := by
  let t := s.image (· + step i)
  let F := fun y : Point => χ (-y) * (g y : ℂ)
  have e : ∑ y ∈ t, F y = ∑ y ∈ s, F y := by
    apply Eq.trans (b := ∑ y ∈ s ∪ t, F y)
    · apply sum_subset subset_union_right
      intro y _ hy
      have hz : g y = 0 := by
        by_contra h
        exact hy (mem_image.mpr ⟨y-step i, (hg y h).2, sub_add_cancel _ _⟩)
      simp [F, hz]
    · symm
      apply sum_subset subset_union_left
      intro y _ hy
      have hz : g y = 0 := by
        by_contra h
        exact hy (hg y h).1
      simp [F, hz]
  change _ = _ * ∑ y ∈ s, F y
  rw [← e]
  unfold t
  rw [sum_image (Set.injOn_of_injective (add_left_injective _)), mul_sum]
  apply sum_congr rfl
  intro y _
  have hh : χ (-y) = χ (step i) * χ (-(y+step i)) := by
    rw [← hc]
    simp [neg_add_rev]
  simp only [F, tr, hh, mul_assoc]

theorem transform_op (hc : ∀ x y, χ (x+y) = χ x * χ y)
    (hg : ∀ y, g y ≠ 0 → y ∈ s ∧ ∀ i, y-step i ∈ s) (w : Dir → ℝ) :
    transform χ s (op w g) = symbol χ w * transform χ s g := by
  unfold transform op symbol
  conv_lhs => simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  have h := transform_translate (s := s) (g := g) hc i (fun y hy => ⟨(hg y hy).1,(hg y hy).2 i⟩)
  unfold transform at h
  rw [mul_assoc, ← h, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem grow_mono {j : ℕ} (hj : j ≤ n) : grow s j ⊆ grow s n := by
  intro y hy
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_grow.mp hy
  exact mem_grow.mpr ⟨x,hx,v,offsets_mono hj hv,rfl⟩

theorem transform_power (hc : ∀ x y, χ (x+y) = χ x * χ y)
    (hm : 0 < m) (g : Arr) (w : Dir → ℝ) {j : ℕ} (hj : j ≤ n) :
    transform χ (output s m n) (power w j (fun y => mask m n s y * g y)) =
      symbol χ w ^ j * transform χ (output s m n) (fun y => mask m n s y * g y) := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    let f : Arr := fun y => mask m n s y * g y
    have hs (y : Point) (hy : power w j f y ≠ 0) :
        y ∈ output s m n ∧ ∀ i, y-step i ∈ output s m n := by
      have hz : y ∈ grow s (radius m n + radius m n + j) := by
        by_contra he
        exact hy (mask_power_zero_far hm he g w)
      refine ⟨grow_mono (by omega : radius m n + radius m n + j ≤ radius m n +
        radius m n + n) hz, fun i => ?_⟩
      have hu : step i ∈ offsets 1 := by
        rcases i with ⟨_|_, _|_⟩ <;> simp [step, offsets]
      have h := reverse_grow (show y - step i + step i ∈
        grow s (radius m n + radius m n + j) by simpa using hz) hu
      exact grow_mono (by omega : radius m n + radius m n + j + 1 ≤
        radius m n + radius m n + n) h
    change transform χ (output s m n) (power w (j+1) f) = _
    rw [show power w (j+1) f = op w (power w j f) from Function.iterate_succ_apply' _ _ _,
      transform_op hc hs, pow_succ', mul_assoc, ih (by omega)]

/-- Any unitary frequency off the small-symbol set is suppressed by the
    full power (S/m)^n. This is the Fourier estimate before inversion. -/
theorem frequency_bound (p q w : ι → ℝ) (s : Finset Point) (S : ℝ)
    (hc : ∀ x y, χ (x+y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    (hS : 0 ≤ S) (hs : 1 ≤ S * ‖symbol χ (weights a b)‖)
    (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y) :
    (m:ℝ)^n * ‖transform χ (output s m n) (fun y => mask m n s y * counts N p q w y)‖ ≤
      S^n * (constant n L (2^n) * (2*(n:ℝ)+1)^3 * ∑ y ∈ input s m n, |counts N p q w y|) := by
  let g := fun y => mask m n s y * counts N p q w y
  let V := power (weights a b) n g
  let t := output s m n
  have h1 : ‖transform χ t V‖ ≤ ∑ y ∈ t, |V y| := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, one_mul, le_refl]
  have h2 : ‖transform χ t g‖ ≤ S^n * ‖transform χ t V‖ := by
    have h := transform_power (s := s) hc hm (counts N p q w) (weights a b) (le_refl n)
    unfold t V g
    rw [h, norm_mul, norm_pow, ← mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hs)
  apply (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m:ℝ)^n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
    (localized p q w s hm hL ha hb hy)) (by positivity)

end Localization

