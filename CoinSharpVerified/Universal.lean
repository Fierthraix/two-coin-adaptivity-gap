import SharpGap

/-! The upper bound extends to arbitrary signed coherent word tables.
This argument does not require matching marginal laws or positivity. -/
noncomputable section
namespace Universal
open Realize Score Comparison

variable {n m : ℕ} {F : Table}

def absolute (F : Table) : Table := fun a b c d => |F a b c d|
def pure (f : Line) : Table := fun a b c _ => if c = 0 then |f a b| else 0

theorem longer (f : Line) (hf : ∀ i j, i+j<n → f i j = f (i+1) j + f i (j+1))
    (a b m : ℕ) (h : a+b+m < n) :
    roll (fun i j => |f i j|) m a b ≤ roll (fun i j => |f i j|) (m+1) a b := by
  induction m generalizing a b with
  | zero =>
    rw [roll,roll,roll,hf a b (by omega),add_comm (f (a+1) b)]
    exact abs_add_le _ _
  | succ m ih =>
    exact add_le_add (ih a (b+1) (by omega)) (ih (a+1) b (by omega))

theorem pureValue (f : Line) (hf : ∀ i j, i+j<n → f i j = f (i+1) j + f i (j+1))
    (t : Policy m) (a b c d : ℕ) (h : a+b+m ≤ n) :
    leaves (pure f) t a b c d ≤
      if c=0 then roll (fun i j => |f i j|) m a b else 0 := by
  induction t generalizing a b c d with
  | leaf => exact le_rfl
  | @first m t u ih ih' =>
    rw [leaves]
    apply (add_le_add (ih _ _ _ _ (by omega)) (ih' _ _ _ _ (by omega))).trans
    by_cases hc : c = 0 <;> simp [hc,roll]
  | @second m t u ih ih' =>
    rw [leaves]
    apply (add_le_add (ih _ _ _ _ (by omega)) (ih' _ _ _ _ (by omega))).trans
    simp only [Nat.succ_ne_zero,ite_false,add_zero]
    split
    · exact longer f hf a b m (by omega)
    · exact le_rfl

def exchangePolicy : {m : ℕ} → Policy m → Policy m
  | _, .leaf => .leaf
  | _, .first t u => .second (exchangePolicy t) (exchangePolicy u)
  | _, .second t u => .first (exchangePolicy t) (exchangePolicy u)

theorem mirrored (F : Table) (t : Policy n) (a b c d : ℕ) :
    leaves (Score.flip F) t a b c d = leaves F (exchangePolicy t) c d a b := by
  induction t generalizing a b c d with
  | leaf => rfl
  | first t u ih ih' | second t u ih ih' => simp only [exchangePolicy,leaves,ih,ih']

theorem combination (F G H I J : Table) (t : Policy n) (a b c d : ℕ)
    (h : ∀ i j s u, F i j s u ≤ G i j s u + H i j s u + I i j s u + J i j s u) :
    leaves F t a b c d ≤ leaves G t a b c d + leaves H t a b c d +
      leaves I t a b c d + leaves J t a b c d := by
  induction t generalizing a b c d with
  | leaf => exact h _ _ _ _
  | first t u ih ih' | second t u ih ih' =>
    simp only [leaves]
    first | linarith only [ih a (b+1) c d,ih' (a+1) b c d] |
      linarith only [ih a b c (d+1),ih' a b (c+1) d]

def atom (x : ℝ) : Table := fun a _ c _ => if a=0 ∧ c=0 then |x| else 0

theorem atomValue (t : Policy n) (x : ℝ) (a b c d : ℕ) :
    leaves (atom x) t a b c d = atom x a b c d := by
  induction t generalizing a b c d with
  | leaf => rfl
  | first t u ih ih' | second t u ih ih' =>
    simp only [leaves,ih,ih']
    simp [atom]

theorem decomposition (hf : Coherent n F) (t : Policy n) :
    leaves (absolute F) t 0 0 0 0 ≤ leaves (absolute (correct F)) t 0 0 0 0 +
      cost F n 0 + cost F 0 n + |F 0 0 0 0| := by
  let G := fun a b => F a b 0 0
  let H := F 0 0
  have h₁ : leaves (pure G) t 0 0 0 0 ≤ cost F n 0 :=
    pureValue G (fun i j e => hf.first i j 0 0 e (by omega)) t _ _ _ _ (by omega)
  have h₂ : leaves (Score.flip (pure H)) t 0 0 0 0 ≤ cost F 0 n := by
    rw [mirrored]
    exact pureValue H (fun i j e => hf.second 0 0 i j (by omega) e) _ _ _ _ _ (by omega)
  apply le_trans _ (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂)
    (atomValue t (F 0 0 0 0) 0 0 0 0).le)
  apply combination
  intro i j s u
  let r := if s=0 then F i j 0 0 else 0
  let v := if i=0 then F 0 0 s u else 0
  let z := if i=0 ∧ s=0 then F 0 0 0 0 else 0
  have he : F i j s u = correct F i j s u + r + v - z := by
    unfold correct r v z
    ring
  unfold absolute
  conv_lhs => rw [he]
  apply le_trans (b:= |correct F i j s u| + |r| + |v| + |z|)
  · exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  by_cases hi : i=0 <;> by_cases hs : s=0 <;> simp [pure,atom,Score.flip,G,H,r,v,z,hi,hs]

theorem interaction (hf : Coherent n F) (t : Policy n) {B M : ℝ}
    (hb : 0 ≤ B) (hm : 0 ≤ M) (h : Upper n B) (hc : ∀ k ≤ n, cost F k (n-k) ≤ M) :
    leaves (absolute (correct F)) t 0 0 0 0 ≤ B*(4*M) := by
  rcases le_or_gt (leaves (absolute (correct F)) t 0 0 0 0) 0 with h₀|h₀
  · exact h₀.trans (by positivity)
  obtain ⟨P,s,hs,he⟩ := correctedPair F hf
  have had : adaptive P t = s * leaves (absolute (correct F)) t 0 0 0 0 := by
    apply treeEq
    intro a b c d e
    unfold tv diff absolute
    rw [(he a b c d (by omega) (by omega)).1,abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
    ring
  have hp : eligible n P := positiveFixed P t (show 0 < adaptive P t from
    had.symm ▸ mul_pos hs h₀)
  obtain ⟨k,hk,hv⟩ := h n P hp t
  have heq : cost (diff P) k (n-k) = 2*s * cost (correct F) k (n-k) := by
    rw [cost,cost,←roll_mul]
    apply rowEq
    intro a b hab
    rw [←roll_mul]
    apply rowEq
    intro c d hcd
    rw [diff,(he a b c d (by omega) (by omega)).1,abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
  have hr := (correction F hf k (n-k) hk (by omega)).trans
    (mul_le_mul_of_nonneg_left (hc k hk) (by norm_num))
  apply le_of_mul_le_mul_left _ hs
  rw [had,fixed,heq] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hr (mul_nonneg hb hs.le)]


/-- A signed, separately exchangeable two-tape inequality on the
finite consistency square. Even the total signed mass may be nonzero. -/
theorem coherentUpper :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {F : Table}, 2 ≤ n → Coherent n F →
      ∀ M : ℝ, (∀ k ≤ n, cost F k (n-k) ≤ M) → ∀ t : Policy n,
        leaves (absolute F) t 0 0 0 0 ≤ C*(n:ℝ)^((6:ℝ)/7)*M := by
  obtain ⟨B,hB,hu⟩ := Gap.sharpUpper
  refine ⟨4*B+3,by positivity,?_⟩
  intro n F hn hf M hm t
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h₁ := hm n le_rfl
  have h₂ := hm 0 (Nat.zero_le _)
  rw [Nat.sub_self] at h₁
  rw [Nat.sub_zero] at h₂
  have h₃ : |F 0 0 0 0| ≤ M := (roll_mass (F 0 0) n 0 0
    (fun i j e => hf.second 0 0 i j (by omega) (by omega))).trans h₂
  have hM := (abs_nonneg _).trans h₃
  have hp' := Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 6/7)
  have hb : 0 ≤ B * (n:ℝ)^((6:ℝ)/7) := by positivity
  have hi := interaction hf t hb hM ((Gap.upper_iff hn hb).mp (hu _ hn)) hm
  apply (decomposition hf t).trans
  linarith only [hi,h₁,h₂,h₃,mul_le_mul_of_nonneg_right hp' hM]

end Universal
