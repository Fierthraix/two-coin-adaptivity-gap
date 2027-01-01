import AtomSum
import BinomialAtom

/-! A uniform bound for the two-coordinate kernel under tilted coin laws. -/
noncomputable section
namespace KernelCost
open AtomSum GridDecode Finset

def joint (p q : ℝ) (k l : ℕ) (a : ℕ × ℕ) :=
  atom p k a.1 * atom q l a.2

def window (N : ℕ) (x y : ℝ) (a : ℕ × ℕ) :=
  ker ((N:ℝ)^3) ((a.1:ℝ)-a.2+x) * ker ((N:ℝ)^5) ((a.1:ℝ)+a.2+y)

def box (k l : ℕ) := range (k+1) ×ˢ range (l+1)

variable {p q : ℝ} {n k l N : ℕ}

theorem unit (p q : ℝ) (k l : ℕ) :
    ∑ a ∈ box k l, joint p q k l a = 1 := by
  simp only [box,sum_product,joint,← mul_sum,AtomSum.unit,mul_one]

theorem nn (hp : 1/8 ≤ p) (hp' : p ≤ 7/8) (hq : 1/8 ≤ q) (hq' : q ≤ 7/8)
    (a : ℕ × ℕ) : 0 ≤ joint p q k l a :=
  mul_nonneg (nonneg (by linarith : 0 ≤ p) (by linarith) _ _)
    (nonneg (by linarith : 0 ≤ q) (by linarith) _ _)

theorem atomBound (h : Scale N n) (hp : 1/8 ≤ p) (hp' : p ≤ 7/8)
    (hk : n ≤ 8*k) {i : ℕ} (hi : i ≤ k) : atom p k i ≤ 256 / (N:ℝ)^7 := by
  have hv := h.big
  have hl := h.lo
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by omega : 0 < N) 14) hl
  have hu : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by positivity
  apply (BinomialAtom.atom_le hu hi hp hp').trans
  have hv' : (N:ℝ)^14 ≤ 8*k := by exact_mod_cast hl.trans hk
  have hh : (N:ℝ)^7 ≤ 4*Real.sqrt k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk'.le]
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity : 0 < (N:ℝ)^7)]
  linarith

theorem central (h : Scale N n) (hp : 1/8 ≤ p) (hp' : p ≤ 7/8)
    (hq : 1/8 ≤ q) (hq' : q ≤ 7/8) (x y : ℝ) (hk : n ≤ 8*k) (hl : n ≤ 8*l) :
    (∑ a ∈ box k l, joint p q k l a * window N x y a) ≤ 1048576 / (N:ℝ)^6 := by
  have hv := h.big
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2 : 0 < (N:ℝ) := by linarith
  have hw : (∑ a ∈ box k l, window N x y a) ≤ (4*(N:ℝ)^3)*(4*(N:ℝ)^5) := by
    rw [box,sum_product]
    exact plane k l _ _ x y (one_le_pow₀ h1) (one_le_pow₀ h1)
  apply le_trans _ (show (256/(N:ℝ)^7 * (256/(N:ℝ)^7)) * ((4*(N:ℝ)^3)*(4*(N:ℝ)^5)) ≤
    1048576/(N:ℝ)^6 by field_simp; norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  simp only [box,mem_product,mem_range] at ha
  apply mul_le_mul_of_nonneg_right _
    (show 0 ≤ window N x y a from mul_nonneg (ker_nn _ _) (ker_nn _ _))
  exact mul_le_mul (atomBound h hp hp' hk (Nat.le_of_lt_succ ha.1))
    (atomBound h hq hq' hl (Nat.le_of_lt_succ ha.2))
    (nonneg (by linarith) (by linarith) _ _) (by positivity)

def pivot (p : ℝ) (k z n : ℕ) := c p * ((k:ℝ)-z) - p*(2*z-(n:ℝ))

theorem away (h : Scale N n) (hkl : k+l = n) (hbad : ¬(n ≤ 8*k ∧ n ≤ 8*l))
    {z : ℕ} (hz : n/4 ≤ z) (hz' : z+n/4 ≤ n) {a : ℕ × ℕ} (ha : a ∈ box k l)
    {b : ℝ} (hb : 1/4 ≤ b) (hb' : b ≤ 1/2) (hc : (N:ℝ)/8 ≤ c b) :
    (N:ℝ)^6 ≤ |(a.1:ℝ)-a.2 + pivot b k z n| := by
  obtain ⟨h0,h1,h2⟩ := realScale h
  have hv := h.big
  have hn := (show 1000 ≤ n from hv.trans ((Nat.le_self_pow (by decide : 14 ≠ 0) _).trans h.lo))
  simp only [box,mem_product,mem_range] at ha
  have hi : (a.1:ℝ) ≤ n := by exact_mod_cast (by omega : a.1 ≤ n)
  have hj : (a.2:ℝ) ≤ n := by exact_mod_cast (by omega : a.2 ≤ n)
  have hl : (N:ℝ)^6 ≤ n := (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ N)
      (by decide : 6 ≤ 14)).trans h1
  have hu : (z:ℝ) ≤ n := by exact_mod_cast (by omega : z ≤ n)
  have hu₁ := mul_le_mul_of_nonneg_left (show 2*(z:ℝ)-n ≤ n by linarith)
    (by linarith : 0 ≤ b)
  have hu₂ := mul_le_mul_of_nonneg_left (show -(n:ℝ) ≤ 2*z-(n:ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) z]) (by linarith : 0 ≤ b)
  have he := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) n)
  have hh : (100:ℝ) ≤ c b := by linarith
  unfold pivot
  apply le_abs.mpr
  by_cases ht : n ≤ 8*k
  · left
    have hh' : (n:ℝ) ≤ 10*((k:ℝ)-z) := by
      have hc' : n+10*z ≤ 10*k := by omega
      have e : (n:ℝ)+10*z ≤ 10*k := by exact_mod_cast hc'
      linarith
    linarith [mul_le_mul_of_nonneg_left hh' (by linarith : 0 ≤ c b),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) a.1]
  · right
    have hh' : (n:ℝ) ≤ 10*((z:ℝ)-k) := by
      have hc' : n+10*k ≤ 10*z := by omega
      have e : (n:ℝ)+10*k ≤ 10*z := by exact_mod_cast hc'
      linarith
    linarith [mul_le_mul_of_nonneg_left hh' (by linarith : 0 ≤ c b),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) a.2]

theorem bound (h : Scale N n) (hkl : k+l = n)
    {z : ℕ} (hz : n/4 ≤ z) (hz' : z+n/4 ≤ n)
    {b : ℝ} (hb : 1/4 ≤ b) (hb' : b ≤ 1/2) (hc : (N:ℝ)/8 ≤ c b)
    (hp : 1/8 ≤ p) (hp' : p ≤ 7/8) (hq : 1/8 ≤ q) (hq' : q ≤ 7/8) (y : ℝ) :
    (∑ a ∈ box k l, joint p q k l a * window N (pivot b k z n) y a) ≤ 1048576 / (N:ℝ)^6 := by
  by_cases ht : n ≤ 8*k ∧ n ≤ 8*l
  · exact central h hp hp' hq hq' _ _ ht.1 ht.2
  have hv := h.big
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsmall (a : ℕ × ℕ) (ha : a ∈ box k l) :
      window N (pivot b k z n) y a ≤ 1048576 / (N:ℝ)^6 := by
    have hfar := away h hkl ht hz hz' ha hb hb' hc
    apply le_trans (mul_le_of_le_one_right (ker_nn _ _) (ker_le (by positivity : 0 < (N:ℝ)^5) _))
    unfold ker
    apply le_trans _ (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 1048576) (by positivity))
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [show (N:ℝ)^6 = ((N:ℝ)^3)^2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    apply le_add_of_nonneg_of_le (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have u := sum_le_sum (s:=box k l) (fun a ha =>
    mul_le_mul_of_nonneg_left (hsmall a ha) (nn (k:=k) (l:=l) hp hp' hq hq' a))
  rw [← sum_mul,unit,one_mul] at u
  exact u

end KernelCost
