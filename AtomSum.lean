import GridDecode
import Tape

/-! Finite summation facts for the fixed-split packet bound. -/
noncomputable section
namespace AtomSum
open Finset Score Realize

theorem rolls (f : Line) (k a b : ℕ) :
    roll f k a b = ∑ i ∈ range (k+1), (k.choose i:ℝ) * f (a+i) (b+k-i) := by
  have h (m j l : ℕ) (he : m+j+l = k+a+b) :
      roll f m j l = Tape.extSum (fun i => f i (k+a+b-i)) m j := by
    induction m generalizing j l with
    | zero =>
      rw [roll,Tape.extSum,show k+a+b-j = l by omega]
    | succ m ih =>
      simp only [roll,Tape.extSum]
      rw [ih j (l+1) (by omega), ih (j+1) l (by omega)]
  rw [h k a b rfl,Tape.binom]
  apply sum_congr rfl
  intro i _
  rw [show k+a+b-(a+i) = b+k-i by omega]

theorem cost_eq (F : Table) (k l : ℕ) :
    cost F k l = ∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
      (k.choose i:ℝ)*(l.choose j:ℝ)*|F i (k-i) j (l-j)| := by
  simp only [cost,rolls,zero_add, mul_sum,mul_assoc]

def atom (p : ℝ) (k i : ℕ) := (k.choose i:ℝ)*p^i*(1-p)^(k-i)

theorem unit (p : ℝ) (k : ℕ) : ∑ i ∈ range (k+1), atom p k i = 1 := by
  convert (add_pow p (1-p) k).symm using 1
  · apply sum_congr rfl
    intro i _
    unfold atom; ring
  · simp

theorem nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k i : ℕ) : 0 ≤ atom p k i := by
  have := sub_nonneg.mpr hp'
  unfold atom
  positivity

def ker (R x : ℝ) := 1/(1+|x|/R)^2

theorem ker_nn (R x : ℝ) : 0 ≤ ker R x := by unfold ker; positivity

theorem ker_le {R : ℝ} (hr : 0 < R) (x : ℝ) : ker R x ≤ 1 := by
  unfold ker
  apply div_le_one_of_le₀ _ (by positivity)
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem ray (s : Finset ℕ) (z : ℕ → ℝ) (hsep : ∀ i j, i ≠ j → 1 ≤ |z i-z j|)
    (R x : ℝ) (hr : 1 ≤ R) (hx : 0 ≤ x) (hm : ∀ i ∈ s, x ≤ z i) :
    (∑ i ∈ s, ker R (z i)) ≤ 2*R^2/(R+x) := by
  have hr0 : 0 < R := by linarith
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨u,hu,hmin⟩ := exists_min_image s z hs
      have h := hm u hu
      have hy := hx.trans h
      have hh (i) (hi : i ∈ s.erase u) : z u + 1 ≤ z i := by
        have hl := hmin i (mem_erase.mp hi).2
        have ht := hsep i u (mem_erase.mp hi).1
        rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ht
        linarith
      have hi := ih _ (erase_ssubset hu) (z u+1) (by linarith) hh
      rw [← add_sum_erase _ _ hu]
      apply le_trans (add_le_add_right hi _)
      apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*R^2)
        (by positivity : 0 < R+x) (by linarith : R+x ≤ R+z u))
      rw [ker,abs_of_nonneg hy,show (1:ℝ)+z u/R = (R+z u)/R by field_simp]
      field_simp
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]; positivity

theorem lattice (s : Finset ℕ) (R y : ℝ) (hr : 1 ≤ R) :
    (∑ i ∈ s, ker R (i+y)) ≤ 4*R := by
  let z := fun i : ℕ => (i:ℝ)+y
  have hy (i j : ℕ) (h : i ≠ j) : 1 ≤ |z i - z j| := by
    unfold z
    rcases lt_or_gt_of_ne h with hh|hh
    · have hv : (i:ℝ)+1 ≤ j := by exact_mod_cast hh
      linarith [neg_le_abs ((i:ℝ)+y-(j+y))]
    · have hv : (j:ℝ)+1 ≤ i := by exact_mod_cast hh
      linarith [le_abs_self ((i:ℝ)+y-(j+y))]
  have hn (i j) (h : i ≠ j) : 1 ≤ |-z i - -z j| := by
    rw [show -z i - -z j = z j - z i by ring]
    exact hy j i (Ne.symm h)
  have h1 := ray (s.filter fun i => 0 ≤ z i) z hy R 0 hr le_rfl
    (fun _ h => (mem_filter.mp h).2)
  have h2 := ray (s.filter fun i => ¬0 ≤ z i) (fun i => -z i) hn R 0 hr le_rfl
    (fun _ h => neg_nonneg.mpr (le_of_not_ge (mem_filter.mp h).2))
  have hr0 : 0 < R := by linarith
  simp only [show ∀ a, ker R (-a) = ker R a by intro a; simp [ker]] at h2
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ z i)]
  exact (add_le_add h1 h2).trans (le_of_eq (by rw [add_zero]; field_simp; ring))

theorem plane (k l : ℕ) (R T x y : ℝ) (hr : 1 ≤ R) (ht : 1 ≤ T) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
      ker R ((i:ℝ)-j+x)*ker T ((i:ℝ)+j+y)) ≤ (4*R)*(4*T) := by
  let s := range (k+l+1)
  let w : ℕ × ℕ → ℕ × ℕ := fun u => (u.1+l-u.2, u.1+u.2)
  have a := lattice s R (x-l) hr
  have b := lattice s T y ht
  apply le_trans _ (mul_le_mul a b (sum_nonneg fun _ _ => ker_nn _ _) (by linarith))
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product', ← sum_product']
  apply sum_le_sum_of_injOn w
  · intro i hi j hj e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hi hj
    simp only [w, Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    simp only [mem_product,mem_range] at hu
    simp only [w,s,mem_product,mem_range]
    omega
  · intro u hu
    simp only [mem_product,mem_range] at hu
    simp only [w,Nat.cast_sub (show u.2 ≤ u.1+l by omega),Nat.cast_add]
    rw [show (u.1:ℝ)+l-u.2+(x-l) = (u.1:ℝ)-u.2+x by ring]
  · exact fun _ _ _ => mul_nonneg (ker_nn _ _) (ker_nn _ _)

def tilted (p t : ℝ) := p+t*p*(1-p)

theorem tiltRange {p t : ℝ} (hp : 1/4 ≤ p) (hq : p ≤ 1/2) (ht : |t| ≤ 1/2) :
    1/8 ≤ tilted p t ∧ tilted p t ≤ 7/8 := by
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 (by nlinarith : 0 ≤ p*(1-p))
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp ht).2 (by nlinarith : 0 ≤ p*(1-p))
  unfold tilted
  constructor <;> nlinarith [sq_nonneg (p-1/2)]

theorem logAux {x : ℝ} (h : |x| ≤ 1/2) : x-2*x^2 ≤ Real.log (1+x) := by
  rw [abs_le] at h
  have he : 0 < 1+x := by linarith
  have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [Real.log_inv] at ha
  have hb : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ he]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1+2*x)]
  linarith

theorem tiltWord {p t : ℝ} (hp : 1/4 ≤ p) (hq : p ≤ 1/2) (ht : |t| ≤ 1/2)
    (i j : ℕ) :
    word p i j * Real.exp (t*(i-p*(i+j:ℝ))) ≤
      word (tilted p t) i j * Real.exp (2*(i+j:ℝ)*t^2) := by
  have h₁ : |t*(1-p)| ≤ |t| := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-p)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have h₂ : |-(t*p)| ≤ |t| := by
    rw [abs_neg,abs_mul,abs_of_nonneg (by linarith : 0 ≤ p)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have u : t*(1-p)-2*t^2 ≤ Real.log (1+t*(1-p)) := by
    apply le_trans _ (logAux (h₁.trans ht))
    have hh := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs,sq_abs] at hh
    linarith
  have v : -(t*p)-2*t^2 ≤ Real.log (1+ -(t*p)) := by
    apply le_trans _ (logAux (h₂.trans ht))
    have hh := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs,sq_abs] at hh
    linarith
  have h₃ : 0 < 1+t*(1-p) := by linarith [(abs_le.mp (h₁.trans ht)).1]
  have h₄ : 0 < 1+ -(t*p) := by linarith [(abs_le.mp (h₂.trans ht)).1]
  have p0 : 0 < p := by linarith
  have p1 : 0 < 1-p := by linarith
  rw [word,word,show 1-tilted p t = (1-p)*(1+ -(t*p)) by unfold tilted; ring,
    show tilted p t = p*(1+t*(1-p)) by unfold tilted; ring,
    ← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Real.log_exp]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_mul p0.ne' h₃.ne',
    Real.log_mul p1.ne' h₄.ne']
  linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) j)]

end AtomSum
