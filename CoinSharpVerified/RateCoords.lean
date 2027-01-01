import CriticalGeometry

/-! Inversion of the two rate coordinates in §4 of SharpUpper.
The formulas use square roots of the odds so they extend to equal rates
and to either unbiased tape without a branch test. -/
noncomputable section
namespace RateCoords
open CriticalGeometry

def odds (a : ℝ) := Real.sqrt ((1-a)/a)
def l (a b : ℝ) := (odds a * odds b - 1)/(odds a * odds b + 1)
def u (a b : ℝ) := (odds a - odds b)/(odds a + odds b)

variable {a b x y : ℝ}

private theorem odds_eq (ha : 0 < a) (ha' : a < 1) :
    a * odds a ^ 2 = 1-a := by
  rw [odds, Real.sq_sqrt (div_nonneg (by linarith) ha.le),mul_div_cancel₀ _ ha.ne']

private theorem odds_ge (ha : 0 < a) (ha' : a ≤ 1/2) : 1 ≤ odds a := by
  unfold odds
  exact Real.one_le_sqrt.mpr ((le_div_iff₀ ha).mpr (by linarith))

private theorem odds_antitone (ha : 0 < a) (hab : a ≤ b) : odds b ≤ odds a :=
  Real.sqrt_le_sqrt ((div_le_div_iff₀ (ha.trans_le hab) ha).mpr (by linarith))

theorem order (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    0 ≤ u a b ∧ u a b ≤ l a b ∧ l a b ≤ 9/10 := by
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans_le hab
  have hxy := odds_antitone ha₀ hab
  have hy := odds_ge hb₀ hb
  have hx := hy.trans hxy
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := zero_lt_one.trans_le hy
  have hu : odds a * odds b ≤ 19 := by
    apply (mul_le_mul_of_nonneg_left hxy hx₀.le).trans
    rw [← sq]
    apply le_of_mul_le_mul_left _ ha₀
    rw [odds_eq ha₀ (by linarith)]
    linarith
  unfold l u
  refine ⟨div_nonneg (sub_nonneg.mpr hxy) (by positivity),?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n:=2)) hx₀.le
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

private theorem relations (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    (1-2*a)*(1+l a b*u a b) = l a b+u a b ∧
    (1-2*b)*(1-l a b*u a b) = l a b-u a b := by
  have hb₀ := ha.trans_le hab
  have hx := zero_lt_one.trans_le (odds_ge ha (hab.trans hb))
  have hy := zero_lt_one.trans_le (odds_ge hb₀ hb)
  have he := odds_eq ha (by linarith)
  have hf := odds_eq hb₀ (by linarith)
  unfold l u
  constructor
  · field_simp
    linear_combination -4 * odds b * he
  · field_simp
    linear_combination -4 * odds a * hf

private theorem recover (hx : x ∈ Set.Icc (0:ℝ) (9/10)) (hy : y ∈ Set.Icc (0:ℝ) (9/10))
    (h : (1-2*a)*(1+x*y) = x+y ∧ (1-2*b)*(1-x*y) = x-y) :
    1-a-b = D x y ∧ b-a = E x y := by
  have hd : 0 < 1-x^2*y^2 := by
    have hxy := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
    linarith only [pow_le_pow_left₀ (mul_nonneg hx.1 hy.1) hxy 2]
  unfold D E
  constructor
  · rw [eq_div_iff hd.ne']
    linear_combination ((1-x*y)/2) * h.1 + ((1+x*y)/2) * h.2
  · rw [eq_div_iff hd.ne']
    linear_combination ((1-x*y)/2) * h.1 - ((1+x*y)/2) * h.2

theorem spec (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    l a b ∈ Set.Icc 0 (9/10) ∧ u a b ∈ Set.Icc 0 (9/10) ∧
    1-a-b = D (l a b) (u a b) ∧ b-a = E (l a b) (u a b) := by
  obtain ⟨hu,hu',hl⟩ := order ha hab hb
  have hx : l a b ∈ Set.Icc (0:ℝ) (9/10) := ⟨hu.trans hu',hl⟩
  have hy : u a b ∈ Set.Icc (0:ℝ) (9/10) := ⟨hu,hu'.trans hl⟩
  exact ⟨hx,hy,recover hx hy (relations (by linarith : 0 < a) hab hb)⟩

theorem spec_swap (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    u a b ∈ Set.Icc 0 (9/10) ∧ l a b ∈ Set.Icc 0 (9/10) ∧
    1-a-(1-b) = D (u a b) (l a b) ∧ (1-b)-a = E (u a b) (l a b) := by
  obtain ⟨hx,hy,hd,he⟩ := spec ha hab hb
  refine ⟨hy,hx,?_,?_⟩
  · rw [show 1-a-(1-b) = b-a by ring,he,D,E,mul_comm (u a b ^ 2)]
  · rw [show (1-b)-a = 1-a-b by ring,hd,E,D,mul_comm (u a b ^ 2)]

theorem odds_swap (b : ℝ) : odds (1-b) = (odds b)⁻¹ := by
  rw [odds,odds,sub_sub_cancel,← Real.sqrt_inv,inv_div]

theorem l_swap (a : ℝ) (hb : 0 < b) (hb' : b < 1) : l a (1-b) = u a b := by
  have h : 0 < odds b := Real.sqrt_pos.mpr (div_pos (by linarith) hb)
  rw [l,odds_swap,u]
  field_simp

theorem u_swap (a : ℝ) (hb : 0 < b) (hb' : b < 1) : u a (1-b) = l a b := by
  have h : 0 < odds b := Real.sqrt_pos.mpr (div_pos (by linarith) hb)
  rw [u,odds_swap,l]
  field_simp

/-- The same formulas work up to b = 1-a, with either coordinate larger. -/
theorem spec_full (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1-a) :
    l a b ∈ Set.Icc 0 (9/10) ∧ u a b ∈ Set.Icc 0 (9/10) ∧
    1-a-b = D (l a b) (u a b) ∧ b-a = E (l a b) (u a b) := by
  rcases le_total b (1/2) with h|h
  · exact spec ha hab h
  · have he := spec_swap ha (by linarith : a ≤ 1-b) (by linarith)
    rw [l_swap a (by linarith : 0 < b) (by linarith),
      u_swap a (by linarith : 0 < b) (by linarith),sub_sub_cancel] at he
    exact he

theorem biases (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    1-2*a = (l a b + u a b)/(1+l a b*u a b) ∧
    1-2*b = (l a b - u a b)/(1-l a b*u a b) := by
  obtain ⟨hx,hy,_⟩ := spec ha hab hb
  have hp := mul_nonneg hx.1 hy.1
  have hq := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
  rw [eq_div_iff (by linarith : 1+l a b*u a b ≠ 0),
      eq_div_iff (by linarith : 1-l a b*u a b ≠ 0)]
  exact relations (by linarith) hab hb

private theorem bounds_D (hx : x ∈ Set.Icc (0:ℝ) (9/10)) (hy : y ∈ Set.Icc (0:ℝ) (9/10)) :
    (19/100)*x ≤ D x y ∧ D x y ≤ x := by
  have hxy := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
  have hd : 0 < 1-x^2*y^2 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg hx.1 hy.1) hxy 2]
  have ht := mul_nonneg (sq_nonneg x) (sq_nonneg y)
  have h₁ : 19/100 ≤ 1-y^2 := by linarith only [pow_le_pow_left₀ hy.1 hy.2 2]
  have h₂ : x^2*y^2 ≤ y^2 :=
    mul_le_of_le_one_left (sq_nonneg y) (by linarith only [pow_le_pow_left₀ hx.1 hx.2 2])
  rw [D,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · apply le_trans (b:=(19/100)*x) (mul_le_of_le_one_right
      (mul_nonneg (by norm_num) hx.1) (sub_le_self _ ht))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ hx.1
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) hx.1

/-- Bounds independent of the ordering of the coordinates. -/
theorem bounds (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1-a) :
    (19/100)*l a b ≤ 1-a-b ∧ 1-a-b ≤ l a b ∧
    (19/100)*u a b ≤ b-a ∧ b-a ≤ u a b := by
  obtain ⟨hx,hy,hd,he⟩ := spec_full ha hab hb
  have he' : b-a = D (u a b) (l a b) := by
    rw [he,D,E,mul_comm (u a b ^ 2)]
  rw [hd,he']
  exact ⟨(bounds_D hx hy).1,(bounds_D hx hy).2,bounds_D hy hx⟩

theorem zero (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1-a) :
    (l a b = 0 ↔ a+b = 1) ∧ (u a b = 0 ↔ a=b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds ha hab hb
  constructor <;> constructor <;> intro h <;> linarith

end RateCoords

