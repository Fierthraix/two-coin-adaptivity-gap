import Parameters

noncomputable section
open CriticalGeometry Real Set
namespace Parameters

def A (p : Param) (s c : ℝ) := w p * (1-l p ^ 2) / (c^2 + l p ^ 2 * (τ p*s)^2)^2
def B' (p : Param) (s c : ℝ) := -((1-w p)*(1-μ p ^ 2) / (s^2+u p ^ 2*c^2)^2)

variable {p : Param} {s c : ℝ}

theorem gaps (hp : p ∈ compactBox) :
    0 < 1-l p ^2 ∧ 0 < 1-μ p ^2 ∧ 0 < 1-l p ^2*μ p ^2 := by
  obtain ⟨_,hl,hm,_⟩ := rates hp
  have hl' := pow_le_pow_left₀ hl.1 hl.2 2
  have hm' := pow_le_pow_left₀ hm.1 hm.2 2
  exact ⟨by linarith,by linarith,by linarith [mul_le_mul hl' hm' (sq_nonneg _) (sq_nonneg _)]⟩

theorem norm_pos (hp : p ∈ compactBox) (hs : 0 < s) (hc : 0 < c) :
    0 < A p s c ^ 2 + B' p s c ^ 2 := by
  obtain ⟨hl,hm,_⟩ := gaps hp
  have hw := (rates hp).2.2.2.2
  rcases eq_or_lt_of_le hw.1 with hz | h
  · have hb : B' p s c < 0 := by unfold B'; rw [← hz]; norm_num; positivity
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hb)
  · have ha : 0 < A p s c := by unfold A; positivity
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)

theorem scaled_components (hp : p ∈ compactBox) (ht : 0 < τ p)
    (hw : w p = ratio (τ p) (l p) (μ p)) (s c : ℝ) :
    let m := 2 * (l p * τ p ^ 3 + μ p) * s * c
    W (τ p) (l p) (τ p*s) c = m * A p s c ∧
    Z (τ p) (μ p) (τ p*s) c = m * B' p s c := by
  dsimp only
  have h₁ : (l p*τ p^3+μ p)*w p = l p*τ p^3 := by
    rw [hw,ratio]
    split
    · next h =>
        have hx := (rates hp).2.1.1
        have hy := (rates hp).2.2.1.1
        have hh : 0 ≤ l p*τ p^3 := by positivity
        linarith
    · next h => exact mul_div_cancel₀ _ h
  have h₂ : (l p*τ p^3+μ p)*(1-w p) = μ p := by linarith
  constructor
  · rw [W,show 4 = 2*2 by decide, pow_mul, Lsq, A,←mul_div_assoc]
    congr 1
    linear_combination (-2*s*c*(1-l p^2)) * h₁
  · have hb : B (μ p) (τ p*s) c ^ 4 = τ p^4 * (s^2 + u p^2*c^2)^2 := by
      rw [show 4 = 2*2 by decide,pow_mul,Bsq]
      unfold μ; ring
    rw [Z,hb,B',mul_neg,←mul_div_assoc,div_mul_eq_div_div,neg_inj]
    congr 1
    rw [div_eq_iff (by positivity)]
    linear_combination (-2*τ p^4*s*c*(1-μ p^2)) * h₂


theorem frame (hp : p ∈ compactBox) (ht : 0 < τ p)
    (hw : w p = ratio (τ p) (l p) (μ p)) (hs : 0 < s) (hc : 0 < c) :
    let a := A p s c
    let b := B' p s c
    let r := W (τ p) (l p) (τ p*s) c
    let t := Z (τ p) (μ p) (τ p*s) c
    a / length a b = ex r t ∧ b / length a b = ey r t := by
  dsimp only
  obtain ⟨hr,hz⟩ := scaled_components hp ht hw s c
  rw [hr,hz]
  have hn := norm_pos hp hs hc
  have hl : 0 < length (A p s c) (B' p s c) := sqrt_pos.mpr hn
  have hx := (rates hp).2.1.1
  have hy := (rates hp).2.2.1.1
  rcases eq_or_lt_of_le (by positivity : 0 ≤ l p * τ p ^ 3 + μ p) with he | he
  · have ha : w p = 1 := by rw [hw,ratio,ite_eq_left he.symm]
    have hb : B' p s c = 0 := by simp [B',ha]
    have hh : 0 < A p s c := by
      have hg := (gaps hp).1
      unfold A
      rw [ha]
      positivity
    simp [← he,hb,ex,ey,length,sqrt_sq hh.le,hh.ne']
  · have hpos : 0 < 2*(l p * τ p ^ 3 + μ p)*s*c := by positivity
    generalize 2*(l p * τ p ^ 3 + μ p)*s*c = m at *
    have heq : length (m * A p s c) (m * B' p s c) =
        m * length (A p s c) (B' p s c) := by
      unfold length
      rw [mul_pow,mul_pow,←mul_add,sqrt_mul (sq_nonneg _),sqrt_sq hpos.le]
    rw [ex,ey,heq,ite_eq_right (mul_pos hpos hl).ne',ite_eq_right (mul_pos hpos hl).ne',
      mul_div_mul_left _ _ hpos.ne',mul_div_mul_left _ _ hpos.ne']
    exact ⟨rfl,rfl⟩

end Parameters
