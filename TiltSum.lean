import KernelCost

/-! Pointwise exponential tilt and recovery of target decay. -/
noncomputable section
namespace TiltSum
open GridDecode AtomSum KernelCost Realize Finset

variable {n N k l z i j : ℕ} {p : ℝ}

def deviation (p : ℝ) (k l i j : ℕ) :=
  ((i:ℝ)-p*k) - (j-p*(l:ℝ))

theorem tiltJoint (h : Scale N n) (hkl : k+l = n) (hp : 1/4 ≤ p) (hq : p ≤ 1/2)
    (hi : i ≤ k) (hj : j ≤ l) (t : ℝ) (ht : |t| ≤ 1/2) (hc : |t| = 3/(N:ℝ)^7) :
    joint p p k l (i,j) * Real.exp (t*deviation p k l i j) ≤
      Real.exp 36 * joint (tilted p t) (tilted p (-t)) k l (i,j) := by
  have h1 := tiltWord hp hq ht i (k-i)
  have h2 := tiltWord hp hq (show |-t| ≤ 1/2 by rwa [abs_neg]) j (l-j)
  rw [Nat.cast_sub hi] at h1
  rw [Nat.cast_sub hj] at h2
  obtain ⟨hlo,hx,hu⟩ := realScale h
  have hN : 0 < (N:ℝ) := by linarith
  have he : (k:ℝ)+l = n := by exact_mod_cast hkl
  have hv : 2*((k:ℝ)+l)*t^2 ≤ 36 := by
    rw [he,← sq_abs t,hc]
    field_simp
    linarith
  have g0 : 0 ≤ p := by linarith
  have g1 : 0 ≤ 1-p := by linarith
  obtain ⟨h₁,h₂⟩ := tiltRange hp hq ht
  obtain ⟨h₃,h₄⟩ := tiltRange hp hq (show |-t| ≤ 1/2 by rwa [abs_neg])
  have hh₁ : 0 ≤ tilted p t := by linarith
  have hh₂ : 0 ≤ 1-tilted p t := by linarith
  have hh₃ : 0 ≤ tilted p (-t) := by linarith
  have hh₄ : 0 ≤ 1-tilted p (-t) := by linarith
  have ht' := mul_le_mul h1 h2 (by unfold word; positivity) (by unfold word; positivity)
  let w := (k.choose i:ℝ) * (l.choose j:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left ht' hw).trans _)
  · simp only [joint,atom,word,w,deviation]
    rw [show t*(((i:ℝ)-p*k)-(j-p*(l:ℝ))) =
        t*(i-p*(i+(k-i:ℝ))) + -t*(j-p*(j+(l-j:ℝ))) by ring, Real.exp_add]
    exact le_of_eq (by ring)
  · have h' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv)
      (nn (k:=k) (l:=l) h₁ h₂ h₃ h₄ (i,j))
    apply le_trans _ h'
    rw [show 2*((k:ℝ)+l)*t^2 =
      2*(i+(k-i:ℝ))*t^2 + 2*(j+(l-j:ℝ))*(-t)^2 by ring, Real.exp_add]
    simp only [joint,atom,word,w]
    exact le_of_eq (by ring)

theorem recover {R d x y ν : ℝ} (hr : 1 ≤ R) (hn : R/8 ≤ ν)
    (hd : d = ν*y+x) :
    ker (R^3) d ≤ 64 * Real.exp (2*(|x|/R^7)) * ker (R^6) y := by
  have hR : 0 < R := by linarith
  have h₁ : R/8 * |y| ≤ |d|+|x| := by
    apply le_trans (mul_le_mul_of_nonneg_right hn (abs_nonneg y))
    rw [← abs_of_nonneg (by linarith : 0 ≤ ν), ← abs_mul, ← show d-x=ν*y by rw [hd]; ring]
    exact abs_sub _ _
  have h₂ : |y|/R^6 ≤ 8*(|d|/R^7 + |x|/R^7) := by field_simp; linarith
  have h₃ := div_le_div_of_nonneg_left (abs_nonneg d) (by positivity : 0 < R^3)
    (pow_le_pow_right₀ hr (by decide : 3 ≤ 7))
  have h₄ : 1+|y|/R^6 ≤ 8*Real.exp (|x|/R^7) * (1+|d|/R^3) := by
    have h₅ := Real.add_one_le_exp (|x|/R^7)
    have h₆ : 1 ≤ Real.exp (|x|/R^7) := Real.one_le_exp (by positivity)
    linarith [mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ |d|/R^3)]
  have e := pow_le_pow_left₀ (by positivity) h₄ 2
  unfold ker
  rw [two_mul,Real.exp_add]
  have hy : 0 < 1+|y|/R^6 := by positivity
  have hx : 0 < 1+|d|/R^3 := by positivity
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def gain (N : ℕ) := 3 / (N:ℝ)^7

def pair (N : ℕ) (p : ℝ) (k l : ℕ) (a : ℕ × ℕ) :=
    joint (tilted p (gain N)) (tilted p (-gain N)) k l a +
    joint (tilted p (-gain N)) (tilted p (gain N)) k l a

theorem gainRange (h : Scale N n) : |gain N| ≤ 1/2 := by
  have hn := (realScale h).1
  have hv : 0 < (N:ℝ) := by linarith
  unfold gain
  rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ N) (by decide : 1 ≤ 7)]

theorem tilts (h : Scale N n) (hkl : k+l = n) (hp : 1/4 ≤ p) (hq : p ≤ 1/2)
    (hi : i ≤ k) (hj : j ≤ l) :
    joint p p k l (i,j) * Real.exp (3*(|deviation p k l i j|/(N:ℝ)^7)) ≤
    Real.exp 36 * pair N p k l (i,j) := by
  have h0 := gainRange h
  have h1 := tiltRange hp hq h0
  have h2 := tiltRange hp hq (show |-gain N| ≤ 1/2 by rwa [abs_neg])
  have hv : 0 ≤ gain N := by unfold gain; positivity
  have h3 := tiltJoint h hkl hp hq hi hj
  unfold pair
  rcases le_total 0 (deviation p k l i j) with hu|hu
  · rw [abs_of_nonneg hu, show 3*(deviation p k l i j/(N:ℝ)^7) = gain N * deviation p k l i j by unfold gain; ring]
    exact (h3 (gain N) h0 (by rw [abs_of_nonneg hv]; rfl)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (nn h2.1 h2.2 h1.1 h1.2 _)) (by positivity))
  · rw [abs_of_nonpos hu, show 3*(-deviation p k l i j/(N:ℝ)^7) =
        -gain N * deviation p k l i j by unfold gain; ring]
    have t := h3 (-gain N) (by rwa [abs_neg]) (by rw [abs_neg,abs_of_nonneg hv]; rfl)
    rw [neg_neg] at t
    exact t.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (nn h1.1 h1.2 h2.1 h2.2 _)) (by positivity))

theorem algebra {u v r d y A C : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h1 : u * Real.exp (3*y) ≤ Real.exp 36 * v)
    (h2 : d ≤ 64 * Real.exp (2*y) * A) :
    u * (C * Real.exp y * d^2 * r) ≤
      (64*C*Real.exp 36*A) * (v * (d*r)) := by
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_right (hd.trans h2) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
    (show 0 ≤ d*r by positivity)) (show 0 ≤ 64*C*A by positivity) |>.trans
    (le_of_eq (show 64*C*A * (Real.exp 36 * v * (d*r)) =
      64*C*Real.exp 36*A*(v*(d*r)) by ring)))
  rw [show 3*y = y+2*y by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left h2
    (show 0 ≤ u*C*Real.exp y*d*r by positivity)]

end TiltSum
