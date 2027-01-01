import RareRoot
import ShearMass
import Centered
import IntegerCounts

/-! The two sheared physical constraints for ordered small rates.
Use sign -1 in ShearMass, so the transverse residuals are I-J and
2(I+J) - 2(E/D)(I-J). The latter loses no longitudinal drift. -/
noncomputable section
namespace RareStrip
open Real Finset Oscillatory IntegerCounts Localization
open LocalMass RareRoot
open CriticalGeometry (D E)

def massC : ℝ := 1119744

theorem massC_pos : 0 < massC := by norm_num [massC]

variable {N K F : ℕ} {H a b x y τ W u v d₀ R : ℝ} {G : Finset Cell}

theorem coords (i : Cell) (z : Point) :
    Centered.d (embed i-z) = (i.1:ℝ)-Centered.d z ∧
    Centered.X (embed i-z) = X i-Centered.X z ∧
    Centered.Y (embed i-z) = Y i-Centered.Y z := by
  simp [embed,Centered.d,Centered.X,Centered.Y,X,Y]
  constructor <;> ring

open ShearMass (I J)

theorem shear (h : Rates a b x y) (u v : ℝ) (i : Cell) (hi : i.1 ≤ N) :
    Y i-v-E x y / D x y*(X i-u) =
      4*I a i - (2+2*(E x y / D x y))*(I a i+(-1)*J N b i) -
        ((2+2*(E x y / D x y))*(-1)*N*b+v-E x y / D x y*u) := by
  have hd : 0 < D x y := by linarith only [h.Dlo]
  have he : ShearMass.driftX a b (-1) = E x y / D x y * ShearMass.driftY a b (-1) := by
    rw [show ShearMass.driftX a b (-1) = E x y by
          unfold ShearMass.driftX; rw [← h.he]; ring,
        show ShearMass.driftY a b (-1) = D x y by
          unfold ShearMass.driftY; rw [← h.hd]; ring,div_mul_cancel₀ _ hd.ne']
  rw [← ShearMass.correctX a b (-1) v u i hi he]
  unfold wide narrow X Y
  ring

theorem longitudinal (h : Rates a b x y) (u d₀ : ℝ) (i : Cell) (hi : i.1 ≤ N) :
    I a i+(-1)*J N b i-(u/2+D x y*d₀+N*b) =
      (X i-u+2*D x y*((i.1:ℝ)-d₀))/2 := by
  unfold I J X
  rw [Nat.cast_sub hi,← h.hd]
  ring

private theorem core (h : Rates a b x y) (hH : 1 ≤ H) (hr : √H ≤ H*R)
    (ht : 0 < τ) (hw : 1 ≤ W)
    (hc : Cube N K F 2 H a b G) (t : Tape.Tree)
    (h₁ : ∀ i ∈ G, |Y i-v-E x y / D x y*(X i-u)| ≤ W*H*r x y*τ)
    (h₂ : ∀ i ∈ G, |X i-u+2*D x y*((i.1:ℝ)-d₀)| ≤ 3*W*H*R) :
    (∑ i ∈ G, fraction t N i) ≤ massC*W^2*H^2*R*(r x y*τ+1/√H) := by
  have hp := h.rpos
  have H₀ := zero_lt_one.trans_le hH
  have W₀ := zero_lt_one.trans_le hw
  have hs := one_le_sqrt.mpr hH
  have hd : 0 < D x y := by linarith only [h.Dlo]
  have he : |E x y / D x y| ≤ 1 := by
    rw [abs_div,abs_of_pos hd,abs_of_nonneg h.Elo]
    apply (div_le_one hd).mpr
    linarith only [h.he,h.hd,h.b1]
  let w := 2*W*(H*r x y*τ+√H)
  let z := 2*W*H*R
  have hw' : 2*√H ≤ w := by
    unfold w
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ H*r x y*τ)).trans
      (le_mul_of_one_le_left (by positivity) hw)
  have hz' : 2*√H ≤ z := by
    unfold z
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hr.trans (le_mul_of_one_le_left ((sqrt_nonneg H).trans hr) hw)) (by norm_num)
  have hh : ShearMass.Assumptions H (2*√H) a b (-1) :=
    ⟨by linarith only [hs],by linarith only [hs],H₀.le,
     ⟨h.a0.le,by linarith only [h.a1]⟩,⟨h.b0.le,by linarith only [h.b1]⟩,by norm_num⟩
  have hcw : |E x y / D x y| * (2*√H) ≤ 5*w :=
    (mul_le_of_le_one_left (by positivity) he).trans (by linarith only [hw',hs])
  have h₃ : (∑ i ∈ G, fraction t N i) ≤ 279936*w*z := by
    apply ShearMass.sheared (u:=((2+2*(E x y / D x y))*(-1)*N*b+v-E x y / D x y*u))
      (v:=u/2+D x y*d₀+N*b) hh hc t hw' hz' hcw
    · intro i hi
      rw [← shear h u v i (hc _ _ _ hi).1]
      apply (h₁ i hi).trans
      unfold w
      linarith only [mul_nonneg W₀.le (sqrt_nonneg H),
        mul_nonneg W₀.le (show 0 ≤ H*r x y*τ by positivity)]
    · intro i hi
      rw [longitudinal h u d₀ i (hc _ _ _ hi).1,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      unfold z
      linarith only [h₂ i hi,abs_nonneg (X i-u+2*D x y*((i.1:ℝ)-d₀))]
  have hdiv : H*(1/√H) = √H := by
    rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),←sq,sq_sqrt H₀.le]
  apply h₃.trans_eq
  unfold w z massC
  rw [show H*r x y*τ+√H = H*(r x y*τ+1/√H) by rw [mul_add,hdiv,mul_assoc]]
  ring


theorem tangent (h : Rates a b x y) (hH : 1 ≤ H) (hr : √H ≤ H*r x y)
    (ht : 0 < τ) (hw : 1 ≤ W)
    (hc : Cube N K F 2 H a b G) (t : Tape.Tree)
    (h₁ : ∀ i ∈ G, |Y i-v-E x y / D x y*(X i-u)| ≤ W*H*r x y*τ)
    (h₂ : ∀ i ∈ G, |X i-u+2*D x y*((i.1:ℝ)-d₀)| ≤ W*H*r x y) :
    (∑ i ∈ G, fraction t N i) ≤ massC*W^2*H^2*r x y*(r x y*τ+1/√H) := by
  apply core (d₀:=d₀) h hH hr ht hw hc t h₁
  intro i hi
  linarith only [h₂ i hi,abs_nonneg (X i-u+2*D x y*((i.1:ℝ)-d₀))]

theorem box (h : Rates a b x y) (hH : 1 ≤ H)
    (ht : 0 < τ) (hw : 1 ≤ W)
    (hc : Cube N K F 2 H a b G) (t : Tape.Tree)
    (h₁ : ∀ i ∈ G, |Y i-v-E x y / D x y*(X i-u)| ≤ W*H*r x y*τ)
    (h₂ : ∀ i ∈ G, |X i-u| ≤ W*H) :
    (∑ i ∈ G, fraction t N i) ≤ massC*W^2*H^2*(r x y*τ+1/√H) := by
  have h₀ := zero_lt_one.trans_le hH
  have hr : √H ≤ H*(1:ℝ) := by
    rw [mul_one]
    exact (sqrt_le_iff.mpr ⟨h₀.le, by nlinarith only [hH]⟩)
  rw [← mul_one (massC*W^2*H^2)]
  apply core (d₀:=(K:ℝ)) h hH hr ht hw hc t h₁
  intro i hi
  have hk := (hc i.1 i.2.1 i.2.2 hi).2.1
  have hk' : |(i.1:ℝ)-K| ≤ H := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (i.1:ℝ) ≤ K by exact_mod_cast hk.1))]
    exact hk.2.2.2.1
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (show 0 < D x y by linarith only [h.Dlo])]
  have hd : 2*D x y*|(i.1:ℝ)-K| ≤ 2*H :=
    (mul_le_mul (mul_le_of_le_one_right (by norm_num) h.Dhi) hk' (abs_nonneg _)
      (by norm_num))
  linarith only [h₂ i hi,hd,le_mul_of_one_le_left h₀.le hw]

/-- Direct specialization to the integer translation used by convolution. -/
theorem tangent_at (z : Point) (h : Rates a b x y) (hH : 1 ≤ H) (hr : √H ≤ H*r x y)
    (ht : 0 < τ) (hw : 1 ≤ W)
    (hc : Cube N K F 2 H a b G) (t : Tape.Tree)
    (h₁ : ∀ i ∈ G, |Centered.Y (embed i-z)-E x y / D x y*Centered.X (embed i-z)| ≤
      W*H*r x y*τ)
    (h₂ : ∀ i ∈ G, |Centered.X (embed i-z)+2*D x y*Centered.d (embed i-z)| ≤ W*H*r x y) :
    (∑ i ∈ G, fraction t N i) ≤ massC*W^2*H^2*r x y*(r x y*τ+1/√H) := by
  apply tangent (u:=Centered.X z) (v:=Centered.Y z) (d₀:=Centered.d z) h hH hr ht hw hc t
  · intro i hi
    rw [← (coords i z).2.2,← (coords i z).2.1]
    exact h₁ i hi
  · intro i hi
    rw [← (coords i z).2.1,← (coords i z).1]
    exact h₂ i hi

theorem box_at (z : Point) (h : Rates a b x y) (hH : 1 ≤ H)
    (ht : 0 < τ) (hw : 1 ≤ W)
    (hc : Cube N K F 2 H a b G) (t : Tape.Tree)
    (h₁ : ∀ i ∈ G, |Centered.Y (embed i-z)-E x y / D x y*Centered.X (embed i-z)| ≤
      W*H*r x y*τ)
    (h₂ : ∀ i ∈ G, |Centered.X (embed i-z)| ≤ W*H) :
    (∑ i ∈ G, fraction t N i) ≤ massC*W^2*H^2*(r x y*τ+1/√H) := by
  apply box (u:=Centered.X z) (v:=Centered.Y z) h hH ht hw hc t
  · intro i hi
    rw [← (coords i z).2.2,← (coords i z).2.1]
    exact h₁ i hi
  · intro i hi
    rw [← (coords i z).2.1]
    exact h₂ i hi

end RareStrip

