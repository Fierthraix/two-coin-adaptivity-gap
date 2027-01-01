import RareDirection
import RareRoot

/-! Parameters of the two compactified small-rate charts. -/
noncomputable section
namespace RareCoords
open Real RareRoot
open RareDirection (Param box)
open CriticalGeometry (D E)

def left (sw : Bool) (x y : ℝ) := if sw then y else x
def right (sw : Bool) (x y : ℝ) := if sw then x else y
def κ (x y : ℝ) := x*((1-y^2)/(1-x^2*y^2))^2

def U (sw : Bool) (x y t : ℝ) := left sw x y ^ 2 * t^4
def V (sw : Bool) (x y : ℝ) := right sw x y ^ 2
def W (x y t : ℝ) := κ x y * t * y
def T (sw : Bool) (x y t : ℝ) := U sw x y t + V sw x y + W x y t

def encode (sw : Bool) (x y t : ℝ) : Param :=
  (t, if sw then x^2 else 1, if sw then 1 else x^2,
   U sw x y t / T sw x y t, V sw x y / T sw x y t,
   (if sw then W x y t else -W x y t) / T sw x y t)

variable {a b x y τ : ℝ} {sw : Bool}

theorem kappa (h : Rates a b x y) : 1/16 ≤ κ x y ∧ κ x y ≤ 1 := by
  have hq : 1/2 ≤ (1-y^2)/(1-x^2*y^2) :=
    (le_div_iff₀ h.den).mpr (by linarith only [h.den_le])
  have hw : (1-y^2)/(1-x^2*y^2) ≤ 1 := (div_le_one h.den).mpr h.dy_le
  unfold κ
  constructor
  · exact le_trans (by norm_num : (1:ℝ)/16 ≤ 1/4*(1/2)^2)
      (mul_le_mul h.xlo (pow_le_pow_left₀ (by norm_num) hq 2) (by norm_num) h.x0)
  · exact (mul_le_of_le_one_left (sq_nonneg _) h.x1.le).trans (pow_le_one₀ (by linarith) hw)

theorem weigh (h : Rates a b x y) (ht : 0 < τ) (sw : Bool) :
    0 ≤ U sw x y τ ∧ 0 ≤ V sw x y ∧ 0 ≤ W x y τ ∧ 0 < T sw x y τ := by
  have hk : 0 < κ x y := by linarith only [(kappa h).1]
  have hw : 0 ≤ W x y τ := mul_nonneg (by positivity) h.y0
  have hx : 0 < x := by linarith only [h.xlo]
  refine ⟨by unfold U; positivity,sq_nonneg _,hw,?_⟩
  unfold T U V left right
  cases sw <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> positivity

theorem product (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) :
    U sw x y τ * V sw x y ≤ 10000 * W x y τ ^ 2 := by
  have hm : x^2 * τ^2 ≤ 10000 * κ x y^2 := by
    have hw := (mul_le_of_le_one_left (sq_nonneg τ) (pow_le_one₀ h.x0 h.x1.le (n:=2))).trans
      (pow_le_one₀ ht.le ht' (n:=2))
    linarith only [hw,pow_le_pow_left₀ (by norm_num) (kappa h).1 2]
  have hi := mul_le_mul_of_nonneg_right hm (sq_nonneg (τ*y))
  cases sw <;> simp only [U,V,W,left,right,ite_true,ite_false,Bool.false_eq_true] <;>
    linarith only [hi]

theorem good (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (sw : Bool) :
    encode sw x y τ ∈ box := by
  obtain ⟨hu,hv,hw,hT⟩ := weigh h ht sw
  have hb : x^2 ∈ Set.Icc (1/16:ℝ) 1 :=
    ⟨by linarith only [pow_le_pow_left₀ (by norm_num) h.xlo 2],pow_le_one₀ h.x0 h.x1.le⟩
  have h₁ : (if sw then x^2 else 1) ∈ Set.Icc (1/16:ℝ) 1 := by split <;> first | exact hb | norm_num
  have h₂ : (if sw then 1 else x^2) ∈ Set.Icc (0:ℝ) 1 := by
    split
    · norm_num
    exact ⟨sq_nonneg _,hb.2⟩
  have hu' : U sw x y τ / T sw x y τ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu hT.le,(div_le_one hT).mpr (by unfold T; linarith)⟩
  have hv' : V sw x y / T sw x y τ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv hT.le,(div_le_one hT).mpr (by unfold T; linarith)⟩
  have hw' : |(if sw then W x y τ else -W x y τ) / T sw x y τ| = W x y τ / T sw x y τ := by
    rw [abs_div,abs_of_pos hT]
    split <;> simp [abs_of_nonneg hw]
  refine ⟨⟨⟨⟨ht.le,ht'⟩,h₁,h₂,hu',hv',abs_le.mp (hw'.trans_le
    ((div_le_one hT).mpr (by unfold T; linarith)))⟩,?_⟩,?_⟩
  · change 1 ≤ U sw x y τ / _ + V sw x y / _ +
      |(if sw then W x y τ else -W x y τ) / T sw x y τ|
    rw [hw',←add_div,←add_div]
    exact (div_self hT.ne').ge
  · simp only [Set.mem_ofPred_eq,RareDirection.u,RareDirection.v,RareDirection.w,encode]
    rw [div_pow,div_mul_div_comm,←sq,←mul_div_assoc]
    split <;> first | rw [neg_sq]; exact div_le_div_of_nonneg_right (product h ht ht') (sq_nonneg _) | exact div_le_div_of_nonneg_right (product h ht ht') (sq_nonneg _)

end RareCoords
