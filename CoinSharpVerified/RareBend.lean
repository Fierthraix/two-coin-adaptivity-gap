import RareCoords

/-! Exact factorization of acceleration projected on the fixed axes. -/
noncomputable section
namespace RareBend
open Real RareRoot RareCoords
open CriticalGeometry (D E length)

def ω (sw : Bool) (S X Y : ℝ) := left sw X Y / S
def η (sw : Bool) (x y S τ X Y : ℝ) :=
  (right sw X Y - E x y / D x y * left sw X Y)/(S*r x y*τ)

def dot (sw : Bool) (x y S τ X Y t : ℝ) :=
  ω sw S X Y * RareDirection.e₁ (encode sw x y τ) t +
  η sw x y S τ X Y * RareDirection.e₂ (encode sw x y τ) t

def amp (sw : Bool) (x y S τ t : ℝ) :=
  S * τ^3 * ((1-x^2)*(1-x^2*y^2) / x) * T sw x y τ /
    (GraphPhase.A τ (left sw x y) t ^ 2 * GraphPhase.B τ (right sw x y) t ^ 2)

variable {a b x y τ S t : ℝ} {sw : Bool}

private theorem identity (l m s c : ℝ) :
    l^2*(s^2+m^2*c^2)^2 - m^2*(c^2+l^2*s^2)^2 =
      (1-l^2*m^2)*(l^2*s^4-m^2*c^4) := by ring

theorem shear (h : Rates a b x y) : E x y / D x y = y*(1-x^2)/(x*(1-y^2)) := by
  have hd := h.den
  have hp : 0 < x := by linarith only [h.xlo]
  have hy := h.dy
  have hd' : 0 < 1-y^2*x^2 := by rwa [mul_comm (y^2)]
  unfold E D
  field_simp

theorem align (h : Rates a b x y) :
    (1-x^2)*(1-x^2*y^2) / x * κ x y = r x y*(1-y^2) := by
  have hd := h.den
  have hp : 0 < x := by linarith only [h.xlo]
  unfold κ r
  field_simp

def orient (sw : Bool) (x A B : ℝ) := if sw then x*B^2 else -(x*A^2)

theorem numerator (h : Rates a b x y) (sw : Bool) (X Y s c : ℝ) :
    let l := left sw x y
    let m := right sw x y
    let A := c^2+l^2*s^2
    let B := s^2+m^2*c^2
    X*l*(1-l^2)*B^2 - Y*m*(1-m^2)*A^2 =
    (1-x^2)*(1-x^2*y^2)/x *
      (left sw X Y*(l^2*s^4-m^2*c^4) +
        (right sw X Y-E x y / D x y*left sw X Y)/r x y*κ x y*orient sw y A B) := by
  intro l m A B
  have hx : 0 < x := by linarith only [h.xlo]
  have hy := h.dy
  have hr := h.rpos
  have hm : l^2*B^2 - m^2*A^2 = (1-x^2*y^2)*(l^2*s^4-m^2*c^4) := by
    refine (identity l m s c).trans ?_
    cases sw <;> simp only [l,m,left,right,ite_true,ite_false,Bool.false_eq_true]
    ring
  rw [mul_add,show (1-x^2)*(1-x^2*y^2)/x * (left sw X Y*(l^2*s^4-m^2*c^4)) =
      (1-x^2)/x * left sw X Y * ((1-x^2*y^2)*(l^2*s^4-m^2*c^4)) by ring,←hm,
     ←mul_assoc _ _ (orient sw y A B),←mul_assoc _ _ (κ x y),mul_right_comm _ _ (κ x y),align h,shear h]
  cases sw <;> simp only [l,m,left,right,orient,ite_true,ite_false,Bool.false_eq_true] <;>
    field_simp <;> ring

theorem values (sw : Bool) (x y τ t : ℝ) :
    let l := left sw x y
    let m := right sw x y
    let c := cos (τ*t)
    let A := GraphPhase.A τ l t
    let B := GraphPhase.B τ m t
    RareDirection.U (encode sw x y τ) t =
      (l^2*sin (τ*t)^4 - m^2*c^4) / T sw x y τ ∧
    RareDirection.V (encode sw x y τ) t =
      κ x y * τ * orient sw y A B / T sw x y τ := by
  intro l m c A B
  let s := SymbolFamily.S τ t
  constructor
  · change U sw x y τ / T sw x y τ * s^4 - V sw x y / T sw x y τ * c^4 = _
    rw [←SymbolFamily.times_S]
    unfold U V l m s
    ring
  · cases sw <;>
      simp only [RareDirection.V,RareDirection.B,RareDirection.a,RareDirection.b,
        RareDirection.w,RareDirection.s,RareDirection.τ,RareDirection.c,encode,
        A,B,l,m,GraphPhase.A,GraphPhase.B,orient,W,left,right,
        ite_true,ite_false,Bool.false_eq_true,SymbolFamily.times_S] <;> ring

theorem trig (ht : 0 < τ) (ht' : τ ≤ 1) (hw : t ∈ Parameters.window) :
    0 < sin (τ*t) ∧ 0 < cos (τ*t) := by
  obtain ⟨hs,_,hc⟩ := Parameters.trig ⟨ht.le,ht'⟩ hw
  constructor <;> linarith

theorem multiply (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (hS : 0 < S)
    (hw : t ∈ Parameters.window) (sw : Bool) (X Y : ℝ) :
    amp sw x y S τ t * RareDirection.size (encode sw x y τ) t * dot sw x y S τ X Y t =
      GraphPhase.accel τ (left sw x y) (right sw x y) X Y t := by
  let p := encode sw x y τ
  have hp := good h ht ht' sw
  have hh : 0 < length (RareDirection.U p t) (RareDirection.V p t) :=
    sqrt_pos.mpr (RareDirection.normPos hp hw)
  have h₁ : RareDirection.size p t * dot sw x y S τ X Y t =
      2*SymbolFamily.S τ t*cos (τ*t) * (ω sw S X Y * RareDirection.U p t +
        η sw x y S τ X Y * RareDirection.V p t) := by
    unfold dot RareDirection.size RareDirection.e₁ RareDirection.e₂
    change 2*SymbolFamily.S τ t*cos (τ*t)*length (RareDirection.U p t) (RareDirection.V p t) *
      (ω sw S X Y*(RareDirection.U p t / length (RareDirection.U p t) (RareDirection.V p t)) +
      η sw x y S τ X Y*(RareDirection.V p t / length (RareDirection.U p t) (RareDirection.V p t))) = _
    field_simp
  have hT := (weigh h ht sw).2.2.2
  have hr := h.rpos
  obtain ⟨hU,hV⟩ := values sw x y τ t
  let l := left sw x y
  let m := right sw x y
  let A := GraphPhase.A τ l t
  let B := GraphPhase.B τ m t
  obtain ⟨hs,hc⟩ := trig ht ht' hw
  have hA : 0 < A := by unfold A GraphPhase.A; positivity
  have hB : 0 < B := by unfold B GraphPhase.B; positivity
  have hx : 0 < x := by linarith only [h.xlo]
  have he : (S*τ^3*((1-x^2)*(1-x^2*y^2)/x)*T sw x y τ) *
      (ω sw S X Y * RareDirection.U p t + η sw x y S τ X Y * RareDirection.V p t) =
      τ^3*(X*l*(1-l^2)*B^2-Y*m*(1-m^2)*A^2) := by
    unfold A B GraphPhase.A GraphPhase.B l m
    rw [hU,hV,numerator h sw X Y (sin (τ*t)) (cos (τ*t))]
    unfold ω η GraphPhase.A GraphPhase.B
    field_simp
  rw [mul_assoc,h₁,amp,div_mul_eq_mul_div,mul_left_comm,he,GraphPhase.accel]
  change 2*SymbolFamily.S τ t*cos (τ*t) * _ / (A^2*B^2) =
    2*τ^2*sin (τ*t)*cos (τ*t)*(X*l*(1-l^2)/A^2-Y*m*(1-m^2)/B^2)
  rw [← SymbolFamily.times_S]
  field_simp

end RareBend
