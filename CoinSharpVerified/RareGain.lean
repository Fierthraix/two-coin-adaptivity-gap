import RareBend

noncomputable section
namespace RareGain
open Real RareRoot RareCoords RareBend

variable {a b x y τ S t : ℝ}

theorem bounds (h : Rates a b x y) (sw : Bool) :
    left sw x y ∈ Set.Icc (0:ℝ) 1 ∧ right sw x y ∈ Set.Icc (0:ℝ) 1 := by
  have hh : x ∈ Set.Icc (0:ℝ) 1 := ⟨h.x0,h.x1.le⟩
  have hh' : y ∈ Set.Icc (0:ℝ) 1 := ⟨h.y0,h.y1.le⟩
  cases sw
  · exact ⟨hh, hh'⟩
  · exact ⟨hh', hh⟩

theorem denominators (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hw : t ∈ Parameters.window) (sw : Bool) :
    GraphPhase.A τ (left sw x y) t ∈ Set.Ioc (0:ℝ) 1 ∧
    GraphPhase.B τ (right sw x y) t ∈ Set.Ioc (0:ℝ) 1 := by
  obtain ⟨hl,hm⟩ := bounds h sw
  obtain ⟨hs,hc⟩ := trig ht ht' hw
  have hu := mul_le_of_le_one_left (sq_nonneg (sin (τ*t))) (pow_le_one₀ hl.1 hl.2 (n:=2))
  have hv := mul_le_of_le_one_left (sq_nonneg (cos (τ*t))) (pow_le_one₀ hm.1 hm.2 (n:=2))
  unfold GraphPhase.A GraphPhase.B
  exact ⟨⟨by positivity,by linarith only [hu,sin_sq_add_cos_sq (τ*t)]⟩,
    by positivity,by linarith only [hv,sin_sq_add_cos_sq (τ*t)]⟩

theorem major (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hw : t ∈ Parameters.window) (sw : Bool) :
    GraphPhase.A τ (left sw x y) t ^ 2 * GraphPhase.B τ (right sw x y) t ^ 2 ≤
      10000*T sw x y τ := by
  obtain ⟨hA,hB⟩ := denominators h ht ht' hw sw
  have hb := trig ht ht' hw
  have hz := (bounds h sw).2
  have hw₀ := (weigh h ht sw).2.2.1
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hA.1.le hA.2))
  have hh := pow_le_pow_left₀ hb.1.le (Parameters.trig ⟨ht.le,ht'⟩ hw).2.1 2
  have hi := mul_le_of_le_one_right (sq_nonneg (right sw x y)) (cos_sq_le_one (τ*t))
  have hv : GraphPhase.B τ (right sw x y) t ≤ 4*τ^2+right sw x y ^ 2 :=
    by unfold GraphPhase.B; linarith only [hh,hi]
  have hu := pow_le_pow_left₀ hB.1.le hv 2
  have hl := pow_le_pow_left₀ (by norm_num) h.xlo 2
  unfold T U V
  cases sw
  · change GraphPhase.B τ y t ^ 2 ≤ 10000*(x^2*τ^4+y^2+_)
    change GraphPhase.B τ y t ^ 2 ≤ (4*τ^2+y^2)^2 at hu
    have h₁ : y^4 ≤ y^2 := pow_le_pow_of_le_one h.y0 h.y1.le (by decide)
    linarith only [hu,hw₀,h₁,sq_nonneg (4*τ^2-y^2),
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ τ^4),sq_nonneg y,show 0 ≤ τ^4 by positivity]
  · exact le_trans (pow_le_one₀ hB.1.le hB.2) (by
      change (1:ℝ) ≤ 10000*(y^2*τ^4+x^2+_)
      linarith only [hl,hw₀,show 0 ≤ y^2*τ^4 by positivity])

def Q (a S τ : ℝ) := S*a*τ^3/10000

theorem gain (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (hS : 0 < S)
    (hw : t ∈ Parameters.window) (sw : Bool) :
    Q a S τ ≤ amp sw x y S τ t := by
  obtain ⟨hA,hB⟩ := denominators h ht ht' hw sw
  have hp : 0 < x := by linarith only [h.xlo]
  have ha := h.a0
  have hu := (weigh h ht sw).2.2.2
  have h₁ : a ≤ (1-x^2)*(1-x^2*y^2)/x := by
    rw [le_div_iff₀ hp]
    exact (mul_le_of_le_one_right ha.le h.x1.le).trans (h.alo.trans
      (mul_le_mul_of_nonneg_left h.dy_le h.dx.le))
  have h₂ := hA.1
  have h₃ := hB.1
  unfold Q amp
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (major h ht ht' hw sw)
    (by positivity : 0 ≤ S*a*τ^3/10000)).trans
  rw [show S*a*τ^3/10000*(10000*T sw x y τ) = S*τ^3*a*T sw x y τ by ring]
  gcongr

theorem projection {C : ℝ} (h : Rates a b x y) (ht : 0 < τ) (ht' : τ ≤ 1) (hS : 0 < S)
    (hw : t ∈ Parameters.window) (sw : Bool)
    (hb : 1 ≤ C * RareDirection.size (encode sw x y τ) t) (X Y : ℝ) :
    Q a S τ * |dot sw x y S τ X Y t| ≤
       C*|GraphPhase.accel τ (left sw x y) (right sw x y) X Y t| := by
  have hv := RareDirection.sizePos (good h ht ht' sw) hw
  have ha := h.a0
  have hQ : 0 ≤ Q a S τ := by unfold Q; positivity
  have hl := gain h ht ht' hS hw sw
  have hp := hQ.trans hl
  rw [← multiply h ht ht' hS hw,abs_mul,abs_of_nonneg (mul_nonneg hp hv.le)]
  calc
    _ ≤ amp sw x y S τ t * |dot sw x y S τ X Y t| :=
      mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ ≤ _ := by
      have h₀ := mul_le_mul_of_nonneg_right hb (mul_nonneg hp (abs_nonneg (dot sw x y S τ X Y t)))
      linarith only [h₀]

end RareGain
