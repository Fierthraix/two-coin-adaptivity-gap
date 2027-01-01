import RareProfile

/-! Curvature gain on the two small-rate graphs. -/
noncomputable section
namespace RareGraph
open Real Longitudinal Oscillatory RareRoot RareCoords RareBend RareGain RareProfile MeasureTheory

def integral (sw : Bool) (x y S τ X Y d : ℝ) :=
  (↑((1:ℝ)/(r x y*S^2)):ℂ) * ∫ t in (1/2:ℝ)..(6/5:ℝ),
    Complex.exp (↑(GraphPhase.phase τ (left sw x y) (right sw x y) X Y d t) * Complex.I) *
    F sw x y S τ X Y t

theorem accelCont {a b c t : ℝ} (hs : 0 < sin (a*t)) (hc : 0 < cos (a*t))
    (X Y : ℝ) : ContinuousAt (GraphPhase.accel a b c X Y) t := by
  have hd : ContinuousAt (fun z : ℝ => a*z) t := continuousAt_const.mul continuousAt_id
  have hs' := Real.continuous_sin.continuousAt.comp hd
  have hc' := Real.continuous_cos.continuousAt.comp hd
  have ha : ContinuousAt (GraphPhase.A a b) t :=
    (hc'.pow 2).add (continuousAt_const.mul (hs'.pow 2))
  have hb : ContinuousAt (GraphPhase.B a c) t :=
    (hs'.pow 2).add (continuousAt_const.mul (hc'.pow 2))
  have hl : ContinuousAt (fun z : ℝ => 2*a^2*sin (a*z)*cos (a*z)) t :=
    (continuousAt_const.mul hs').mul hc'
  exact hl.mul ((continuousAt_const.div (ha.pow 2)
    (pow_ne_zero 2 (GraphPhase.Ap b hc).ne')).sub (continuousAt_const.div (hb.pow 2)
    (pow_ne_zero 2 (GraphPhase.Bp c hs).ne')))

theorem near : ∃ C : ℝ, 0 < C ∧ ∀ {a b x y S τ : ℝ}, Rates a b x y →
    0 < τ → τ ≤ 1 → 0 < S → ∀ sw X Y d, ‖integral sw x y S τ X Y d‖ ≤
      C/(r x y*S^2)/√(1+Q a S τ)/(A sw x y S τ X Y)^7 := by
  obtain ⟨K,hK,hm⟩ := RareProfile.uniform
  refine ⟨(4+2*(2:ℕ)*π)*K,by positivity,?_⟩
  intro a b x y S τ h hτ ht' hS sw X Y d
  obtain ⟨hF,hc⟩ := hm h hτ ht' hS sw X Y
  obtain ⟨g,hg,hg'⟩ := hF.next
  have hs (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) := (trig hτ ht' ht).1
  have hcos (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) := (trig hτ ht' ht).2
  have hab : (1/2:ℝ) ≤ 6/5 := by norm_num
  obtain ⟨hl,hm'⟩ := bounds h sw
  have h₁ := pow_le_one₀ hl.1 hl.2 (n:=2)
  have h₂ := pow_le_one₀ hm'.1 hm'.2 (n:=2)
  have ha := h.a0
  have hr := h.rpos
  obtain ⟨u,hu,hu₀,hu₂,hmono⟩ := GraphPhase.partition hab hτ h₁ h₂ hs hcos X Y d
  have hv' : ContinuousOn (GraphPhase.accel τ (left sw x y) (right sw x y) X Y) (Set.Icc (1/2) (6/5)) := by
    exact fun t ht => (accelCont (hs t ht) (hcos t ht) X Y).continuousWithinAt
  have hφ (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      HasDerivAt (GraphPhase.phase τ (left sw x y) (right sw x y) X Y d)
        (GraphPhase.v τ (left sw x y) (right sw x y) X Y d t) t :=
    GraphPhase.phase' (hs t ht) (hcos t ht)
  have hv (t) (ht : t ∈ Set.Icc (1/2:ℝ) (6/5)) :
      HasDerivAt (GraphPhase.v τ (left sw x y) (right sw x y) X Y d)
        (GraphPhase.accel τ (left sw x y) (right sw x y) X Y t) t :=
    GraphPhase.v' (hs t ht) (hcos t ht)
  have hQ : 0 ≤ Q a S τ := by unfold Q; positivity
  have hV : 0 ≤ K/(A sw x y S τ X Y)^7 := by
    have h := zero_lt_one.trans_le (show 1 ≤ A sw x y S τ X Y from axisGe _ _)
    positivity
  have htv : (∫ t in (1/2:ℝ)..(6/5:ℝ), ‖g t‖) ≤ K/(A sw x y S τ X Y)^7 := by
    apply (intervalIntegral.integral_mono_on hab
      (hg'.level.cont.norm.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const hg'.level.bound).trans
    rw [intervalIntegral.integral_const,smul_eq_mul]
    linarith only [hV]
  have hi := chartBound (J:=1) zero_lt_one hV hQ u 2 hu
    (by rw [hu₀,hu₂]; norm_num)
    (φ:=GraphPhase.phase τ (left sw x y) (right sw x y) X Y d)
    (v:=GraphPhase.v τ (left sw x y) (right sw x y) X Y d)
    (v':=GraphPhase.accel τ (left sw x y) (right sw x y) X Y) (f:=F sw x y S τ X Y) (f':=g)
    (by rwa [hu₀,hu₂]) (by rwa [hu₀,hu₂]) (by rwa [hu₀,hu₂]) hmono
    (by rw [hu₀,hu₂]; exact hg) (by rw [hu₀,hu₂]; exact hg'.level.cont)
    (by rw [hu₀,hu₂,div_one]; exact hF.level.bound) (by rwa [hu₀,hu₂,div_one])
    (by rw [hu₀,hu₂,mul_one]; exact fun _ => hc)
  rw [hu₀,hu₂] at hi
  rw [integral,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(r x y*S^2))]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (1:ℝ)/(r x y*S^2))).trans
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

end RareGraph
