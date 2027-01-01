import Noncritical

/-! Compact family of normalized accelerations in the two small-rate
charts. The third weight is signed. The product condition prevents
cancellation of both components even on the parameter boundary. -/
noncomputable section
namespace RareDirection
open Real CriticalGeometry Longitudinal
open scoped ContDiff

abbrev Param := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def τ (p : Param) := p.1
def a (p : Param) := p.2.1
def b (p : Param) := p.2.2.1
def u (p : Param) := p.2.2.2.1
def v (p : Param) := p.2.2.2.2.1
def w (p : Param) := p.2.2.2.2.2

def box : Set Param :=
  (Set.Icc 0 1 ×ˢ Set.Icc (1/16) 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ
    Set.Icc 0 1 ×ˢ Set.Icc (-1) 1) ∩
    {p | 1 ≤ u p + v p + |w p|} ∩ {p | u p * v p ≤ 10000 * w p ^ 2}

theorem boxCompact : IsCompact box := by
  apply IsCompact.inter_right
  · apply IsCompact.inter_right
    · exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
        (isCompact_Icc.prod isCompact_Icc))))
    · exact isClosed_le continuous_const (by unfold u v w; fun_prop)
  · exact isClosed_le (by unfold u v; fun_prop) (by unfold w; fun_prop)

def s (p : Param) (t : ℝ) := SymbolFamily.S (τ p) t
def c (p : Param) (t : ℝ) := cos (τ p*t)
def B (p : Param) (t : ℝ) := a p*c p t^2+b p*(τ p*s p t)^2
def U (p : Param) (t : ℝ) := u p*s p t^4-v p*c p t^4
def V (p : Param) (t : ℝ) := w p * B p t ^ 2
def e₁ (p : Param) (t : ℝ) := U p t / length (U p t) (V p t)
def e₂ (p : Param) (t : ℝ) := V p t / length (U p t) (V p t)
def size (p : Param) (t : ℝ) := 2*s p t*c p t * length (U p t) (V p t)

variable {p : Param} {t : ℝ}

theorem positive (hp : p ∈ box) (ht : t ∈ Parameters.window) : 0 < s p t ∧ 0 < c p t := by
  have hτ : τ p ∈ Set.Icc 0 1 := hp.1.1.1
  obtain ⟨hs,_,hc⟩ := Parameters.trig hτ ht
  refine ⟨?_,by unfold c; linarith⟩
  rcases eq_or_lt_of_le hτ.1 with he|hτ
  · simpa [s,SymbolFamily.S,← he] using (by linarith [ht.1] : 0 < t)
  rw [← SymbolFamily.times_S] at hs
  exact pos_of_mul_pos_right (by linarith : 0 < τ p * SymbolFamily.S (τ p) t) hτ.le

theorem normPos (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    0 < U p t ^ 2 + V p t ^ 2 := by
  obtain ⟨hs,hc⟩ := positive hp ht
  have ha : (1:ℝ)/16 ≤ a p := hp.1.1.2.1.1
  have hb : 0 ≤ b p := hp.1.1.2.2.1.1
  have hu : 0 ≤ u p := hp.1.1.2.2.2.1.1
  have hv : 0 ≤ v p := hp.1.1.2.2.2.2.1.1
  have hj : 1 ≤ u p + v p + |w p| := hp.1.2
  have hk : u p * v p ≤ 10000*w p^2 := hp.2
  have hB : 0 < B p t := by
    have := show 0 < a p by linarith only [ha]
    unfold B
    positivity
  by_cases hh : w p = 0
  · rw [hh,abs_zero] at hj
    rw [hh] at hk
    have h₀ : u p * v p = 0 := le_antisymm (by linarith) (mul_nonneg hu hv)
    apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
    rw [sq_pos_iff,U]
    rcases mul_eq_zero.mp h₀ with h|h
    · rw [h,zero_mul,zero_sub]
      have h₁ : 0 < v p := by linarith
      exact neg_ne_zero.mpr (by positivity)
    · rw [h,zero_mul,sub_zero]
      have h₁ : 0 < u p := by linarith
      positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_iff.mpr (mul_ne_zero hh (by positivity : B p t ^ 2 ≠ 0)))

theorem sizePos (hp : p ∈ box) (ht : t ∈ Parameters.window) : 0 < size p t := by
  obtain ⟨hs,hc⟩ := positive hp ht
  exact mul_pos (by positivity) (sqrt_pos.mpr (normPos hp ht))

theorem unit (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    e₁ p t^2 + e₂ p t^2 = 1 := by
  have hh := normPos hp ht
  rw [e₁,e₂,div_pow,div_pow,← add_div,length,sq_sqrt hh.le,div_self hh.ne']

theorem smooth (hp : p ∈ box) (ht : t ∈ Parameters.window) :
    ContDiffAt ℝ ∞ (Function.uncurry e₁) (p,t) ∧
    ContDiffAt ℝ ∞ (Function.uncurry e₂) (p,t) ∧
    ContDiffAt ℝ ∞ (Function.uncurry size) (p,t) := by

  have hu : ContDiffAt ℝ ∞ (Function.uncurry U) (p,t) := by
    unfold Function.uncurry U u v c s τ
    fun_prop
  have hv : ContDiffAt ℝ ∞ (Function.uncurry V) (p,t) := by
    unfold Function.uncurry V w B a b c s τ
    fun_prop
  have hn := normPos hp ht
  have hl := ((hu.pow 2).add (hv.pow 2)).sqrt hn.ne'
  have hr : length (U p t) (V p t) ≠ 0 := (sqrt_pos.mpr hn).ne'
  refine ⟨hu.fun_div hl hr,hv.fun_div hl hr,?_⟩
  have hf : ContDiffAt ℝ ∞ (fun q : Param × ℝ => 2*s q.1 q.2*c q.1 q.2) (p,t) := by
    unfold c s τ
    fun_prop
  exact hf.mul hl

theorem sizeBound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ p ∈ box, ∀ t ∈ Parameters.window, 1 ≤ C * size p t := by
  have h : ContinuousOn (fun q : Param × ℝ => (size q.1 q.2)⁻¹)
      (box ×ˢ Parameters.window) := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    exact ((smooth hp ht).2.2.continuousAt.inv₀ (sizePos hp ht).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := (boxCompact.prod isCompact_Icc).exists_bound_of_continuousOn h
  refine ⟨max 1 B,le_max_left _ _,fun p hp t ht => ?_⟩
  rw [← div_le_iff₀ (sizePos hp ht),one_div]
  exact (le_abs_self _).trans ((hB (p,t) ⟨hp,ht⟩).trans (le_max_right _ _))

theorem jetBound : ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ box,
    Jet false (1/2) (6/5) C 3 (fun t => (e₁ p t:ℂ)) ∧
    Jet false (1/2) (6/5) C 3 (fun t => (e₂ p t:ℂ)) ∧
    ∀ t ∈ Parameters.window, 1 ≤ C * size p t := by
  have h (e : Param → ℝ → ℝ)
      (hs : ∀ p ∈ box, ∀ t ∈ Parameters.window,
        ContDiffAt ℝ ∞ (Function.uncurry e) (p,t)) :
      ∃ C : ℝ, ∀ p ∈ box, Jet false (1/2) (6/5) C 3 (fun t => (e p t:ℂ)) :=
    UniformJet.family boxCompact (fun p t => (e p t:ℂ))
      (fun p hp t ht => Complex.ofRealCLM.contDiff.contDiffAt.comp (p,t) (hs p hp t ht)) 3
  obtain ⟨C,hC,h₀⟩ := sizeBound
  obtain ⟨A,hA⟩ := h e₁ (fun _ hp _ ht => (smooth hp ht).1)
  obtain ⟨B,hB⟩ := h e₂ (fun _ hp _ ht => (smooth hp ht).2.1)
  refine ⟨max C (max A B),hC.trans (le_max_left _ _),fun p hp =>
    ⟨(hA p hp).mono ((le_max_left _ _).trans (le_max_right _ _)),
    (hB p hp).mono ((le_max_right _ _).trans (le_max_right _ _)),?_⟩⟩
  exact fun t ht => (h₀ p hp t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sizePos hp ht).le)

end RareDirection
