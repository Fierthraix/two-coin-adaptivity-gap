import Concrete

noncomputable section
open Parameters ProfilesFixed Real CriticalGeometry SmoothPartition Finset

namespace Annuli

def r (j : ℕ) := (2:ℝ)^j
def chart (t x y H : ℝ) (j : ℕ) := param t x y (r j/H)

structure Valid (t x y H : ℝ) (J : ℕ) : Prop where
  ht : 0 < t
  ht' : t ≤ 1
  hx : x ∈ Set.Icc 0 (9/10)
  hy : y ∈ Set.Icc 0 (9/10)
  hy' : y ≤ t
  hH : 0 < H
  small : 48*(r J/H)*2/t^2 ≤ 1/23040

variable {t x y H θ a b : ℝ} {J j : ℕ}

theorem r_ge (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)
theorem r_pos (j : ℕ) : 0 < r j := zero_lt_one.trans_le (r_ge j)

theorem Valid.sub (h : Valid t x y H J) (hj : j ≤ J) :
    Valid t x y H j := by
  refine { h with small := le_trans ?_ h.small }
  have hr : r j ≤ r J := pow_le_pow_right₀ (by norm_num) hj
  have hh := h.hH
  gcongr

theorem Valid.frame (h : Valid t x y H j) :
    let p := chart t x y H j
    p ∈ compactBox ∧ 0 < τ p ∧ 0 < v p ∧ 48*v p*2 ≤ 1/23040 ∧
    w p = ratio (τ p) (l p) (μ p) ∧ μ p = y ∧ k p = r j/H := by
  have hh := div_pos (r_pos j) h.hH
  obtain ⟨hp,hm,hk⟩ := of_rates h.ht h.ht' h.hx h.hy h.hy' hh h.small
  refine ⟨hp,h.ht,div_pos hh (sq_pos_of_pos h.ht),?_,?_,hm,hk⟩
  · change 48 * (r j/H/t^2) * 2 ≤ _
    convert h.small using 1
    ring
  · dsimp only [chart]
    rw [hm]
    rfl

def sym (t x y θ H a b U V : ℝ) :=
  pulled a b (t*θ) (GraphPhase.w t x θ + U/H) (GraphPhase.z t y θ + V/(H*t))

def m (j : ℕ) (d : Bool) : ℕ := if d then order j+1 else order j

def multiplier (t x y θ H U V : ℝ) (j : ℕ) (d : Bool) :=
  value j d (chart t x y H j,θ,V/r j,U/r j) / (r j : ℂ)^m j d

def term (t x y θ H a b U V : ℝ) (j : ℕ) (d : Bool) :=
  multiplier t x y θ H U V j d * ((H:ℂ) * sym t x y θ H a b U V)^m j d

theorem single (h : Valid t x y H j) (hθ : θ ∈ window)
    (hd : 1-a-b = D x y) (he : b-a = E x y) (U V : ℝ) :
    term t x y θ H a b U V j false - term t x y θ H a b U V j true =
      ↑(SectorGate.cut t θ * psi j (U/r j) (V/r j)) := by
  obtain ⟨hp,ht,hv,hk,_,hm,hk'⟩ := h.frame
  have h₁ : 1-a-b = D (l (chart t x y H j)) (μ (chart t x y H j)) := by rw [hm]; exact hd
  have h₂ : b-a = E (l (chart t x y H j)) (μ (chart t x y H j)) := by rw [hm]; exact he
  have h₃ := original hp ht hv hk hθ h₁ h₂ j (U/r j) (V/r j)
  dsimp only at h₃
  rw [hm,hk'] at h₃
  have hr := r_pos j
  have hh := h.hH
  have hτ := h.ht
  rw [show r j/H*(U/r j) = U/H by field_simp,show τ (chart t x y H j) = t from rfl,
    show r j/H*(V/r j/t) = V/(H*t) by field_simp,Complex.ofReal_div,div_div_eq_mul_div,
    div_pow,div_pow] at h₃
  rw [← h₃]
  dsimp [term,multiplier,sym,m,chart,param,l]
  ring

theorem telescope (h : Valid t x y H J) (hθ : θ ∈ window)
    (hd : 1-a-b = D x y) (he : b-a = E x y) (U V : ℝ) :
    (∑ j ∈ range (J+1), (term t x y θ H a b U V j false - term t x y θ H a b U V j true)) =
      ↑(SectorGate.cut t θ * disk (U/r J) (V/r J)) := by
  calc
    _ = ∑ j ∈ range (J+1), ↑(SectorGate.cut t θ * psi j (U/r j) (V/r j)) :=
      sum_congr rfl fun j hj =>
        single (h.sub (Nat.le_of_lt_succ (mem_range.mp hj))) hθ hd he U V
    _ = _ := by rw [← Complex.ofReal_sum,← mul_sum]; unfold r; rw [psi_sum]


/-- The integrable spatial majorant in Critical.Fit. -/
def cost (C H t L X Y d : ℝ) :=
  (C * AtomSum.ker (L^2/t) d / (H^2*t*L)) /
    (1+|X|/H+|Y|/(H*t))^5

theorem cost_nn {C L : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ H) (ht : 0 ≤ t)
    (hl : 0 ≤ L) (X Y d : ℝ) : 0 ≤ cost C H t L X Y d := by
  unfold cost AtomSum.ker
  positivity

def K (t x y H X Y d : ℝ) (j : ℕ) (g : Bool) :=
  Concrete.K (chart t x y H j) j g H (r j) X Y d / (r j : ℂ) ^ m j g

theorem ratio_bound (j : ℕ) (g : Bool) :
    (r j ^ 2 * √(r j)) / (r j) ^ m j g ≤ AngularCount.factor j := by
  have hp := r_pos j
  rw [AngularCount.factor_ratio,show (5:ℝ)/2 = 2 + 1/2 by norm_num,
    Real.rpow_add (by positivity),Real.rpow_two,← Real.sqrt_eq_rpow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply pow_le_pow_right₀ (r_ge j)
  change order j ≤ m j g
  unfold m; split <;> omega

theorem major :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x y H : ℝ} {j : ℕ}, Valid t x y H j →
      ∀ i b : ℕ, t = AngularCount.tau b → AngularCount.scale H x y b = i →
      ∀ X Y d g, ‖K t x y H X Y d j g‖ ≤
        AngularCount.factor j * cost C H t (2^i) X Y d := by
  obtain ⟨C,hC,h⟩ := Concrete.envelope
  refine ⟨C,hC,?_⟩
  intro t x y H j hv i b ht hi X Y d g
  obtain ⟨hp,hτ,_,_,hw,hm,_⟩ := hv.frame
  have hs : AngularCount.scale H (l (chart t x y H j)) (μ (chart t x y H j)) b = i := by
    rw [hm]; exact hi
  have he := h _ hp hτ hw H (r j) hv.hH (r_ge j) i b ht hs j g X Y d
  rw [show τ (chart t x y H j) = t from rfl] at he
  have hr := r_pos j
  rw [K,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  apply (div_le_div_of_nonneg_right he (pow_nonneg hr.le _)).trans
  apply le_trans (b := (r j ^ 2 * √(r j)) / (r j) ^ m j g * cost C H t (2^i) X Y d)
  · exact le_of_eq (by unfold cost; ring)
  exact mul_le_mul_of_nonneg_right (ratio_bound j g)
    (cost_nn hC.le hv.hH.le hv.ht.le (by positivity) _ _ _)

/-- The dyadic cutoffs reproduce the transverse disk pointwise in telescope.
Both corresponding kernels together have this single summable majorant. -/
theorem summed :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x y H : ℝ} {J : ℕ}, Valid t x y H J →
      ∀ i b : ℕ, t = AngularCount.tau b → AngularCount.scale H x y b = i →
      ∀ X Y d,
      (∑ j ∈ range (J+1), (‖K t x y H X Y d j false‖ + ‖K t x y H X Y d j true‖)) ≤
        cost C H t (2^i) X Y d := by
  obtain ⟨C,hC,h⟩ := major
  refine ⟨4*C,by positivity,?_⟩
  intro t x y H J hv i b ht hi X Y d
  have hn := cost_nn hC.le hv.hH.le hv.ht.le (by positivity : 0 ≤ (2:ℝ)^i) X Y d
  have hb (g : Bool) : (∑ j ∈ range (J+1), ‖K t x y H X Y d j g‖) ≤
      2 * cost C H t (2^i) X Y d := by
    apply AngularCount.level_sum _ _ hn
    exact fun j hj => h (hv.sub (Nat.le_of_lt_succ (mem_range.mp hj))) i b ht hi X Y d g
  rw [sum_add_distrib]
  exact (add_le_add (hb false) (hb true)).trans (le_of_eq (by unfold cost; ring))

end Annuli
