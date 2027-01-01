import AngularCount
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Smooth normalized cutoffs in the regular frequency charts.
The transverse variable is a pair of real coordinates. Longitudinal
windows are given in T/τ, with a separate central end piece.
-/
noncomputable section
namespace SmoothPartition
open Real Finset
open scoped ContDiff

/-- A radial cutoff, constant on the unit disk and zero beyond radius two. -/
def disk (u v : ℝ) : ℝ := smoothTransition ((4-(u^2+v^2))/3)
def shell (u v : ℝ) : ℝ := disk u v - disk (2*u) (2*v)
def psi (j : ℕ) (u v : ℝ) : ℝ := if j = 0 then disk u v else shell u v

variable {u v : ℝ} {j n : ℕ}

theorem disk_one (h : u^2+v^2 ≤ 1) : disk u v = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem disk_zero (h : 4 ≤ u^2+v^2) : disk u v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem disk_bounds (u v : ℝ) : 0 ≤ disk u v ∧ disk u v ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y : E → ℝ}

theorem disk_comp (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p => disk (X p) (Y p)) := by
  exact smoothTransition.contDiff.comp ((contDiff_const.sub
    ((hX.pow 2).add (hY.pow 2))).div_const 3)

theorem shell_comp (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p => shell (X p) (Y p)) := by
  have hx : ContDiff ℝ ∞ (fun p => 2*X p) := contDiff_const.mul hX
  have hy : ContDiff ℝ ∞ (fun p => 2*Y p) := contDiff_const.mul hY
  exact (disk_comp hX hY).sub (disk_comp hx hy)

theorem psi_comp (j : ℕ) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p => psi j (X p) (Y p)) := by
  cases j with
  | zero => exact disk_comp hX hY
  | succ j => exact shell_comp hX hY

end Smooth

theorem disk_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => disk p.1 p.2) :=
  disk_comp contDiff_fst contDiff_snd

theorem shell_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => shell p.1 p.2) :=
  shell_comp contDiff_fst contDiff_snd

theorem psi_smooth (j : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => psi j p.1 p.2) :=
  psi_comp j contDiff_fst contDiff_snd

theorem psi_bounds (j : ℕ) (u v : ℝ) : 0 ≤ psi j u v ∧ psi j u v ≤ 1 := by
  by_cases hj : j = 0
  · exact hj.symm ▸ disk_bounds u v
  rw [psi, ite_eq_right hj, shell]
  refine ⟨sub_nonneg.mpr (smoothTransition.monotone ?_),?_⟩
  · linarith only [sq_nonneg u, sq_nonneg v]
  · linarith only [(disk_bounds u v).2, (disk_bounds (2*u) (2*v)).1]

theorem psi_outer (h : 4 ≤ u^2+v^2) : psi j u v = 0 := by
  simp [psi,shell,disk_zero h,disk_zero (show 4 ≤ (2*u)^2+(2*v)^2 by linarith)]

theorem psi_inner (hj : j ≠ 0) (h : u^2+v^2 ≤ 1/4) : psi j u v = 0 := by
  rw [psi,ite_eq_right hj,shell,disk_one (by linarith),disk_one (by linarith),sub_self]

theorem psi_sum (n : ℕ) (u v : ℝ) :
    (∑ j ∈ range (n+1), psi j (u/2^j) (v/2^j)) = disk (u/2^n) (v/2^n) := by
  induction n with
  | zero => simp [psi]
  | succ n ih =>
    have he (t : ℝ) : 2*(t/2^(n+1)) = t/2^n := by rw [pow_succ]; field_simp
    rw [sum_range_succ,ih,psi,ite_eq_right (by omega),shell,he,he]
    ring

theorem psi_plateau (h : u^2+v^2 ≤ ((2:ℝ)^n)^2) :
    (∑ j ∈ range (n+1), psi j (u/2^j) (v/2^j)) = 1 := by
  rw [psi_sum]
  apply disk_one
  rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity),one_mul]
  exact h

/-- A topological support statement, so the same support restriction
    applies to derivatives of the cutoff. -/
theorem psi_tsupport (j : ℕ) :
    tsupport (fun p : ℝ × ℝ => psi j p.1 p.2) ⊆
      {p : ℝ × ℝ | p.1^2+p.2^2 ≤ 4 ∧ (j ≠ 0 → 1/4 ≤ p.1^2+p.2^2)} := by
  apply closure_minimal
  · intro p hp
    change psi j p.1 p.2 ≠ 0 at hp
    exact ⟨(lt_of_not_ge (fun h => hp (psi_outer h))).le,
      fun hj => (lt_of_not_ge (fun h => hp (psi_inner hj h))).le⟩
  · have hf : Continuous (fun p : ℝ × ℝ => p.1^2+p.2^2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    by_cases hj : j = 0
    · simpa [hj] using isClosed_le hf (continuous_const (y := (4:ℝ)))
    · simpa [hj,Set.inter_def] using
        (isClosed_le hf (continuous_const (y := (4:ℝ)))).inter
          (isClosed_le (continuous_const (y := (1/4:ℝ))) hf)

theorem psi_compact (j : ℕ) : HasCompactSupport (fun p : ℝ × ℝ => psi j p.1 p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-2:ℝ)) (b := 2)).prod (isCompact_Icc (a := (-2:ℝ)) (b := 2)))
  intro p hp
  have h : p.1^2+p.2^2 < 4 := lt_of_not_ge (fun h => hp (psi_outer h))
  change (-2 ≤ p.1 ∧ p.1 ≤ 2) ∧ (-2 ≤ p.2 ∧ p.2 ≤ 2)
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]

/-- Every normalized derivative admits a bound independent of the level. -/
theorem psi_uniform (k : ℕ) : ∃ C : ℝ, ∀ (j : ℕ) (p : ℝ × ℝ),
    ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ => psi j z.1 z.2) p‖ ≤ C := by
  have h (j : ℕ) := ((psi_compact j).iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    ((psi_smooth j).continuous_iteratedFDeriv (by simp))
  obtain ⟨C,hC⟩ := h 0
  obtain ⟨D,hD⟩ := h 1
  refine ⟨max C D,fun j p => ?_⟩
  cases j with
  | zero => exact (hC p).trans (le_max_left _ _)
  | succ j => exact (hD p).trans (le_max_right _ _)

/-- Support in physical coordinates, including the inner level j=0. -/
theorem psi_range (h : psi j (u/2^j) (v/2^j) ≠ 0) :
    u^2+v^2 < 4*((2:ℝ)^j)^2 ∧ (j ≠ 0 → ((2:ℝ)^j)^2/4 < u^2+v^2) := by
  have h₁ : (u/2^j)^2 + (v/2^j)^2 < 4 := lt_of_not_ge fun ht => h (psi_outer ht)
  rw [div_pow,div_pow,← add_div,div_lt_iff₀ (by positivity)] at h₁
  refine ⟨h₁,fun hj => ?_⟩
  have h₂ : 1/4 < (u/2^j)^2 + (v/2^j)^2 := lt_of_not_ge fun ht => h (psi_inner hj ht)
  rw [div_pow,div_pow,← add_div,lt_div_iff₀ (by positivity)] at h₂
  linarith

/-- At most two transverse pieces are nonzero at any point. -/
theorem psi_overlap (u v : ℝ) (J : Finset ℕ) :
    (J.filter (fun j => psi j (u/2^j) (v/2^j) ≠ 0)).card ≤ 2 := by
  apply AngularCount.short
  intro i hi j hj
  by_contra! h
  have hl := (psi_range (mem_filter.mp hi).2).1
  have hr := (psi_range (mem_filter.mp hj).2).2 (by omega)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(i+2))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) 2
  rw [pow_add,mul_pow] at hp
  linarith only [hl,hr,hp]

/-! ## Longitudinal windows -/

open AngularCount (tau)

/-- A one-sided smooth cutoff. The inner plateau extends past π/4. -/
def ramp (x : ℝ) : ℝ := smoothTransition (10*(23/20-x))

/-- One normalized longitudinal window, supported strictly inside [1/2,6/5]. -/
def α (x : ℝ) : ℝ := ramp x - ramp (2*x)
def angular (j : ℕ) (T : ℝ) : ℝ := α (T/tau j)

/-- Centered plateau. The ramp convention makes α a one-sided window,
    equal on the positive half-line to the difference of centered cutoffs. -/
def χ (x : ℝ) : ℝ := ramp x + ramp (-x) - 1

/-- Even central cutoff, on the scale τ_n. -/
def edge (n : ℕ) (T : ℝ) : ℝ := ramp (T/tau n) + ramp (-T/tau n) - 1

variable {x T : ℝ}

theorem tau_pos (j : ℕ) : 0 < tau j := by unfold tau; positivity
theorem tau_le_one (j : ℕ) : tau j ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
theorem tau_zero : tau 0 = 1 := by simp [tau]
theorem next (j : ℕ) (T : ℝ) : T/tau (j+1) = 2*(T/tau j) := by
  unfold tau
  rw [pow_succ]
  field_simp

theorem ramp_one (hx : x ≤ 21/20) : ramp x = 1 :=
  smoothTransition.one_of_one_le (by linarith)
theorem ramp_zero (hx : 23/20 ≤ x) : ramp x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)
theorem ramp_bounds (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem α_left (hx : x ≤ 21/40) : α x = 0 := by
  rw [α,ramp_one (by linarith),ramp_one (by linarith),sub_self]
theorem α_right (hx : 23/20 ≤ x) : α x = 0 := by
  rw [α,ramp_zero hx,ramp_zero (by linarith),sub_self]
theorem α_one (h : x ∈ Set.Icc (23/40) (21/20)) : α x = 1 := by
  rw [α,ramp_one h.2,ramp_zero (by linarith [h.1]),sub_zero]
theorem α_range (h : α x ≠ 0) : 21/40 < x ∧ x < 23/20 :=
  ⟨lt_of_not_ge (fun he => h (α_left he)),lt_of_not_ge (fun he => h (α_right he))⟩
theorem α_support (h : α x ≠ 0) : 21/40 ≤ x ∧ x ≤ 23/20 :=
  ⟨(α_range h).1.le,(α_range h).2.le⟩
theorem α_bounds (x : ℝ) : 0 ≤ α x ∧ α x ≤ 1 := by
  by_cases h : x ≤ 21/40
  · rw [α_left h]; norm_num
  exact ⟨sub_nonneg.mpr (smoothTransition.monotone (by linarith)),
    (sub_le_self _ (ramp_bounds (2*x)).1).trans (ramp_bounds x).2⟩

theorem α_tsupport : tsupport α ⊆ Set.Icc (21/40) (23/20) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨(α_range hx).1.le,(α_range hx).2.le⟩

theorem α_compact : HasCompactSupport α :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) α_tsupport

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => 10*(23/20-x)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  exact smoothTransition.contDiff.comp h

theorem α_smooth : ContDiff ℝ ∞ α := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => 2*x) := contDiff_const.mul contDiff_id
  exact ramp_smooth.sub (ramp_smooth.comp h)

theorem angular_smooth (j : ℕ) : ContDiff ℝ ∞ (angular j) :=
  α_smooth.comp (contDiff_id.div_const (tau j))

theorem edge_smooth (n : ℕ) : ContDiff ℝ ∞ (edge n) :=
  ((ramp_smooth.comp (contDiff_id.div_const (tau n))).add
    (ramp_smooth.comp (contDiff_id.neg.div_const (tau n)))).sub contDiff_const

theorem angular_range (h : angular j T ≠ 0) : 21/40*tau j < T ∧ T < 23/20*tau j := by
  obtain ⟨hl,hr⟩ := α_range (x := T/tau j) h
  rw [lt_div_iff₀ (tau_pos j)] at hl
  rw [div_lt_iff₀ (tau_pos j)] at hr
  exact ⟨hl,hr⟩

theorem angular_overlap (T : ℝ) (J : Finset ℕ) :
    (J.filter (fun j => angular j T ≠ 0)).card ≤ 2 := by
  apply AngularCount.short
  intro i hi j hj
  by_contra! h
  have hl := (angular_range (mem_filter.mp hi).2).1
  have hr := (angular_range (mem_filter.mp hj).2).2
  have hp := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(i+2))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  rw [pow_add,div_mul_eq_div_div] at hp
  unfold tau at hl hr
  linarith only [hl,hr,hp,show 0 < 1/(2:ℝ)^i by positivity]

theorem edge_ramp (n : ℕ) (T : ℝ) : edge n T = ramp (|T|/tau n) := by
  have h := tau_pos n
  rcases le_total 0 T with hT|hT
  · rw [edge,abs_of_nonneg hT, ramp_one (show -T/tau n ≤ 21/20 by
      rw [div_le_iff₀ h]; linarith),add_sub_cancel_right]
  · rw [edge,abs_of_nonpos hT,ramp_one (show T/tau n ≤ 21/20 by
      rw [div_le_iff₀ h]; linarith),add_comm,add_sub_cancel_right]

theorem edge_bounds (n : ℕ) (T : ℝ) : 0 ≤ edge n T ∧ edge n T ≤ 1 := by
  rw [edge_ramp]; exact ramp_bounds _

theorem edge_one (h : |T| ≤ 21/20*tau n) : edge n T = 1 := by
  rw [edge_ramp]; exact ramp_one ((div_le_iff₀ (tau_pos n)).mpr h)

theorem edge_zero (h : 23/20*tau n ≤ |T|) : edge n T = 0 := by
  rw [edge_ramp]; exact ramp_zero ((le_div_iff₀ (tau_pos n)).mpr h)

theorem angular_sum (n : ℕ) (T : ℝ) :
    (∑ j ∈ range n, angular j T) = ramp T - ramp (T/tau n) := by
  induction n with
  | zero => simp [tau_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,angular,α,next]
    ring

theorem angular_cover (n : ℕ) (hT : 0 ≤ T) (ht : T ≤ 21/20) :
    (∑ j ∈ range n, angular j T) + edge n T = 1 := by
  rw [angular_sum,edge_ramp,abs_of_nonneg hT,ramp_one ht,sub_add_cancel]

theorem regular_cover (hT : 23/20*tau n ≤ T) (ht : T ≤ π/4) :
    (∑ j ∈ range n, angular j T) = 1 := by
  have h := (show 0 ≤ 23/20*tau n from mul_nonneg (by norm_num) (tau_pos n).le).trans hT
  have he := angular_cover n h (by linarith only [ht,Real.pi_lt_d2])
  rwa [edge_zero (by rwa [abs_of_nonneg h]),add_zero] at he

theorem signed_sum (n : ℕ) (T : ℝ) :
    (∑ j ∈ range n, (angular j T + angular j (-T))) + edge n T = edge 0 T := by
  rw [sum_add_distrib,angular_sum,angular_sum,edge,edge,tau_zero,div_one,div_one]
  ring

theorem signed_cover (n : ℕ) (hT : |T| ≤ π/4) :
    (∑ j ∈ range n, (angular j T + angular j (-T))) + edge n T = 1 := by
  rw [signed_sum,edge_one (by rw [tau_zero]; linarith only [hT,Real.pi_lt_d2])]

theorem edge_eq (n : ℕ) (T : ℝ) : edge n T = χ (T/tau n) := by
  rw [edge,χ,neg_div]

theorem χ_eq (x : ℝ) : χ x = ramp |x| := by
  simpa only [edge_eq,tau_zero,div_one] using edge_ramp 0 x

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  (ramp_smooth.add (ramp_smooth.comp contDiff_id.neg)).sub contDiff_const

theorem χ_bounds (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 := by
  rw [χ_eq]; exact ramp_bounds _

theorem χ_one (hx : |x| ≤ 21/20) : χ x = 1 := by
  rw [χ_eq]; exact ramp_one hx

theorem χ_zero (hx : 23/20 ≤ |x|) : χ x = 0 := by
  rw [χ_eq]; exact ramp_zero hx

theorem χ_compact : HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(23/20:ℝ)) (b := 23/20))
  intro x hx
  exact abs_le.mp (lt_of_not_ge (fun h => hx (χ_zero h))).le

theorem α_eq (hx : 0 ≤ x) : α x = χ x - χ (2*x) := by
  rw [α,χ_eq,χ_eq,abs_of_nonneg hx,abs_of_nonneg (by positivity : 0 ≤ 2*x)]

theorem α_sum (n : ℕ) (hT : 0 ≤ T) :
    (∑ j ∈ range n, α (T/tau j)) = χ T - χ (T/tau n) := by
  rw [χ_eq,χ_eq,abs_of_nonneg hT,abs_of_nonneg (div_nonneg hT (tau_pos n).le)]
  exact angular_sum n T

open Filter Topology

theorem α_deriv_zero (k : ℕ) (h : x < 21/40 ∨ 23/20 < x) :
    iteratedDeriv k α x = 0 := by
  have he : α =ᶠ[𝓝 x] 0 := by
    rcases h with h|h
    · filter_upwards [Iio_mem_nhds h] with t ht
      exact α_left ht.le
    · filter_upwards [Ioi_mem_nhds h] with t ht
      exact α_right ht.le
  rw [he.iteratedDeriv_eq k,iteratedDeriv_const_zero]

theorem α_endpoints (k : ℕ) :
    iteratedDeriv k α (1/2) = 0 ∧ iteratedDeriv k α (6/5) = 0 :=
  ⟨α_deriv_zero k (by norm_num),α_deriv_zero k (by norm_num)⟩

theorem α_uniform (k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedDeriv k α x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (α_compact.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (α_smooth.continuous_iteratedFDeriv (by simp))
  exact ⟨C,fun x => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC x⟩

theorem angular_deriv (k j : ℕ) (T : ℝ) :
    iteratedDeriv k (angular j) T = iteratedDeriv k α (T/tau j) / tau j^k := by
  have h : ContDiff ℝ k α := α_smooth.of_le (by simp)
  rw [show angular j = fun t : ℝ => α ((tau j)⁻¹*t) by
    funext t; rw [angular,div_eq_mul_inv,mul_comm]]
  rw [iteratedDeriv_comp_const_mul h]
  simp only [inv_pow,div_eq_mul_inv,mul_comm]

theorem angular_uniform (k : ℕ) : ∃ C : ℝ, ∀ (j : ℕ) (T : ℝ),
    ‖iteratedDeriv k (angular j) T‖ ≤ C/tau j^k := by
  obtain ⟨C,hC⟩ := α_uniform k
  refine ⟨C,fun j T => ?_⟩
  rw [angular_deriv,norm_div,norm_pow,Real.norm_eq_abs (tau j),abs_of_pos (tau_pos j)]
  exact div_le_div_of_nonneg_right (hC _) (pow_nonneg (tau_pos j).le _)

/-- The complete interval is admissible for the angular hypotheses of
    Profiles.envelope. The cutoff is zero near both endpoints. -/
theorem chart_bounds {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1)
    (hx : x ∈ Set.Icc (1/2) (6/5)) :
    τ/4 ≤ sin (τ*x) ∧ sin (τ*x) ≤ 2*τ ∧ 1/4 ≤ cos (τ*x) := by
  have h₀ := mul_le_mul_of_nonneg_left hx.1 ht.le
  have h₁ := mul_le_mul_of_nonneg_left hx.2 ht.le
  have h₂ : 0 ≤ τ*x := by linarith
  have h₃ : τ*x ≤ 6/5 := by linarith
  have h₄ := pow_le_pow_left₀ h₂ h₃ 2
  have h₅ := mul_le_mul_of_nonneg_right h₄ h₂
  exact ⟨by linarith only [sin_ge_sub_cube h₂,h₀,h₅,ht],
    by linarith only [sin_le h₂,h₁,ht],
    by linarith only [one_sub_sq_div_two_le_cos (x := τ*x),h₄]⟩

theorem dyadic_chart (j : ℕ) :
    (1/2:ℝ) ≤ 6/5 ∧ (6/5:ℝ)-1/2 ≤ 1 ∧
    (∀ x ∈ Set.Icc (1/2) (6/5), tau j/4 ≤ sin (tau j*x)) ∧
    (∀ x ∈ Set.Icc (1/2) (6/5), sin (tau j*x) ≤ 2*tau j) ∧
    (∀ x ∈ Set.Icc (1/2) (6/5), 1/4 ≤ cos (tau j*x)) := by
  have h {x : ℝ} := chart_bounds (x := x) (τ := tau j) (tau_pos j) (tau_le_one j)
  exact ⟨by norm_num,by norm_num,fun _ hx => (h hx).1,
    fun _ hx => (h hx).2.1,fun _ hx => (h hx).2.2⟩

/-- Tensor partition on one regular arc. The transverse coordinates
    can depend on the angular index. -/
theorem regular_tensor {m : ℕ} (U V : ℕ → ℝ)
    (hT : 23/20*tau n ≤ T) (ht : T ≤ π/4)
    (hUV : ∀ i ∈ range n, angular i T ≠ 0 → U i ^ 2 + V i ^ 2 ≤ ((2:ℝ)^m)^2) :
    (∑ i ∈ range n, ∑ j ∈ range (m+1),
      angular i T * psi j (U i / 2^j) (V i / 2^j)) = 1 := by
  apply Eq.trans _ (regular_cover hT ht)
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  by_cases h : angular i T = 0
  · rw [h,zero_mul]
  rw [psi_plateau (hUV i hi h),mul_one]

/-- At most four nonzero terms even if the transverse coordinates depend
    on the angular chart. -/
theorem tensor_overlap (T : ℝ) (U V : ℕ → ℝ) (I J : Finset ℕ) :
    (∑ i ∈ I, (J.filter (fun j =>
      angular i T * psi j (U i / 2^j) (V i / 2^j) ≠ 0)).card) ≤ 4 := by
  calc
    _ ≤ ∑ i ∈ I, (if angular i T ≠ 0 then 2 else 0) := by
      apply sum_le_sum
      intro i _
      by_cases h : angular i T = 0
      · simp [h]
      · simpa [h] using psi_overlap (U i) (V i) J
    _ ≤ 4 := by
      rw [← sum_filter,sum_const,smul_eq_mul]
      have := angular_overlap T I
      omega

end SmoothPartition
