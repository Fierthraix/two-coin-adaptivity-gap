import SmoothPartition

/-! Smooth longitudinal splitting at a sector midpoint, with the two edge
terms kept separate. The finite identities hold at the endpoints as well. -/
noncomputable section
namespace SectorGate
open Real Finset SmoothPartition
open AngularCount (tau)
open scoped ContDiff

def h (T : ℝ) := smoothTransition (1/2 + 3*(π/4 - T))

def alpha (b : ℕ) (θ : ℝ) := if b = 0 then h θ * α θ else α θ

variable {T θ : ℝ} {b n : ℕ}

private theorem complementary (x : ℝ) :
    smoothTransition x + smoothTransition (1-x) = 1 := by
  have hp := smoothTransition.pos_denom x
  rw [smoothTransition,smoothTransition,sub_sub_cancel,
    add_comm (expNegInvGlue (1-x)),← add_div,div_self hp.ne']

theorem h_symm (T : ℝ) : h T + h (π/2-T) = 1 := by
  rw [h,h,show 1/2 + 3*(π/4-(π/2-T)) = 1-(1/2 + 3*(π/4-T)) by ring]
  exact complementary _

theorem h_bounds (T : ℝ) : 0 ≤ h T ∧ h T ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem h_one (ht : T ≤ 23/40) : h T = 1 :=
  smoothTransition.one_of_one_le (by linarith only [ht,pi_gt_three])

theorem h_zero (ht : 21/20 ≤ T) : h T = 0 :=
  smoothTransition.zero_of_nonpos (by linarith only [ht,pi_lt_d2])

theorem h_smooth : ContDiff ℝ ∞ h := by
  have hd : ContDiff ℝ ∞ (fun T : ℝ => 1/2 + 3*(π/4-T)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact smoothTransition.contDiff.comp hd

theorem alpha_smooth (b : ℕ) : ContDiff ℝ ∞ (alpha b) := by
  cases b with
  | zero => exact h_smooth.mul α_smooth
  | succ b => exact α_smooth

theorem alpha_le (b : ℕ) (θ : ℝ) : 0 ≤ alpha b θ ∧ alpha b θ ≤ α θ := by
  have hd := (α_bounds θ).1
  rw [alpha]
  split
  · exact ⟨mul_nonneg (h_bounds θ).1 hd,mul_le_of_le_one_left hd (h_bounds θ).2⟩
  · exact ⟨hd,le_rfl⟩

theorem alpha_bounds (b : ℕ) (θ : ℝ) : 0 ≤ alpha b θ ∧ alpha b θ ≤ 1 :=
  ⟨(alpha_le b θ).1,(alpha_le b θ).2.trans (α_bounds θ).2⟩

theorem alpha_ne (ha : alpha b θ ≠ 0) : α θ ≠ 0 := by
  intro he
  exact ha (le_antisymm ((alpha_le b θ).2.trans he.le) (alpha_le b θ).1)

theorem alpha_range (ha : alpha b θ ≠ 0) : 21/40 < θ ∧ θ < 23/20 :=
  α_range (alpha_ne ha)

theorem alpha_support (ha : alpha b θ ≠ 0) : 21/40 ≤ θ ∧ θ ≤ 23/20 :=
  α_support (alpha_ne ha)

theorem alpha_tsupport (b : ℕ) : tsupport (alpha b) ⊆ Set.Icc (21/40) (23/20) :=
  Set.Subset.trans (closure_mono (show Function.support (alpha b) ⊆ Function.support α
    from fun _ hp => alpha_ne hp)) α_tsupport

theorem alpha_compact (b : ℕ) : HasCompactSupport (alpha b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (alpha_tsupport b)

/-- At the largest scale the gate changes only the first term of the telescope. -/
theorem alpha_top (T : ℝ) : alpha 0 T = h T - ramp (2*T) := by
  change h T * α T = _
  rw [α]
  rcases le_total T (23/40) with ht|ht
  · rw [h_one ht,ramp_one (by linarith),one_mul]
  rw [ramp_zero (by linarith : 23/20 ≤ 2*T),sub_zero,sub_zero]
  rcases le_total T (21/20) with hu|hu
  · rw [ramp_one hu,mul_one]
  · rw [h_zero hu,zero_mul]

/-- The same cutoff expressed in the scale parameter, including t=0. -/
def cut (t θ : ℝ) : ℝ := h (t*θ) * α θ

theorem cut_bounds (t θ : ℝ) : 0 ≤ cut t θ ∧ cut t θ ≤ 1 := by
  have hx := α_bounds θ
  have hy := h_bounds (t*θ)
  exact ⟨mul_nonneg hy.1 hx.1,(mul_le_of_le_one_left hx.1 hy.2).trans hx.2⟩

theorem cut_smooth : ContDiff ℝ ∞ (Function.uncurry cut) :=
  (h_smooth.comp (contDiff_fst.mul contDiff_snd)).mul (α_smooth.comp contDiff_snd)

theorem cut_ne {t θ : ℝ} (hc : cut t θ ≠ 0) : α θ ≠ 0 :=
  right_ne_zero_of_mul hc

theorem cut_support {t θ : ℝ} (hc : cut t θ ≠ 0) : 21/40 ≤ θ ∧ θ ≤ 23/20 :=
  α_support (cut_ne hc)

theorem cut_eq (j : ℕ) (θ : ℝ) : cut (tau j) θ = alpha j θ := by
  rw [cut,alpha]
  split
  · rename_i he
    rw [he,tau_zero,one_mul]
  rename_i he
  by_cases hz : α θ = 0
  · rw [hz,mul_zero]
  have h₁ : tau j ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (show (2:ℝ) ≤ 2^j from le_self_pow₀ (by norm_num) he)
  have h₂ := (α_range hz).2
  have h₃ := mul_le_mul_of_nonneg_left h₂.le (tau_pos j).le
  rw [h_one (by linarith only [h₁,h₃] : tau j * θ ≤ 23/40),one_mul]

theorem cut_angular (j : ℕ) (T : ℝ) :
    alpha j (T/tau j) = h T * angular j T := by
  rw [← cut_eq,cut,mul_div_cancel₀ _ (tau_pos j).ne',angular]

theorem angular_range (ha : alpha b (T/tau b) ≠ 0) :
    21/40*tau b < T ∧ T < 23/20*tau b ∧ T < 21/20 := by
  obtain ⟨hl,hr⟩ := SmoothPartition.angular_range (j:=b) (T:=T) (alpha_ne ha)
  refine ⟨hl,hr,lt_of_not_ge (fun he => ha ?_)⟩
  rw [cut_angular,h_zero he,zero_mul]

theorem angular_overlap (T : ℝ) (J : Finset ℕ) :
    (J.filter (fun b => alpha b (T/tau b) ≠ 0)).card ≤ 2 := by
  apply le_trans _ (SmoothPartition.angular_overlap T J)
  exact card_le_card (fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,alpha_ne (mem_filter.mp hi).2⟩)

/-- Exact ramp telescope for all real T. -/
theorem alpha_sum (hn : 1 ≤ n) (T : ℝ) :
    (∑ b ∈ range n, alpha b (T/tau b)) = h T - ramp (T/tau n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_range_one,show T/tau 1 = 2*(T/tau 0) from SmoothPartition.next 0 T,
      tau_zero,div_one,alpha_top]
  | succ n hn ih =>
    rw [sum_range_succ,ih,alpha,ite_eq_right (by omega),α,SmoothPartition.next]
    ring

theorem cover (hn : 1 ≤ n) (ht : 0 ≤ T) :
    (∑ b ∈ range n, alpha b (T/tau b)) + edge n T = h T := by
  rw [alpha_sum hn,edge_ramp,abs_of_nonneg ht,sub_add_cancel]

theorem symmetric (hn : 1 ≤ n) (ht : 0 ≤ T) (hu : T ≤ π/2) :
    (∑ b ∈ range n, alpha b (T/tau b)) + edge n T +
      ((∑ b ∈ range n, alpha b ((π/2-T)/tau b)) + edge n (π/2-T)) = 1 := by
  rw [cover hn ht,cover hn (sub_nonneg.mpr hu),h_symm]

theorem partition (hn : 1 ≤ n) (ht : 0 ≤ T) (hu : T ≤ π/2) :
    (∑ b ∈ range n, (alpha b (T/tau b) + alpha b ((π/2-T)/tau b))) +
      edge n T + edge n (π/2-T) = 1 := by
  rw [sum_add_distrib]
  linarith only [symmetric hn ht hu]

/-- Include both orientations around a single center, counting its edge once. -/
def sector (n : ℕ) (T : ℝ) :=
  (∑ b ∈ range n, (alpha b (T/tau b) + alpha b (-T/tau b))) + edge n T

theorem sector_eq (hn : 1 ≤ n) (T : ℝ) : sector n T = h |T| := by
  rw [sector,sum_add_distrib,alpha_sum hn,alpha_sum hn,edge]
  rcases le_total 0 T with ht|ht
  · rw [abs_of_nonneg ht,h_one (by linarith : -T ≤ 23/40)]
    ring
  · rw [abs_of_nonpos ht,h_one (by linarith : T ≤ 23/40)]
    ring

theorem sector_far (hn : 1 ≤ n) (ht : π/2 ≤ |T|) : sector n T = 0 := by
  rw [sector_eq hn,h_zero (by linarith only [ht,pi_gt_three])]

/-- Take any finite family containing both centers nearest to T. Additional
centers have no effect. The same argument includes T equal to a center. -/
theorem translated (hn : 1 ≤ n) {i : ℤ} (S : Finset ℤ)
    (hi : i ∈ S) (hj : i+1 ∈ S)
    (ht : i*(π/2) ≤ T) (hu : T ≤ ((i:ℝ)+1)*(π/2)) :
    (∑ j ∈ S, sector n (T-j*(π/2))) = 1 := by
  have hs : ({i,i+1} : Finset ℤ) ⊆ S := by
    intro j h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have hz (j : ℤ) (_hj : j ∈ S) (hj' : j ∉ ({i,i+1} : Finset ℤ)) :
      sector n (T-j*(π/2)) = 0 := by
    apply sector_far hn
    simp only [mem_insert,mem_singleton,not_or] at hj'
    rcases (show j+1 ≤ i ∨ i+2 ≤ j by omega) with he|he
    · have hp : (j:ℝ)+1 ≤ i := by exact_mod_cast he
      apply le_trans _ (le_abs_self _)
      linarith only [ht,mul_le_mul_of_nonneg_right hp (show 0 ≤ π/2 by positivity)]
    · have hp : (i:ℝ)+2 ≤ j := by exact_mod_cast he
      apply le_trans _ (neg_le_abs _)
      linarith only [hu,mul_le_mul_of_nonneg_right hp (show 0 ≤ π/2 by positivity)]
  rw [← sum_subset hs hz,sum_insert (by simp),sum_singleton,sector_eq hn,sector_eq hn,
    Int.cast_add,Int.cast_one,abs_of_nonneg (sub_nonneg.mpr ht),abs_of_nonpos (sub_nonpos.mpr hu),
    show -(T-((i:ℝ)+1)*(π/2)) = π/2-(T-i*(π/2)) by ring,h_symm]

/-- Exact finite cover of the closed full period in radians, including
both representatives of the common endpoint. -/
theorem full_period (hn : 1 ≤ n) (ht : -π ≤ T) (hu : T ≤ π) :
    (∑ j ∈ Icc (-2:ℤ) 2, sector n (T-j*(π/2))) = 1 := by
  rcases le_total T (-(π/2)) with h₁|h₁
  · apply translated hn _ (i:=-2) (by simp) (by simp)
    all_goals push_cast; linarith
  rcases le_total T 0 with h₂|h₂
  · apply translated hn _ (i:=-1) (by simp) (by simp)
    all_goals push_cast; linarith
  rcases le_total T (π/2) with h₃|h₃
  · apply translated hn _ (i:=0) (by simp) (by simp)
    all_goals push_cast; linarith
  · apply translated hn _ (i:=1) (by simp) (by simp)
    all_goals push_cast; linarith

open Filter Topology

theorem cut_deriv_zero (t : ℝ) (k : ℕ) (hh : θ < 21/40 ∨ 23/20 < θ) :
    iteratedDeriv k (cut t) θ = 0 := by
  have he : cut t =ᶠ[𝓝 θ] 0 := by
    rcases hh with he|he
    · filter_upwards [Iio_mem_nhds he] with x hx
      change cut t x = 0
      rw [cut,α_left hx.le,mul_zero]
    · filter_upwards [Ioi_mem_nhds he] with x hx
      change cut t x = 0
      rw [cut,α_right hx.le,mul_zero]
  rw [he.iteratedDeriv_eq k,iteratedDeriv_const_zero]

theorem cut_endpoints (t : ℝ) (k : ℕ) :
    iteratedDeriv k (cut t) (1/2) = 0 ∧ iteratedDeriv k (cut t) (6/5) = 0 :=
  ⟨cut_deriv_zero t k (by norm_num),cut_deriv_zero t k (by norm_num)⟩

theorem alpha_deriv_zero (b k : ℕ) (hh : θ < 21/40 ∨ 23/20 < θ) :
    iteratedDeriv k (alpha b) θ = 0 := by
  rw [← funext (cut_eq b)]
  exact cut_deriv_zero _ _ hh

theorem alpha_endpoints (b k : ℕ) :
    iteratedDeriv k (alpha b) (1/2) = 0 ∧ iteratedDeriv k (alpha b) (6/5) = 0 :=
  ⟨alpha_deriv_zero b k (by norm_num),alpha_deriv_zero b k (by norm_num)⟩

theorem alpha_uniform (k : ℕ) : ∃ C : ℝ, ∀ (b : ℕ) (θ : ℝ), ‖iteratedDeriv k (alpha b) θ‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((alpha_compact 0).iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    ((alpha_smooth 0).continuous_iteratedFDeriv (by simp))
  obtain ⟨D,hD⟩ := α_uniform k
  refine ⟨max C D,fun j θ => ?_⟩
  cases j with
  | zero =>
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hC θ).trans (le_max_left _ _)
  | succ j => exact (hD θ).trans (le_max_right _ _)

theorem angular_uniform (k : ℕ) : ∃ C : ℝ, ∀ (b : ℕ) (T : ℝ),
    ‖iteratedDeriv k (fun t => alpha b (t/tau b)) T‖ ≤ C/tau b^k := by
  obtain ⟨C,hC⟩ := alpha_uniform k
  refine ⟨C,fun b T => ?_⟩
  have hc : ContDiff ℝ k (alpha b) := (alpha_smooth b).of_le (by simp)
  rw [show (fun t => alpha b (t/tau b)) = fun t : ℝ => alpha b ((tau b)⁻¹*t) by
    funext t; rw [div_eq_mul_inv,mul_comm],iteratedDeriv_comp_const_mul hc]
  rw [inv_pow,norm_mul,norm_inv,norm_pow,Real.norm_eq_abs (tau b),abs_of_pos (tau_pos b),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC b _) (pow_nonneg (tau_pos b).le _)

end SectorGate

