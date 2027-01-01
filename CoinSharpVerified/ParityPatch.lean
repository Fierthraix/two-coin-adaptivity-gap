import SwapRestore

/-!
Identify the finite critical graph patch in real coordinates with a sum of
four torus multipliers. For each coordinate there are two distinct lifts of
a point modulo π in the principal interval (-π,π]. The five integer summands
in the real patch include these two and extra zero terms.
-/
noncomputable section
namespace ParityPatch
open Real Centered RadialIntegral SwapRestore Finset CriticalGeometry

def wrap (x : ℝ) : ℝ :=
  2*π * (AddCircle.equivIoc 1 (-(1/2)) (↑(x/(2*π)) : UnitAddCircle)).val

variable {x T w z t l μ H a b : ℝ} {J : ℕ}

theorem wrap_eq (hx : x ∈ Set.Ioc (-π) π) : wrap x = x := by
  have hp : 0 < 2*π := by positivity
  have hu : x/(2*π) ∈ Set.Ioc (-(1/2)) (-(1/2)+1) := by
    rw [Set.mem_Ioc,lt_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hx.1,hx.2]
  rw [wrap,AddCircle.equivIoc_coe_eq hu]
  exact mul_div_cancel₀ _ hp.ne'

theorem wrap_add (x : ℝ) : wrap (x+2*π) = wrap x := by
  rw [wrap,wrap,add_div,div_self (by positivity : 2*π ≠ 0),
    AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem wrap_sub (x : ℝ) : wrap (x-2*π) = wrap x := by
  simpa only [sub_add_cancel] using (wrap_add (x-2*π)).symm

theorem radians_angle (T w z : ℝ) : radians (angle T w z) = ![wrap T,wrap w,wrap z] := by
  funext i
  fin_cases i <;> rfl

theorem principal (s : Reconstruction.Torus) (i : Fin 3) :
    radians s i ∈ Set.Ioc (-π) π := by
  let u := UnitAddTorus.measurableEquivPiIoc corner s
  have hu : -(1/2) < u.val i ∧ u.val i ≤ -(1/2)+1 := u.property i
  change -π < 2*π*(u.val i) ∧ 2*π*(u.val i) ≤ π
  constructor
  · linarith only [mul_lt_mul_of_pos_left hu.1 pi_pos]
  · linarith only [mul_le_mul_of_nonneg_left hu.2 pi_pos.le]

/-- Among the five real candidates, exactly two are in the chosen
    half-open fundamental interval. -/
theorem reps (hx : |x| ≤ 3*π/2) :
    ∃ m n : ℤ, m ∈ MatchedRoot.shifts ∧ n ∈ MatchedRoot.shifts ∧ m ≠ n ∧
      wrap x = x-m*π ∧ wrap (x+π) = x-n*π ∧
      ∀ i ∈ MatchedRoot.shifts, x-i*π ∈ Set.Ioc (-π) π → i = m ∨ i = n := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hp := pi_pos
  have aux {m n : ℤ} (hm : m ∈ MatchedRoot.shifts) (hn : n ∈ MatchedRoot.shifts)
      (he : m ≠ n) (hw : wrap x = x-m*π) (hz : wrap (x+π) = x-n*π)
      (h₁ : x-m*π ∈ Set.Ioc (-π) π) (h₂ : x-n*π ∈ Set.Ioc (-π) π) :
      ∃ m n : ℤ, m ∈ MatchedRoot.shifts ∧ n ∈ MatchedRoot.shifts ∧ m ≠ n ∧
        wrap x = x-m*π ∧ wrap (x+π) = x-n*π ∧
        ∀ i ∈ MatchedRoot.shifts, x-i*π ∈ Set.Ioc (-π) π → i = m ∨ i = n := by
    refine ⟨m,n,hm,hn,he,hw,hz,fun i _ hi => ?_⟩
    have near {k : ℤ} (hk : x-k*π ∈ Set.Ioc (-π) π) : i < k+2 ∧ k < i+2 := by
      have ha : (i:ℝ) < (k:ℝ)+2 ∧ (k:ℝ) < (i:ℝ)+2 := by
        constructor <;> apply lt_of_mul_lt_mul_right _ hp.le <;>
          linarith only [hk.1,hk.2,hi.1,hi.2]
      exact_mod_cast ha
    obtain ⟨hm₁,hm₂⟩ := near h₁
    obtain ⟨hn₁,hn₂⟩ := near h₂
    have ha : (m:ℝ) < (n:ℝ)+2 ∧ (n:ℝ) < (m:ℝ)+2 := by
      constructor <;> apply lt_of_mul_lt_mul_right _ hp.le <;>
        linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
    have hb : m < n+2 ∧ n < m+2 := by exact_mod_cast ha
    omega
  by_cases hl : x ≤ -π
  · apply aux (m := -2) (n := -1) (by decide) (by decide) (by decide)
    · rw [← wrap_add,wrap_eq (by constructor <;> linarith)]
      push_cast; ring
    · rw [wrap_eq (by constructor <;> linarith)]
      push_cast; ring
    · push_cast; constructor <;> linarith
    · push_cast; constructor <;> linarith
  by_cases hc : x ≤ 0
  · apply aux (m := 0) (n := -1) (by decide) (by decide) (by decide)
    · rw [wrap_eq (by constructor <;> linarith)]
      push_cast; ring
    · rw [wrap_eq (by constructor <;> linarith)]
      push_cast; ring
    · push_cast; constructor <;> linarith
    · push_cast; constructor <;> linarith
  have he : wrap (x+π) = x-π := by
    rw [← wrap_sub,show x+π-2*π = x-π by ring,wrap_eq (by constructor <;> linarith)]
  by_cases hr : x ≤ π
  · apply aux (m := 0) (n := 1) (by decide) (by decide) (by decide)
    · rw [wrap_eq (by constructor <;> linarith)]
      push_cast; ring
    · simpa using he
    · push_cast; constructor <;> linarith
    · push_cast; constructor <;> linarith
  · apply aux (m := 2) (n := 1) (by decide) (by decide) (by decide)
    · rw [← wrap_sub,wrap_eq (by constructor <;> linarith)]
      push_cast; ring
    · simpa using he
    · push_cast; constructor <;> linarith
    · push_cast; constructor <;> linarith

/-- One-dimensional reduction when the original bump is supported in
    the open principal interval. -/
theorem reduce (hx : |x| ≤ 3*π/2) (f : ℝ → ℝ)
    (hf : ∀ u, f u ≠ 0 → |u| < π) :
    (∑ i ∈ MatchedRoot.shifts, f (x-i*π)) =
      ∑ j ∈ range 2, f (wrap (x+j*π)) := by
  obtain ⟨m,n,hm,hn,hne,hw,hz,hcover⟩ := reps hx
  have hsub : ({m,n} : Finset ℤ) ⊆ MatchedRoot.shifts := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hm
    · exact hn
  rw [← sum_subset hsub, sum_pair hne]
  · simp [sum_range_succ,hw,hz]
  intro i hi hout
  by_contra h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hf _ h)
  exact hout (by simpa using hcover i hi ⟨h₁,h₂.le⟩)

/-- This step needs just the transverse support condition, independently
    of a match, differentiability, or even positivity of the test. -/
theorem patch_reduce {A B : ℝ} (hw : |w| ≤ 3*π/2) (hz : |z| ≤ 3*π/2)
    (hA : |A| ≤ π/2) (hB : |B| ≤ π/2) (F : ℝ → ℝ → ℝ)
    (hF : ∀ r s, F r s ≠ 0 → |r| ≤ 1/2 ∧ |s| ≤ 1/2) :
    (∑ i ∈ MatchedRoot.shifts, ∑ j ∈ MatchedRoot.shifts, F (w-A-i*π) (z-B-j*π)) =
      ∑ u ∈ range 2, ∑ v ∈ range 2,
        F (wrap (w+u*π)-A) (wrap (z+v*π)-B) := by
  have haux (a d : ℝ) (ha : |a-d| ≤ 1/2) (hd : |d| ≤ π/2) : |a| < π := by
    have h := abs_add_le (a-d) d
    rw [sub_add_cancel] at h
    linarith only [h,ha,hd,pi_gt_three]
  have h₁ : (∑ i ∈ MatchedRoot.shifts, ∑ j ∈ MatchedRoot.shifts,
      F ((w-i*π)-A) ((z-j*π)-B)) =
      ∑ u ∈ range 2, ∑ j ∈ MatchedRoot.shifts, F (wrap (w+u*π)-A) ((z-j*π)-B) := by
    apply reduce hw (fun a => ∑ j ∈ MatchedRoot.shifts, F (a-A) ((z-j*π)-B))
    intro a ha
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ha
    exact haux _ _ (hF _ _ hj).1 hA
  simp_rw [sub_right_comm w A,sub_right_comm z B]
  rw [h₁]
  apply sum_congr rfl
  intro u _
  apply reduce hz (fun b => F (wrap (w+u*π)-A) (b-B))
  exact fun b hb => haux _ _ (hF _ _ hb).2 hB

theorem shells_support (h : Annuli.Valid t l μ H J) (r s : ℝ)
    (hf : MatchedRoot.shells t H J r s ≠ 0) :
    |r| ≤ 1/2 ∧ |s| ≤ 1/2 := by
  rw [MatchedRoot.shells,SmoothPartition.psi_sum] at hf
  have he : (H*r/2^J)^2 + (H*t*s/2^J)^2 < 4 :=
    lt_of_not_ge (fun h => hf (SmoothPartition.disk_zero h))
  have h₁ : |H*r/2^J| ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [he,sq_nonneg (H*t*s/2^J)]
  have h₂ : |H*t*s/2^J| ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [he,sq_nonneg (H*r/2^J)]
  obtain ⟨ht,hu⟩ := thin h
  have hH := h.hH
  have hp := h.ht
  unfold Annuli.r at ht hu
  rw [div_le_iff₀ hp,div_le_iff₀ hH] at ht
  rw [div_le_iff₀ hH] at hu
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^J),div_le_iff₀ (by positivity),
    abs_mul,abs_of_pos hH] at h₁
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^J),div_le_iff₀ (by positivity),
    abs_mul,abs_of_pos (mul_pos hH hp)] at h₂
  constructor
  · apply le_of_mul_le_mul_left _ hH
    linarith only [h₁,hu]
  · apply le_of_mul_le_mul_left _ (mul_pos hH hp)
    linarith only [h₂,ht]

theorem band_angle (h : Annuli.Valid t l μ H J) (hd : 1-a-b = D l μ)
    (he : b-a = E l μ) (hT : T ∈ Set.Ioc (-π) π) (w z : ℝ) :
    band t l μ H a b J (angle T w z) =
      ↑(SectorGate.cut t (T/t) * MatchedRoot.shells t H J
        (wrap w - w₀ l (sin T) (cos T)) (wrap z - z₀ μ (sin T) (cos T))) := by
  rw [RadialIntegral.telescope h hd he,MatchedRoot.shells,SmoothPartition.psi_sum]
  simp only [theta,U,V,radians_angle,Matrix.cons_val_zero,Matrix.cons_val_one,
    wrap_eq hT,GraphPhase.w,GraphPhase.z,
    mul_div_cancel₀ _ h.ht.ne',w₀,z₀,Annuli.r]
  rfl

/-- Reusable for a branch built with another transverse test or a
    longitudinal gate. The weight may be arbitrary at the fixed angle. -/
theorem four_eq_patch (M : Reconstruction.Torus → ℂ) (T l μ A : ℝ) (F : ℝ → ℝ → ℝ)
    (hw : |w| ≤ 3*π/2) (hz : |z| ≤ 3*π/2)
    (hF : ∀ r s, F r s ≠ 0 → |r| ≤ 1/2 ∧ |s| ≤ 1/2)
    (hM : ∀ w z, M (angle T w z) = ↑(A *
      F (wrap w - w₀ l (sin T) (cos T)) (wrap z - z₀ μ (sin T) (cos T)))) :
    four M (angle T w z) = ↑(A * MatchedRoot.patch l μ (sin T) (cos T) w z F) := by
  have hA : |w₀ l (sin T) (cos T)| ≤ π/2 :=
    abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have hB : |z₀ μ (sin T) (cos T)| ≤ π/2 := by
    rw [z₀,abs_neg]
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  rw [MatchedRoot.patch,patch_reduce hw hz hA hB _ hF,four]
  simp only [shift_angle,Int.cast_zero,zero_mul,add_zero,Int.cast_natCast,
    hM,mul_sum,Complex.ofReal_sum]

/-- The four parity shifts give exactly the complete real angular patch,
    including at either boundary of the period in w and z. -/
theorem first (h : Annuli.Valid t l μ H J) (hd : 1-a-b = D l μ)
    (he : b-a = E l μ) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ 3*π/2) (hz : |z| ≤ 3*π/2) :
    four (band t l μ H a b J) (angle T w z) =
      ↑(SectorGate.cut t (T/t) *
        MatchedRoot.patch l μ (sin T) (cos T) w z (MatchedRoot.shells t H J)) := by
  exact four_eq_patch _ _ _ _ _ _ hw hz (shells_support h) (band_angle h hd he hT)

theorem four_swap (M : Reconstruction.Torus → ℂ) (T w z : ℝ) :
    four (M ∘ swap) (angle T w z) = four M (angle T (z-π/2) (w-π/2)) := by
  rw [four,four,sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [Function.comp_apply,shift_angle,swap_angle,shift_angle]
  congr 2 <;> ring

theorem second (h : Annuli.Valid t l μ H J) (hd : 1-a-b = D μ l)
    (he : b-a = E μ l) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ π) (hz : |z| ≤ π) :
    four (swappedBand t l μ H a b J) (angle T w z) =
      ↑(SectorGate.cut t (T/t) * MatchedRoot.patch l μ (sin T) (cos T)
        (z-π/2) (w-π/2) (MatchedRoot.shells t H J)) := by
  have hd' : 1-a-(1-b) = D l μ := by
    rw [show 1-a-(1-b) = b-a by ring,he,E,D,mul_comm (μ^2)]
  have he' : (1-b)-a = E l μ := by
    rw [show 1-b-a = 1-a-b by ring,hd,D,E,mul_comm (μ^2)]
  have half (u : ℝ) (hu : |u| ≤ π) : |u-π/2| ≤ 3*π/2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,pi_pos]
  rw [swappedBand,four_swap,first h hd' he' hT (half _ hz) (half _ hw)]

theorem first_profile (h : Annuli.Valid t l μ H J) (hd : 1-a-b = D l μ)
    (he : b-a = E l μ) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ π) (hz : |z| ≤ π) (S : ℝ) (u : ℂ) :
    four (band t l μ H a b J) (angle T w z) =
      ↑(SectorGate.cut t (T/t) * MatchedRoot.patch l μ (sin T) (cos T) w z
        (MatchedRoot.profile t l μ (sin T) (cos T) S H J u)) := by
  rw [MatchedRoot.profile,ite_eq_left h.hy']
  exact first h hd he hT (by linarith only [hw,pi_pos]) (by linarith only [hz,pi_pos])

theorem second_profile (h : Annuli.Valid t l μ H J) (hd : 1-a-b = D μ l)
    (he : b-a = E μ l) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ π) (hz : |z| ≤ π) (S : ℝ) (u : ℂ) :
    four (swappedBand t l μ H a b J) (angle T w z) =
      ↑(SectorGate.cut t (T/t) * MatchedRoot.patch l μ (sin T) (cos T)
        (z-π/2) (w-π/2) (MatchedRoot.profile t l μ (sin T) (cos T) S H J u)) := by
  rw [MatchedRoot.profile,ite_eq_left h.hy']
  exact second h hd he hT hw hz

theorem both (h : Annuli.Valid t l μ H J) (hg : Annuli.Valid t μ l H J)
    (hd : 1-a-b = D l μ) (he : b-a = E l μ) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ π) (hz : |z| ≤ π) (S : ℝ) (u v : ℂ) :
    four (band t l μ H a b J) (angle T w z) +
      four (swappedBand t μ l H a b J) (angle T w z) =
      ↑(SectorGate.cut t (T/t) * MatchedRoot.twoBranches t l μ T w z S H J u v) := by
  rw [first_profile h hd he hT hw hz S u,second_profile hg hd he hT hw hz S v,
    MatchedRoot.twoBranches,mul_add,Complex.ofReal_add]

theorem torus_both (h : Annuli.Valid t l μ H J) (hg : Annuli.Valid t μ l H J)
    (hd : 1-a-b = D l μ) (he : b-a = E l μ) (s : Reconstruction.Torus)
    (S : ℝ) (u v : ℂ) :
    four (band t l μ H a b J) s + four (swappedBand t μ l H a b J) s =
      ↑(SectorGate.cut t (theta t s) *
        MatchedRoot.twoBranches t l μ (radians s 0) (radians s 1) (radians s 2) S H J u v) := by
  have hu (i : Fin 3) : |radians s i| ≤ π :=
    abs_le.mpr ⟨(principal s i).1.le,(principal s i).2⟩
  have e := both h hg hd he (principal s 0) (hu 1) (hu 2) S u v
  rw [show angle (radians s 0) (radians s 1) (radians s 2) = s from radian_radians s] at e
  exact e

/-- Both branches critical. No smallness restriction on an angular weight
    is needed. The two profiles sum to exactly the common cutoff. -/
theorem plateau {S : ℝ} (h : Annuli.Valid t l μ H J) (hg : Annuli.Valid t μ l H J)
    (hd : 1-a-b = D l μ) (he : b-a = E l μ) (hT : T ∈ Set.Ioc (-π) π)
    (hw : |w| ≤ π) (hz : |z| ≤ π) (hS : 0 < S) (hs : 2880000 ≤ S*t^2)
    (hH : S = H/2^J) (hp : ‖pulled a b T w z‖ ≤ 1/(100000*S)) :
    four (band t l μ H a b J) (angle T w z) +
      four (swappedBand t μ l H a b J) (angle T w z) = ↑(SectorGate.cut t (T/t)) := by
  rw [both h hg hd he hT hw hz S 0 0]
  by_cases ha : SectorGate.cut t (T/t) = 0
  · rw [ha,zero_mul]
  obtain ⟨hl,hr⟩ := SectorGate.cut_support ha
  have hh := SmoothPartition.chart_bounds (x := T/t) h.ht h.ht'
    ⟨by linarith only [hl],by linarith only [hr]⟩
  rw [mul_div_cancel₀ _ h.ht.ne'] at hh
  have harc : Arc t l μ (sin T) (cos T) := by
    have e := arc_trig (T := T) h.ht h.ht' hh.1 hh.2.1 hh.2.2 h.hx.1 h.hx.2 h.hy.1 h.hy.2 h.hy'
    exact e
  have eq := MatchedRoot.mixedPlateau (MatchedRoot.regular harc) hd he hS hs hH hp hw hz
    (Or.inl rfl : (0:ℂ) = 0 ∨ ‖(0:ℂ)‖ = 3) (Or.inl rfl : (0:ℂ) = 0 ∨ ‖(0:ℂ)‖ = 3)
  rw [MatchedRoot.twoBranches,eq,mul_one]

end ParityPatch
