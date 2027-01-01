import SplitScale
import Sectors
import ParityPatch

/-!
A full period of lifted regular charts and the exact residual weights.
The central edge is counted once at each quarter-turn. The complementary
mask records every scale not certified in both critical orientations.
-/
noncomputable section
namespace SectorCover
open Real Reconstruction Localization RadialIntegral SwapRestore Finset
open AngularCount (tau)
open ParityPatch (wrap wrap_eq wrap_add wrap_sub principal radians_angle)
open SectorGate (sector sector_far alpha)

variable {n j N : ℕ} {T a b x y S H : ℝ}

theorem sector_wrap (hn : 1 ≤ n) (h₁ : -(3*π/2) ≤ T) (h₂ : T ≤ 3*π/2) :
    sector n (wrap T) = sector n T := by
  by_cases hl : T ≤ -π
  · rw [← wrap_add,wrap_eq (by constructor <;> linarith [pi_pos])]
    rw [sector_far hn (le_trans (by linarith : π/2 ≤ T+2*π) (le_abs_self _)),
        sector_far hn (le_trans (by linarith [pi_pos] : π/2 ≤ -T) (neg_le_abs _))]
  by_cases hr : T ≤ π
  · rw [wrap_eq ⟨lt_of_not_ge hl,hr⟩]
  rw [← wrap_sub,wrap_eq (by constructor <;> linarith [pi_pos])]
  rw [sector_far hn (le_trans (by linarith : π/2 ≤ -(T-2*π)) (neg_le_abs _)),
      sector_far hn (le_trans (by linarith [pi_pos] : π/2 ≤ T) (le_abs_self _))]

theorem opposite (hn : 1 ≤ n) (ht : T ∈ Set.Ioc (-π) π) :
    sector n (wrap (T-π)) = sector n (T-π) + sector n (T+π) := by
  obtain ⟨h₁,h₂⟩ := ht
  rcases le_or_gt T 0 with h|h
  · rw [← wrap_add,show T-π+2*π = T+π by ring,wrap_eq (by constructor <;> linarith [pi_pos]),
      sector_far hn (le_trans (by linarith [pi_pos] : π/2 ≤ -(T-π)) (neg_le_abs _)),zero_add]
  rw [wrap_eq (by constructor <;> linarith [pi_pos]),
    sector_far hn (le_trans (by linarith [pi_pos] : π/2 ≤ T+π) (le_abs_self _)),add_zero]

/-- The five real centers in full_period fold to exactly four distinct
    centers after projection to the circle. -/
theorem wrapped_period (hn : 1 ≤ n) (ht : T ∈ Set.Ioc (-π) π) :
    (∑ i ∈ range 4, sector n (wrap (T-i*(π/2)))) = 1 := by
  have hp := SectorGate.full_period hn ht.1.le ht.2
  have he : Icc (-2:ℤ) 2 = {-2,-1,0,1,2} := by decide
  rw [he] at hp
  norm_num [sum_insert,sum_singleton] at hp
  norm_num [sum_range_succ]
  rw [wrap_eq ht,sector_wrap hn (by linarith [ht.1]) (by linarith [ht.2,pi_pos]),
    show 2*(π/2) = π by ring,opposite hn ht,
    show T-3*(π/2) = T+π/2-2*π by ring,wrap_sub,
    sector_wrap hn (by linarith [ht.1,pi_pos]) (by linarith [ht.2])]
  convert hp using 1
  ring_nf

def center (i : ℕ) (s : Torus) : Torus := Sectors.quarter (-(i:ℤ)) s
def weight (j : ℕ) (s : Torus) : ℝ := alpha j (radians s 0/tau j)
def total (j : ℕ) (s : Torus) : ℝ :=
  ∑ i ∈ range 4, (weight j (center i s) + weight j (-(center i s)))
def budget (I : Finset ℕ) (s : Torus) : ℝ := ∑ j ∈ I, total j s

/-- Exactly one edge term per quarter-turn, shared by the two orientations. -/
def edges (n : ℕ) (s : Torus) : ℝ :=
  ∑ i ∈ range 4, SmoothPartition.edge n (radians (center i s) 0)

def regular (I : Finset ℕ) (M : ℕ → Torus → ℂ) (s : Torus) : ℂ :=
  ∑ j ∈ I, Sectors.extend (M j) s

theorem center_coord (i : ℕ) (s : Torus) :
    radians (center i s) 0 = wrap (radians s 0-i*(π/2)) := by
  have e : Centered.angle (radians s 0) (radians s 1) (radians s 2) = s := radian_radians s
  rw [center,← e,Sectors.quarter_angle,radians_angle,e]
  simp [sub_eq_add_neg]

theorem weight_neg (j : ℕ) (s : Torus) :
    weight j (-s) = alpha j (-radians s 0/tau j) := by
  have e : Centered.angle (radians s 0) (radians s 1) (radians s 2) = s := radian_radians s
  rw [weight,← e,Sectors.neg_angle,radians_angle,e]
  change alpha j (wrap (-radians s 0)/tau j) = _
  obtain ⟨hl,hr⟩ := principal s 0
  rcases eq_or_lt_of_le hr with h|h
  · rw [h,← wrap_add,show -π+2*π = π by ring,wrap_eq ⟨by linarith [pi_pos],le_rfl⟩]
    have hz (u : ℝ) (hu : u = π ∨ u = -π) : alpha j (u/tau j) = 0 := by
      by_contra hn
      obtain ⟨h₁,_,h₂⟩ := SectorGate.angular_range hn
      rcases hu with rfl|rfl <;> linarith only [h₁,h₂,SmoothPartition.tau_pos j,pi_gt_three]
    rw [hz _ (Or.inl rfl),hz _ (Or.inr rfl)]
  rw [wrap_eq (by constructor <;> linarith)]

theorem complete (hn : 1 ≤ n) (s : Torus) : budget (range n) s + edges n s = 1 := by
  rw [budget,edges]
  unfold total
  rw [sum_comm,← sum_add_distrib]
  refine Eq.trans ?_ (wrapped_period hn (principal s 0))
  apply sum_congr rfl
  intro i _
  rw [← center_coord,SectorGate.sector]
  simp only [weight_neg]
  rfl

theorem budget_nonneg (I : Finset ℕ) (s : Torus) : 0 ≤ budget I s := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro i _
  exact add_nonneg (SectorGate.alpha_bounds _ _).1 (SectorGate.alpha_bounds _ _).1

theorem edges_nonneg (n : ℕ) (s : Torus) : 0 ≤ edges n s :=
  sum_nonneg (fun _ _ => (SmoothPartition.edge_bounds _ _).1)

theorem edges_zero {s : Torus} (h : ∀ i < 4, 23/20*tau n ≤ |radians (center i s) 0|) :
    edges n s = 0 :=
  sum_eq_zero fun i hi => SmoothPartition.edge_zero (h i (mem_range.mp hi))

theorem mask {I : Finset ℕ} (hn : 1 ≤ n) (hi : I ⊆ range n) (s : Torus) :
    budget I s + budget (range n \ I) s + edges n s = 1 := by
  rw [add_comm (budget I s),budget,budget,sum_sdiff hi]
  exact complete hn s

theorem budget_le {I : Finset ℕ} (hn : 1 ≤ n) (hi : I ⊆ range n) (s : Torus) :
    budget I s ≤ 1 := by
  linarith only [mask hn hi s,budget_nonneg (range n \ I) s,edges_nonneg n s]

/-- Smallness of the original centered deletion symbol. -/
def Small (a b S : ℝ) (s : Torus) :=
  ‖symbol (character centered s) (weights a b)‖ ≤ 1/(100000*S)

theorem Small.centered {s : Torus} (h : Small a b S s) (i : ℕ) :
    Small a b S (center i s) := by
  unfold Small center
  rw [Sectors.quarter_symbol]
  exact h

theorem Small.neg {s : Torus} (h : Small a b S s) : Small a b S (-s) := by
  rw [Small,Sectors.neg_symbol_norm]
  exact h

theorem Small.pulled {s : Torus} (h : Small a b S s) :
    ‖CriticalGeometry.pulled a b (radians s 0) (radians s 1) (radians s 2)‖ ≤ 1/(100000*S) := by
  rw [← Centered.symbol_eq,show Centered.angle (radians s 0) (radians s 1) (radians s 2) = s
    from radian_radians s]
  exact h

structure Fits (a b S : ℝ) (j : ℕ) (M : Torus → ℂ) : Prop where
  bound : ∀ s, ‖four M s‖ ≤ weight j s
  plateau : ∀ s, Small a b S s → four M s = ↑(weight j s)

variable {s : Torus} {I : Finset ℕ} {M : ℕ → Torus → ℂ}

theorem extend_bound {F : Torus → ℂ} (h : Fits a b S j F) (s : Torus) :
    ‖Sectors.extend F s‖ ≤ total j s := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  exact (norm_add_le _ _).trans (add_le_add (h.bound _) (h.bound _))

theorem extend_eq {F : Torus → ℂ} (h : Fits a b S j F) (hs : Small a b S s) :
    Sectors.extend F s = ↑(total j s) := by
  rw [Sectors.extend,total,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_add]
  exact congrArg₂ (· + ·) (h.plateau _ (hs.centered i)) (h.plateau _ (hs.centered i).neg)

theorem regular_bound (h : ∀ j ∈ I, Fits a b S j (M j)) (s : Torus) :
    ‖regular I M s‖ ≤ budget I s :=
  (norm_sum_le _ _).trans (sum_le_sum fun i hi => extend_bound (h i hi) s)

theorem regular_eq (h : ∀ j ∈ I, Fits a b S j (M j)) (hs : Small a b S s) :
    regular I M s = ↑(budget I s) := by
  rw [regular,budget,Complex.ofReal_sum]
  exact sum_congr rfl fun i hi => extend_eq (h i hi) hs

/-- Exact residual for any active mask with a certified two-branch test.
    The terms for omitted scales and the four edges remain scalar weights. -/
theorem covered (hn : 1 ≤ n) (hi : I ⊆ range n) (h : ∀ j ∈ I, Fits a b S j (M j))
    (hs : Small a b S s) :
    regular I M s + ↑(budget (range n \ I) s) + ↑(edges n s) = 1 := by
  rw [regular_eq h hs,← Complex.ofReal_add,← Complex.ofReal_add,mask hn hi,Complex.ofReal_one]

theorem bounded (hn : 1 ≤ n) (hi : I ⊆ range n) (h : ∀ j ∈ I, Fits a b S j (M j))
    (s : Torus) :
    ‖regular I M s‖ + budget (range n \ I) s + edges n s ≤ 1 := by
  linarith only [regular_bound h s,mask hn hi s]

/-- Common scale and rate assumptions used by either kind of transverse
    test. No branch is assumed critical in this structure. -/
structure Data (x y a b S H : ℝ) (N n : ℕ) : Prop where
  hx : x ∈ Set.Icc 0 (9/10)
  hy : y ∈ Set.Icc 0 (9/10)
  hd : 1-a-b = CriticalGeometry.D x y
  he : b-a = CriticalGeometry.E x y
  hS : 0 < S
  hs : 1700/√S ≤ tau n
  hH : S = H/2^N

theorem Data.scale (d : Data x y a b S H N n) (hj : j < n) : 2880000 ≤ S*tau j^2 :=
  MatchedRoot.scaleAt d.hS d.hs hj.le

theorem weight_eq (j : ℕ) (s : Torus) :
    weight j s = SectorGate.cut (tau j) (theta (tau j) s) :=
  (SectorGate.cut_eq _ _).symm

theorem principal_abs (s : Torus) (i : Fin 3) : |radians s i| ≤ π :=
  abs_le.mpr ⟨(principal s i).1.le,(principal s i).2⟩

/-- An arbitrary patch identity gives both the norm bound and the exact
    low-symbol value, even for mixed critical and noncritical branches. -/
theorem Data.fits {F : Torus → ℂ} {u v : ℂ} (d : Data x y a b S H N n) (hj : j < n)
    (hu : u = 0 ∨ ‖u‖ = 3) (hv : v = 0 ∨ ‖v‖ = 3)
    (hf : ∀ s, four F s = ↑(weight j s * MatchedRoot.twoBranches (tau j) x y
      (radians s 0) (radians s 1) (radians s 2) S H N u v)) :
    Fits a b S j F := by
  have harc (s : Torus) (hz : weight j s ≠ 0) :
      MatchedRoot.Regular (tau j) x y (sin (radians s 0)) (cos (radians s 0)) :=
    MatchedRoot.angularRegular d.hx d.hy (SectorGate.alpha_ne hz)
  constructor
  · intro s
    rw [hf]
    by_cases hz : weight j s = 0
    · rw [hz,zero_mul,Complex.ofReal_zero,norm_zero]
    have ha : 0 ≤ weight j s := (SectorGate.alpha_bounds _ _).1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha
      (MatchedRoot.twoBound (harc s hz) d.hS (d.scale hj) d.hH hu hv _ _)
  · intro s hs
    rw [hf]
    by_cases hz : weight j s = 0
    · rw [hz,zero_mul]
    have eq := MatchedRoot.mixedPlateau (harc s hz) d.hd d.he d.hS (d.scale hj) d.hH hs.pulled
      (principal_abs s 1) (principal_abs s 2) hu hv
    rw [MatchedRoot.twoBranches,eq,mul_one]

def indices (x y : ℝ) (n : ℕ) :=
  (range n).filter (fun j => x ≤ tau j ∧ y ≤ tau j)

theorem indices_subset (x y : ℝ) (n : ℕ) : indices x y n ⊆ range n :=
  filter_subset _ _

theorem indices_of_order (h : y ≤ x) (n : ℕ) :
    indices x y n = (range n).filter (fun j => x ≤ tau j) := by
  ext j
  simp only [indices,mem_filter]
  exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,h.trans a.2⟩⟩

theorem indices_full (hx : x ≤ tau n) (hy : y ≤ tau n) : indices x y n = range n := by
  apply filter_true_of_mem
  intro j hj
  have ht : tau n ≤ tau j := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^j)
    (pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le)
  exact ⟨hx.trans ht,hy.trans ht⟩

def critical (x y a b H : ℝ) (N j : ℕ) : Torus → ℂ :=
  band (tau j) x y H a b N + swappedBand (tau j) y x H a b N

theorem four_add (M L : Torus → ℂ) (s : Torus) :
    four (M+L) s = four M s + four L s := by
  simp only [four,Pi.add_apply,sum_add_distrib]

theorem extend_add (M L : Torus → ℂ) (s : Torus) :
    Sectors.extend (M+L) s = Sectors.extend M s + Sectors.extend L s := by
  simp only [Sectors.extend,four_add,sum_add_distrib]
  ring

theorem Data.validFirst (d : Data x y a b S H N n) (hj : j < n) (hy : y ≤ tau j) :
    Annuli.Valid (tau j) x y H N := by
  have h₀ : 0 < H := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^N)).mp
    (d.hH ▸ d.hS)
  have h₁ : MatchedRoot.Scale (tau j) S := by
    unfold MatchedRoot.Scale
    linarith only [d.scale hj]
  exact ⟨SmoothPartition.tau_pos j,SmoothPartition.tau_le_one j,d.hx,d.hy,hy,h₀,
    h₁.dyadic d.hS (SmoothPartition.tau_pos j) d.hH le_rfl⟩

theorem Data.validSecond (d : Data x y a b S H N n) (hj : j < n) (hx : x ≤ tau j) :
    Annuli.Valid (tau j) y x H N := by
  have h₀ : 0 < H := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^N)).mp
    (d.hH ▸ d.hS)
  have h₁ : MatchedRoot.Scale (tau j) S := by
    unfold MatchedRoot.Scale
    linarith only [d.scale hj]
  exact ⟨SmoothPartition.tau_pos j,SmoothPartition.tau_le_one j,d.hy,d.hx,hx,h₀,
    h₁.dyadic d.hS (SmoothPartition.tau_pos j) d.hH le_rfl⟩

theorem Data.critical_fits (d : Data x y a b S H N n) (hj : j ∈ indices x y n) :
    Fits a b S j (critical x y a b H N j) := by
  obtain ⟨hj,hx,hy⟩ := mem_filter.mp hj
  have h := mem_range.mp hj
  apply d.fits h (u := 0) (v := 0) (Or.inl rfl) (Or.inl rfl)
  intro s
  rw [critical,four_add,weight_eq]
  exact ParityPatch.torus_both (d.validFirst h hy) (d.validSecond h hx) d.hd d.he s S 0 0

/-- Regular multiplier made from the actual two critical torus bands. -/
def active (x y a b H : ℝ) (N n : ℕ) :=
  regular (indices x y n) (critical x y a b H N)

/-- Exact identity with two explicit scalar remainders. No estimate for
    their reconstructed costs is part of this result. -/
theorem Data.active_cover (d : Data x y a b S H N n) (hn : 1 ≤ n) (hs : Small a b S s) :
    active x y a b H N n s + ↑(budget (range n \ indices x y n) s) + ↑(edges n s) = 1 :=
  covered hn (indices_subset x y n) (fun _ hj => d.critical_fits hj) hs

theorem Data.active_bound (d : Data x y a b S H N n) (hn : 1 ≤ n) (s : Torus) :
    ‖active x y a b H N n s‖ + budget (range n \ indices x y n) s + edges n s ≤ 1 :=
  bounded hn (indices_subset x y n) (fun _ hj => d.critical_fits hj) s

theorem Data.full_critical (d : Data x y a b S H N n) (hn : 1 ≤ n)
    (hx : x ≤ tau n) (hy : y ≤ tau n) (hs : Small a b S s) :
    active x y a b H N n s + ↑(edges n s) = 1 := by
  simpa only [indices_full hx hy,sdiff_self,Finset.bot_eq_empty,budget,sum_empty,Complex.ofReal_zero,add_zero]
    using d.active_cover hn hs

theorem Data.plateau (d : Data x y a b S H N n) (hn : 1 ≤ n)
    (hx : x ≤ tau n) (hy : y ≤ tau n) (hs : Small a b S s)
    (hc : ∀ i < 4, 23/20*tau n ≤ |radians (center i s) 0|) :
    active x y a b H N n s = 1 := by
  simpa only [edges_zero hc,Complex.ofReal_zero,add_zero] using d.full_critical hn hx hy hs

/-! ## Active mask and the split-range choices -/

theorem Data.Hpos (d : Data x y a b S H N n) : 0 < H :=
  (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^N)).mp (d.hH ▸ d.hS)

theorem Data.indices_eq (d : Data x y a b S H N n) :
    indices x y n = SplitScale.angles H y N n ∩ SplitScale.angles H x N n := by
  have hs : 1700 / √(H/2^N) ≤ tau n := d.hH ▸ d.hs
  rw [SplitScale.angles_eq d.Hpos hs,SplitScale.angles_eq d.Hpos hs]
  ext i
  simp only [indices,mem_filter,mem_inter]
  tauto

theorem Data.ordered (d : Data x y a b S H N n) (hxy : y ≤ x) :
    indices x y n = SplitScale.angles H x N n := by
  rw [indices_of_order hxy,SplitScale.angles_eq d.Hpos (show 1700 / √(H/2^N) ≤ tau n
    from d.hH ▸ d.hs)]

open MeasureTheory
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem weight_measurable (j : ℕ) : Measurable (weight j) :=
  (SectorGate.alpha_smooth j).continuous.measurable.comp
    (radians_measurable.eval.div_const (tau j))

theorem center_measurable (i : ℕ) : Measurable (center i) :=
  (Sectors.quarter_transport (-(i:ℤ))).mp.measurable

theorem budget_measurable (I : Finset ℕ) : Measurable (budget I) := by
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  exact ((weight_measurable j).comp (center_measurable i)).add
    ((weight_measurable j).comp (center_measurable i).neg)

theorem edges_measurable (n : ℕ) : Measurable (edges n) := by
  apply Finset.measurable_sum
  intro i _
  exact (SmoothPartition.edge_smooth n).continuous.measurable.comp
    (radians_measurable.eval.comp (center_measurable i))

theorem budget_integrable (hn : 1 ≤ n) (hi : I ⊆ range n) : Integrable (budget I) := by
  apply Integrable.of_bound (budget_measurable I).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (budget_nonneg I s)]
  exact budget_le hn hi s

theorem edges_integrable (hn : 1 ≤ n) : Integrable (edges n) := by
  apply Integrable.of_bound (edges_measurable n).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (edges_nonneg n s)]
  linarith only [complete hn s,budget_nonneg (range n) s]

/-- This is only a scalar budget for the omitted pieces. It is a
    pointwise completion and has no asserted spatial decay. -/
def residual (x y : ℝ) (n : ℕ) (s : Torus) : ℝ :=
  budget (range n \ indices x y n) s + edges n s

theorem residual_nonneg (x y : ℝ) (n : ℕ) (s : Torus) :
    0 ≤ residual x y n s :=
  add_nonneg (budget_nonneg _ _) (edges_nonneg _ _)

theorem residual_integrable (x y : ℝ) (hn : 1 ≤ n) : Integrable (residual x y n) :=
  (budget_integrable hn sdiff_subset).add (edges_integrable hn)

theorem Data.plus_residual (d : Data x y a b S H N n) (hn : 1 ≤ n) (hs : Small a b S s) :
    active x y a b H N n s + ↑(residual x y n s) = 1 := by
  rw [residual,Complex.ofReal_add,← add_assoc]
  exact d.active_cover hn hs

theorem Data.norm_residual (d : Data x y a b S H N n) (hn : 1 ≤ n) (s : Torus) :
    ‖active x y a b H N n s + ↑(residual x y n s)‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [Complex.norm_of_nonneg (residual_nonneg x y n s),residual,← add_assoc]
  exact d.active_bound hn s

/-! ## Reconstruction on the certified mask -/

theorem regular_integrable (h : ∀ j ∈ I, Integrable (M j)) :
    Integrable (regular I M) :=
  integrable_finsetSum _ (fun j hj => Sectors.extend_integrable (h j hj))

theorem Data.critical_integrable (d : Data x y a b S H N n) (hj : j ∈ indices x y n) :
    Integrable (critical x y a b H N j) := by
  obtain ⟨hj,hx,hy⟩ := mem_filter.mp hj
  have h := mem_range.mp hj
  exact (band_integrable (d.validFirst h hy) a b).add (swapped_integrable (d.validSecond h hx) a b)

theorem Data.active_integrable (d : Data x y a b S H N n) :
    Integrable (active x y a b H N n) :=
  regular_integrable (fun _ hj => d.critical_integrable hj)

theorem Data.critical_real (d : Data x y a b S H N n) (hj : j ∈ indices x y n) :
    Sectors.IsReal (critical x y a b H N j) := by
  obtain ⟨hj,hx,hy⟩ := mem_filter.mp hj
  have h := mem_range.mp hj
  intro s
  rw [critical,Pi.add_apply,RadialIntegral.telescope (d.validFirst h hy) d.hd d.he,
    SwapRestore.telescope (d.validSecond h hx) d.hd d.he,map_add,
    Complex.conj_ofReal,Complex.conj_ofReal]

theorem regular_restore (h : ∀ j ∈ I, Integrable (M j))
    (hr : ∀ j ∈ I, Sectors.IsReal (M j)) (q : Finset Point) (f : Arr) (z : Point) :
    ‖restore centered (regular I M) q f z‖ ≤ 32 * ∑ j ∈ I, ‖restore centered (M j) q f z‖ := by
  have eq : restore centered (regular I M) q f z =
      ∑ j ∈ I, restore centered (Sectors.extend (M j)) q f z := by
    unfold restore regular
    simp only [sum_mul]
    exact integral_finsetSum _ fun j hj =>
      BandRestore.integrable_weighted (Sectors.extend_integrable (h j hj)) q f z
  rw [eq,mul_sum]
  exact (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => Sectors.bound (h j hj) (hr j hj) q f z)

theorem Data.pair_bound (d : Data x y a b S H N n) (hj : j ∈ indices x y n)
    (q : Finset Point) (f : Arr) (z : Point) :
    ‖restore centered (critical x y a b H N j) q f z‖ ≤
      ‖restore centered (band (tau j) x y H a b N) q f z‖ +
      ‖restore centered (swappedBand (tau j) y x H a b N) q f z‖ := by
  obtain ⟨hj,hx,hy⟩ := mem_filter.mp hj
  have h := mem_range.mp hj
  have ha := BandRestore.integrable_weighted (band_integrable (d.validFirst h hy) a b) q f z
  have hb := BandRestore.integrable_weighted (swapped_integrable (d.validSecond h hx) a b) q f z
  unfold restore critical
  simp only [Pi.add_apply,add_mul]
  rw [integral_add ha hb]
  exact norm_add_le _ _

/-- Both active branches are bounded by the already chosen individual
    split-range sums. This allows either branch sum to contain more indices. -/
theorem Data.restore_active (d : Data x y a b S H N n) (q : Finset Point) (f : Arr)
    (z : Point) :
    ‖restore centered (active x y a b H N n) q f z‖ ≤ 32 *
      ((∑ j ∈ SplitScale.angles H y N n,
          ‖restore centered (band (tau j) x y H a b N) q f z‖) +
       (∑ j ∈ SplitScale.angles H x N n,
          ‖restore centered (swappedBand (tau j) y x H a b N) q f z‖)) := by
  apply (regular_restore (I := indices x y n) (M := critical x y a b H N)
    (fun j hj => d.critical_integrable hj) (fun j hj => d.critical_real hj) q f z).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum (fun j hj => d.pair_bound hj q f z)).trans
  rw [sum_add_distrib,d.indices_eq]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => norm_nonneg _))
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => norm_nonneg _))

def completed (x y a b H : ℝ) (N n : ℕ) (s : Torus) : ℂ :=
  active x y a b H N n s + ↑(residual x y n s)

theorem Data.completed_integrable (d : Data x y a b S H N n) (hn : 1 ≤ n) :
    Integrable (completed x y a b H N n) :=
  d.active_integrable.add (residual_integrable x y hn).ofReal

/-- The scalar completion is a bounded reconstruction multiplier.
    The remaining scalar contribution still requires a localization or
    cost argument before one could deduce an overall rate. -/
theorem Data.restore_completed (d : Data x y a b S H N n) (hn : 1 ≤ n)
    (q : Finset Point) (f : Arr) (z : Point) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ s : Torus, 1 ≤ 100000*S * ‖symbol (character centered s) (weights a b)‖ →
      ‖transform (character centered s) q f‖ ≤ ε) :
    ‖restore centered (completed x y a b H N n) q f z -
      (if z ∈ q then (f z : ℂ) else 0)‖ ≤ 2*ε := by
  have hp := d.hS
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply Reconstruction.plateau centered q f z (weights a b) (100000*S) ε hε
    (d.completed_integrable hn).aestronglyMeasurable (d.norm_residual hn) _ hf
  intro s hs
  apply d.plus_residual hn
  rw [Small,le_div_iff₀ (by positivity),mul_comm]
  exact hs

/-! ## End contributions and a general two-branch completion -/

theorem edge_even (n : ℕ) (u : ℝ) :
    SmoothPartition.edge n (-u) = SmoothPartition.edge n u := by
  rw [SmoothPartition.edge_ramp,SmoothPartition.edge_ramp,abs_neg]

theorem edge_far (n : ℕ) (h : π/2 ≤ |T|) : SmoothPartition.edge n T = 0 :=
  SmoothPartition.edge_zero (by linarith only [h,pi_gt_three,SmoothPartition.tau_le_one n])

/-- On a quarter-period the four scalar terms reduce to the two genuine
    endpoints. Neither orientation duplicates the end at zero. -/
theorem edges_quadrant (n : ℕ) (h₀ : 0 ≤ radians s 0) (h₁ : radians s 0 ≤ π/2) :
    edges n s = SmoothPartition.edge n (radians s 0) +
      SmoothPartition.edge n (π/2-radians s 0) := by
  let T := radians s 0
  have ha : wrap (T-π/2) = T-π/2 :=
    wrap_eq (by unfold T; constructor <;> linarith [pi_pos])
  have hb : SmoothPartition.edge n (wrap (T-π)) = 0 := by
    apply edge_far
    rcases h₀.eq_or_lt with he|he
    · rw [show T = 0 from he.symm, ← wrap_add,show 0-π+2*π = π by ring,
        wrap_eq ⟨by linarith [pi_pos],le_rfl⟩,abs_of_pos pi_pos]
      linarith [pi_pos]
    rw [wrap_eq (by unfold T; constructor <;> linarith [pi_pos])]
    exact le_trans (by unfold T; linarith) (neg_le_abs _)
  have hc : SmoothPartition.edge n (wrap (T-3*(π/2))) = 0 := by
    apply edge_far
    rw [← wrap_add,show T-3*(π/2)+2*π = T+π/2 by ring,
      wrap_eq (by unfold T; constructor <;> linarith [pi_pos])]
    exact le_trans (by unfold T; linarith) (le_abs_self _)
  unfold edges
  simp_rw [center_coord]
  norm_num [sum_range_succ]
  rw [wrap_eq (principal s 0),ha,show 2*(π/2) = π by ring,hb,hc,add_zero,add_zero,
    ← neg_sub (π/2) T,edge_even]

/-- Once a family realizes both real patches at each scale, the only
    missing multiplier on the small-symbol set is the scalar edge. -/
theorem Data.profiles {u v : ℕ → ℂ} (d : Data x y a b S H N n) (hn : 1 ≤ n)
    (hu : ∀ j < n, u j = 0 ∨ ‖u j‖ = 3) (hv : ∀ j < n, v j = 0 ∨ ‖v j‖ = 3)
    (hm : ∀ j < n, ∀ s, four (M j) s = ↑(weight j s * MatchedRoot.twoBranches (tau j) x y
      (radians s 0) (radians s 1) (radians s 2) S H N (u j) (v j))) :
    (∀ s, ‖regular (range n) M s‖ + edges n s ≤ 1) ∧
    (∀ s, Small a b S s → regular (range n) M s + ↑(edges n s) = 1) := by
  have h (j : ℕ) (hj : j ∈ range n) : Fits a b S j (M j) :=
    d.fits (mem_range.mp hj) (hu _ (mem_range.mp hj)) (hv _ (mem_range.mp hj))
      (hm _ (mem_range.mp hj))
  constructor
  · intro s
    exact (add_le_add_left (regular_bound h s) _).trans (complete hn s).le
  · intro s hs
    rw [regular_eq h hs,← Complex.ofReal_add,complete hn,Complex.ofReal_one]

end SectorCover
