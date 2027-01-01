import SectorCover
import SectorCost
import NoncriticalTorus

/-!
The two orientations have separate angular cutoffs. This file assembles
the active shells from the frozen cube multipliers together with the
complementary sheared profiles over the other scales.
-/
noncomputable section
namespace SectorBridge
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Real Finset Reconstruction Localization RadialIntegral SwapRestore SectorCover
open AngularCount (tau)
open ParityPatch (principal)
open Centered (angle)

variable {x y S H a b : ℝ} {N n j : ℕ}

def coord (x y : ℝ) (j : ℕ) : Noncritical.Param := (x,y,tau j/y)

def shear (x y S : ℝ) (j : ℕ) := NoncriticalTorus.mult (coord x y j) S

def first (x y a b S H : ℝ) (N j : ℕ) : Torus → ℂ :=
  if y ≤ tau j then band (tau j) x y H a b N else shear x y S j

def second (x y a b S H : ℝ) (N j : ℕ) : Torus → ℂ :=
  if x ≤ tau j then swappedBand (tau j) y x H a b N else shear y x S j ∘ swap

def paired (x y a b S H : ℝ) (N j : ℕ) : Torus → ℂ :=
  first x y a b S H N j + second x y a b S H N j

def short (y : ℝ) (n : ℕ) := (range n).filter (fun j => tau j < y)

def remainder (x y S : ℝ) (n : ℕ) (s : Torus) : ℂ :=
  (∑ j ∈ short y n, Sectors.extend (shear x y S j) s) +
    ∑ j ∈ short x n, Sectors.extend (shear y x S j ∘ swap) s

omit side in
/-- Recombining the two independent angular thresholds preserves all
the mixed scales, including a critical shell opposite a sheared sheet. -/
theorem regroup (d : Data x y a b S H N n) (s : Torus) :
    regular (range n) (paired x y a b S H N) s =
      ((∑ j ∈ SplitScale.angles H y N n, Sectors.extend (band (tau j) x y H a b N) s) +
       (∑ j ∈ SplitScale.angles H x N n, Sectors.extend (swappedBand (tau j) y x H a b N) s)) +
      remainder x y S n s := by
  have hs : 1700 / √(H/2^N) ≤ tau n := d.hH ▸ d.hs
  rw [SplitScale.angles_eq d.Hpos hs,SplitScale.angles_eq d.Hpos hs]
  simp only [regular,remainder,short,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [paired,extend_add]
  by_cases hy : y ≤ tau j <;> by_cases hx : x ≤ tau j <;>
    simp [first,second,hx,hy,← not_le]
  exact add_comm _ _

open Canonical (tile selected)

variable {m i : ℕ} {q : Point} {J A : ℕ → ℕ}

theorem flip (hq : q ∈ selected m i) :
    (tile true m i q).x = (tile false m i q).y ∧
    (tile true m i q).y = (tile false m i q).x := by
  obtain ⟨_,ha,hab,hb⟩ := mem_filter.mp hq
  have hp : 0 < Canonical.b m i q := by linarith
  have ht : Canonical.b m i q < 1 := by linarith
  exact ⟨RateCoords.l_swap _ hp ht, RateCoords.u_swap _ hp ht⟩

def scale (m : ℕ) (J : ℕ → ℕ) (i : ℕ) := SplitScale.H m i/2^(J i)

def omitted (m : ℕ) (J A : ℕ → ℕ) (i : ℕ) (q : Point) :=
  remainder (tile false m i q).x (tile false m i q).y (scale m J i) (A i)

def full (m : ℕ) (J A : ℕ → ℕ) (i : ℕ) (q : Point) :=
  regular (range (A i))
    (paired (tile false m i q).x (tile false m i q).y
      (Canonical.a m i q) (Canonical.b m i q) (scale m J i) (SplitScale.H m i) (J i))

theorem data (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i)) :
    Data (tile false m i q).x (tile false m i q).y
      (Canonical.a m i q) (Canonical.b m i q) (scale m J i) (SplitScale.H m i) (J i) (A i) := by
  obtain ⟨hx,hy,hd,he⟩ := Canonical.rates (sw:=false) hq
  exact ⟨hx,hy,hd,he,hS,hs,rfl⟩

theorem full_eq (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i)) (s : Torus) :
    full m J A i q s = SectorCost.criticalPart m J A i q s + omitted m J A i q s := by
  rw [full,regroup (data hq hS hs)]
  apply congrArg (· + omitted m J A i q s)
  unfold SectorCost.criticalPart
  change _ = SectorCost.branch false m J A i q s + (∑ j ∈ SplitScale.angles (SplitScale.H m i) (tile true m i q).y (J i) (A i),
    Sectors.extend (swappedBand (tau j) (tile true m i q).x (tile true m i q).y (SplitScale.H m i)
      (Canonical.a m i q) (Canonical.b m i q) (J i)) s)
  rw [(flip hq).1,(flip hq).2]
  rfl

omit side in
theorem scaleAt (d : Data x y a b S H N n) (hj : j < n) :
    MatchedRoot.Scale (tau j) S := by
  unfold MatchedRoot.Scale
  linarith only [d.scale hj]

omit side in
theorem positive (j : ℕ) : 0 < tau j := by
  unfold tau
  positivity

omit side in
theorem first_eq (d : Data x y a b S H N n) (hj : j < n) (s : Torus) :
    four (first x y a b S H N j) s =
      ↑(weight j s * MatchedRoot.patch x y (sin (radians s 0)) (cos (radians s 0))
        (radians s 1) (radians s 2) (Noncritical.branch x y (radians s 0) (tau j) S H N)) := by
  have hw (k : Fin 3) : |radians s k| ≤ 3*π/2 := by linarith only [principal_abs s k,pi_pos]
  have he : angle (radians s 0) (radians s 1) (radians s 2) = s := radian_radians s
  rw [weight_eq,first]
  split
  next hy =>
    have h := ParityPatch.first (d.validFirst hj hy) d.hd d.he (principal s 0) (hw 1) (hw 2)
    rw [he] at h
    rw [Noncritical.branch,ite_eq_left hy]
    exact h
  next hy =>
    have h := NoncriticalTorus.first (H:=H) (N:=N) d.hx d.hy (positive j) (lt_of_not_ge hy)
      d.hS (scaleAt d hj) (principal s 0) (hw 1) (hw 2)
    rw [he] at h
    exact h

omit side in
theorem second_eq (d : Data x y a b S H N n) (hj : j < n) (s : Torus) :
    four (second x y a b S H N j) s =
      ↑(weight j s * MatchedRoot.patch y x (sin (radians s 0)) (cos (radians s 0))
        (radians s 2-π/2) (radians s 1-π/2)
        (Noncritical.branch y x (radians s 0) (tau j) S H N)) := by
  have hw (k : Fin 3) : |radians s k-π/2| ≤ 3*π/2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (principal_abs s k)
    rw [abs_le]
    constructor <;> linarith only [hl,hr,pi_pos]
  have he : angle (radians s 0) (radians s 1) (radians s 2) = s := radian_radians s
  rw [weight_eq,second]
  split
  next hx =>
    have h := ParityPatch.second (d.validSecond hj hx) d.hd d.he (principal s 0)
      (principal_abs s 1) (principal_abs s 2)
    rw [he] at h
    rw [Noncritical.branch,ite_eq_left hx]
    exact h
  next hx =>
    have h := NoncriticalTorus.first (H:=H) (N:=N) d.hy d.hx (positive j) (lt_of_not_ge hx)
      d.hS (scaleAt d hj) (principal s 0) (hw 2) (hw 1)
    rw [← ParityPatch.four_swap,he] at h
    exact h

omit side in
theorem paired_eq (d : Data x y a b S H N n) (hj : j < n) (s : Torus) :
    four (paired x y a b S H N j) s =
      ↑(weight j s * Noncritical.both x y (radians s 0) (radians s 1) (radians s 2)
        (tau j) S H N) := by
  rw [paired,four_add,first_eq d hj,second_eq d hj,Noncritical.both,mul_add,Complex.ofReal_add]

omit side in
theorem patch_bounds (d : Data x y a b S H N n) (hj : j < n) (s : Torus) :
    (‖four (first x y a b S H N j) s‖ + ‖four (second x y a b S H N j) s‖ ≤ weight j s) ∧
    (Small a b S s → four (paired x y a b S H N j) s = ↑(weight j s)) := by
  rw [first_eq d hj,second_eq d hj,paired_eq d hj]
  by_cases hz : weight j s = 0
  · simp [hz]
  have h := MatchedRoot.angularRegular (T:=radians s 0) (j:=j) d.hx d.hy (SectorGate.alpha_ne hz)
  have hu := SectorGate.alpha_range (b:=j) (θ:=radians s 0/tau j) hz
  have hθ : radians s 0/tau j ∈ Parameters.window :=
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hf := Noncritical.branchTest h hθ d.hS (scaleAt d hj) d.hH
  have hg := Noncritical.branchTest h.swap hθ d.hS (scaleAt d hj) d.hH
  constructor
  · have ha : 0 ≤ weight j s := (SectorGate.alpha_bounds _ _).1
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
    rcases MatchedRoot.disjoint h hf hg (radians s 1) (radians s 2) with h₁|h₂
    · rw [h₁,abs_zero,mul_zero,zero_add]
      exact mul_le_of_le_one_right ha (hg.patchBound h.t1 (Noncritical.branchBound S) _ _)
    · rw [h₂,abs_zero,mul_zero,add_zero]
      exact mul_le_of_le_one_right ha (hf.patchBound h.t1 (Noncritical.branchBound S) _ _)
  · intro hs
    rw [Noncritical.both,MatchedRoot.plateau h d.hd d.he d.hS (scaleAt d hj) hs.pulled
      (principal_abs s 1) (principal_abs s 2) hf hg,mul_one]

omit side in
theorem fits (d : Data x y a b S H N n) (hj : j < n) :
    Fits a b S j (paired x y a b S H N j) := by
  refine ⟨fun s => ?_,fun s => (patch_bounds d hj s).2⟩
  rw [paired,four_add]
  exact (norm_add_le _ _).trans (patch_bounds d hj s).1

theorem plateau (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i)) (hn : 1 ≤ A i)
    {s : Torus} (hz : Small (Canonical.a m i q) (Canonical.b m i q) (scale m J i) s) :
    SectorCost.criticalPart m J A i q s + omitted m J A i q s + ↑(edges (A i) s) = 1 := by
  rw [← full_eq hq hS hs,full,regular_eq
    (fun _ hj => fits (data hq hS hs) (mem_range.mp hj)) hz,
    ← Complex.ofReal_add,complete hn,Complex.ofReal_one]

omit side in
theorem sector_bounds (d : Data x y a b S H N n) (hj : j < n) (s : Torus) :
    ‖Sectors.extend (first x y a b S H N j) s‖ +
    ‖Sectors.extend (second x y a b S H N j) s‖ ≤ total j s := by
  unfold Sectors.extend
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  rw [add_add_add_comm]
  exact add_le_add (patch_bounds d hj (center i s)).1 (patch_bounds d hj (-(center i s))).1

omit side in
theorem split_bound (d : Data x y a b S H N n)
    (u : ℝ) (L R : ℕ → Torus → ℂ) (s : Torus) :
    ‖∑ j ∈ SplitScale.angles H u N n, Sectors.extend (L j) s‖ +
    ‖∑ j ∈ short u n, Sectors.extend (R j) s‖ ≤
      ∑ j ∈ range n, ‖Sectors.extend (if u ≤ tau j then L j else R j) s‖ := by
  have hs : 1700 / √(H/2^N) ≤ tau n := d.hH ▸ d.hs
  rw [SplitScale.angles_eq d.Hpos hs,short]
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hu : u ≤ tau j <;> simp [← not_le,hu]

omit side in
theorem separate (d : Data x y a b S H N n) (hn : 1 ≤ n) (s : Torus) :
    ‖∑ j ∈ SplitScale.angles H y N n, Sectors.extend (band (tau j) x y H a b N) s‖ +
    ‖∑ j ∈ SplitScale.angles H x N n, Sectors.extend (swappedBand (tau j) y x H a b N) s‖ +
    ‖∑ j ∈ short y n, Sectors.extend (shear x y S j) s‖ +
    ‖∑ j ∈ short x n, Sectors.extend (shear y x S j ∘ swap) s‖ +
    edges n s ≤ 1 := by
  rw [← complete hn s,add_assoc _ _ (‖∑ j ∈ short x n, Sectors.extend (shear y x S j ∘ swap) s‖),
    add_add_add_comm _ (‖∑ j ∈ SplitScale.angles H x N n,
      Sectors.extend (swappedBand (tau j) y x H a b N) s‖)]
  apply add_le_add_left
  apply (add_le_add (split_bound d y (fun j => band (tau j) x y H a b N) (shear x y S) s)
    (split_bound d x (fun j => swappedBand (tau j) y x H a b N) (fun j => shear y x S j ∘ swap) s)).trans
  rw [← sum_add_distrib]
  exact sum_le_sum fun j hj => sector_bounds d (mem_range.mp hj) s

theorem second_branch (hq : q ∈ selected m i) (J A : ℕ → ℕ) (s : Torus) :
    SectorCost.branch true m J A i q s =
      ∑ j ∈ SplitScale.angles (SplitScale.H m i) (tile false m i q).x (J i) (A i),
        Sectors.extend (swappedBand (tau j) (tile false m i q).y (tile false m i q).x
          (SplitScale.H m i) (Canonical.a m i q) (Canonical.b m i q) (J i)) s := by
  rw [← (flip hq).1,← (flip hq).2]
  rfl

/-- Each orientation can be charged separately, with no cancellation
needed between the critical and noncritical frequency sums. -/
theorem norm_bound (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i)) (hn : 1 ≤ A i)
    (s : Torus) :
    ‖SectorCost.criticalPart m J A i q s‖ + ‖omitted m J A i q s‖ + edges (A i) s ≤ 1 := by
  rw [SectorCost.criticalPart,second_branch hq,omitted,remainder]
  apply (add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _)) le_rfl).trans
  rw [← add_assoc]
  exact separate (data hq hS hs) hn s

open MeasureTheory WindowCost IntegerCounts Charges Realize Comparison
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

omit side in
theorem shear_legal (hx : x ∈ Set.Icc 0 (9/10)) (hy : y ∈ Set.Icc 0 (9/10))
    (hp : 0 < S) (hs : 1700 / √S ≤ tau n) (hj : j ∈ short y n) :
    Integrable (shear x y S j) ∧ Sectors.IsReal (shear x y S j) := by
  obtain ⟨hj,hq⟩ := mem_filter.mp hj
  obtain ⟨he,ht⟩ := Noncritical.encode hx hy (positive j) hq.le
  have hτ := ht.symm ▸ positive j
  have hu : MatchedRoot.Scale (tau j) S := by
    unfold MatchedRoot.Scale
    linarith only [MatchedRoot.scaleAt hp hs (mem_range.mp hj).le]
  exact ⟨NoncriticalTorus.integrable he hτ hp (by unfold coord; rwa [ht]),NoncriticalTorus.multReal he hτ hp⟩

def sheet (sw : Bool) (m : ℕ) (J : ℕ → ℕ) (i : ℕ) (q : Point) (j : ℕ) :=
  let f := shear (tile sw m i q).x (tile sw m i q).y (scale m J i) j
  if sw then f ∘ swap else f

def scales (sw : Bool) (m : ℕ) (A : ℕ → ℕ) (i : ℕ) (q : Point) :=
  short (tile sw m i q).y (A i)

def branch (sw : Bool) (m : ℕ) (J A : ℕ → ℕ) (i : ℕ) (q : Point) :=
  regular (scales sw m A i q) (sheet sw m J i q)

theorem omitted_eq (hq : q ∈ selected m i) (J A : ℕ → ℕ) (s : Torus) :
    omitted m J A i q s = branch false m J A i q s + branch true m J A i q s := by
  unfold branch regular scales sheet
  rw [(flip hq).1,(flip hq).2]
  rfl

variable {sw : Bool}

theorem legal (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i))
    (hj : j ∈ scales sw m A i q) :
    Integrable (sheet sw m J i q j) ∧ Sectors.IsReal (sheet sw m J i q j) := by
  obtain ⟨hx,hy,_⟩ := Canonical.rates (sw:=sw) hq
  obtain ⟨hi,hr⟩ := shear_legal hx hy hS hs hj
  cases sw
  · exact ⟨hi,hr⟩
  · have h := swap_transport.mp.integrable_comp_of_integrable hi
    have hr' := hr.comp swap
    exact ⟨h,hr'⟩

theorem branch_integrable (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i)) (sw : Bool) :
    Integrable (branch sw m J A i q) :=
  regular_integrable fun _ hj => (legal hq hS hs hj).1

theorem integrable (hq : q ∈ selected m i)
    (hS : 0 < scale m J i) (hs : 1700 / √(scale m J i) ≤ tau (A i)) :
    Integrable (omitted m J A i q) := by
  rw [show omitted m J A i q = branch false m J A i q + branch true m J A i q from
    funext (omitted_eq hq J A)]
  exact (branch_integrable hq hS hs false).add (branch_integrable hq hS hs true)

end SectorBridge
