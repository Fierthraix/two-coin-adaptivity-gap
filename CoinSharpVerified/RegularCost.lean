import CubeTest
import ShortCost
import SectorBridge

noncomputable section
namespace RegularCost
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction MeasureTheory
open SplitScale Canonical Realize Comparison WindowCost SectorCover

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {N n D i j : ℕ} {q : Point} {P : Pair D} {tree : Tape.Tree}
  {x y S : ℝ} {sw : Bool} {J A : ℕ → ℕ}

def terms (x y S : ℝ) (r : ℕ) (sw : Bool) (w : Torus) :=
  ∑ j ∈ SectorBridge.short y r,
    Sectors.extend (ShortCost.mult (SectorBridge.coord x y j) S sw) w

theorem frame (d : Data x y (a N i q) (RateBand.bias sw (b N i q)) S (H N i) (J i) (A i))
    (hq : q ∈ selected N i) (hj : j ∈ SectorBridge.short y (A i)) :
    let p := SectorBridge.coord x y j
    ShortArc.Frame p S (H N i) (a N i q) (b N i q) sw ∧
      MatchedRoot.Scale (Noncritical.τ p) S := by
  obtain ⟨hj,hy⟩ := mem_filter.mp hj
  have hr := d.scale (mem_range.mp hj)
  have ht := SmoothPartition.tau_pos j
  obtain ⟨hp,he⟩ := Noncritical.encode d.hx d.hy ht hy.le
  have hu := CubeTest.regular hq
  rw [←he] at ht hr
  have hh : 0 < H N i := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^(J i))).mp
    (d.hH ▸ d.hS)
  change 2880000 ≤ S * Noncritical.τ (SectorBridge.coord x y j)^2 at hr
  exact ⟨⟨hp,ht,d.hS,by rw [d.hH]; exact div_le_self hh.le (one_le_pow₀ (by norm_num)),
    by linarith,hu.ha,hu.hb,d.hd,d.he⟩,by unfold MatchedRoot.Scale; linarith⟩

theorem sumCost :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n i D : ℕ} {P : Pair D} {J A : ℕ → ℕ} {q : Point}
      {x y S : ℝ} {sw : Bool}, 5 ≤ n → i < (large N n).card → q ∈ selected N i →
      Data x y (a N i q) (RateBand.bias sw (b N i q)) S (H N i) (J i) (A i) →
      Integrable (terms x y S (A i) sw) ∧ ∀ tree,
        WindowCost.mass N n i q P tree (terms x y S (A i) sw) ≤
          (A i:ℝ) * (C * (H N i/S)^2 / S^((1:ℝ)/3)) * CubeTest.source N n i q P := by
  obtain ⟨C,hC,h⟩ := ShortCost.source
  refine ⟨32*C,by positivity,?_⟩
  intro N n i D P J A q x y S sw hn hi hq d
  have hs := (valid hn hi).1
  have ha := CubeTest.regular hq
  have hc : LocalMass.Cube N (tile false N i q).K (tile false N i q).F 2
      (H N i) (a N i q) (b N i q) (box N i q) :=
    RateBand.cube hs.one (fun _ hu => ha.terminal hs hu)
  let F := fun j => Sectors.extend (ShortCost.mult (SectorBridge.coord x y j) S sw)
  have hint (j) (hj : j ∈ SectorBridge.short y (A i)) : Integrable (F j) := by
    obtain ⟨h₁,h₂⟩ := frame d hq hj
    exact Sectors.extend_integrable (ShortCost.int h₁ h₂)
  refine ⟨integrable_finsetSum _ hint,?_⟩
  intro tree
  apply (mass_sum (F:=F) hint).trans
  let R := (32*C*(H N i/S)^2/S^((1:ℝ)/3)) * CubeTest.source N n i q P
  have hr : 0 ≤ R := by
    have := d.hS
    have := CubeTest.source_nn N n i q P
    unfold R; positivity
  apply (sum_le_sum (g:=fun _ => R) ?_).trans
  · rw [sum_const,nsmul_eq_mul,mul_assoc (A i:ℝ)]
    have hj := card_filter_le (range (A i)) (fun j => AngularCount.tau j < y)
    rw [card_range] at hj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hr
  intro j hj
  obtain ⟨h₁,h₂⟩ := frame d hq hj
  apply (CubeTest.extended (ShortCost.int h₁ h₂) (ShortCost.real h₁) (h h₁ h₂ hc tree)).trans
  exact le_of_eq (by unfold R; ring)


def loss (N i : ℕ) (J A : ℕ → ℕ) :=
  (A i:ℝ) * (H N i / SectorBridge.scale N J i)^2 /
    (SectorBridge.scale N J i)^((1:ℝ)/3)

theorem cube :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n i D : ℕ} {P : Pair D} {J A : ℕ → ℕ} {q : Point},
      5 ≤ n → i < (large N n).card → q ∈ selected N i →
      0 < SectorBridge.scale N J i →
      1700/√(SectorBridge.scale N J i) ≤ AngularCount.tau (A i) →
      ∀ tree, WindowCost.mass N n i q P tree (SectorBridge.omitted N J A i q) ≤
        C * loss N i J A * CubeTest.source N n i q P := by
  obtain ⟨C,hC,h⟩ := sumCost
  refine ⟨2*C,by positivity,?_⟩
  intro N n i D P J A q hn hi hq hp hs tree
  have d := SectorBridge.data hq hp hs
  have d' : Data (tile false N i q).y (tile false N i q).x
      (a N i q) (RateBand.bias true (b N i q)) (SectorBridge.scale N J i) (H N i) (J i) (A i) := by
    refine ⟨d.hy,d.hx,?_,?_,hp,hs,rfl⟩
    · rw [show 1-a N i q-RateBand.bias true (b N i q) = b N i q - a N i q by
        simp [RateBand.bias],d.he,CriticalGeometry.E,CriticalGeometry.D,mul_comm ((tile false N i q).y^2)]
    · rw [show RateBand.bias true (b N i q)-a N i q = 1-a N i q - b N i q by
        simp [RateBand.bias]; ring,d.hd,CriticalGeometry.E,CriticalGeometry.D,mul_comm ((tile false N i q).y^2)]
  obtain ⟨hf,h₁⟩ := h (P:=P) (sw:=false) (J:=J) (A:=A) hn hi hq d
  obtain ⟨hg,h₂⟩ := h (P:=P) (sw:=true) (J:=J) (A:=A) hn hi hq d'
  apply le_trans (mass_add hf hg)
  exact (add_le_add (h₁ tree) (h₂ tree)).trans (le_of_eq (by unfold loss; ring))

/-- Costs of all remaining regular arcs, including both branches, at one
split range. Only the scale choices and fixed localization order enter. -/
theorem rowSum (n : ℕ) (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N i D : ℕ} {P : Pair D} {J A : ℕ → ℕ}, eligible N P →
      i < (large N n).card → 0 < SectorBridge.scale N J i →
      1700/√(SectorBridge.scale N J i) ≤ AngularCount.tau (A i) →
      ∀ tree, (∑ q ∈ selected N i, WindowCost.mass N n i q P tree
        (SectorBridge.omitted N J A i q)) ≤ C * (H N i ^ 2 * loss N i J A) := by
  obtain ⟨C,hC,h⟩ := cube
  have hc := CubeTest.coeff_nn n
  refine ⟨C*(CubeTest.coeff n+1),by positivity,?_⟩
  intro N i D P J A he hi hp hs tree
  have hl : 0 ≤ loss N i J A := by unfold loss; positivity
  apply (sum_le_sum (fun q hq => h (P:=P) (J:=J) (A:=A) hn hi hq hp hs tree)).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (CubeTest.budget hn hi he) (by positivity :
    0 ≤ C * loss N i J A)).trans
  rw [show C * loss N i J A * (CubeTest.coeff n * H N i ^ 2) =
    C*CubeTest.coeff n * (H N i ^ 2 * loss N i J A) by ring]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end RegularCost
