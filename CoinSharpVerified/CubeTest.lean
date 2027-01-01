import SectorCost

noncomputable section
namespace CubeTest
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction MeasureTheory
open SplitScale Canonical Realize Comparison WindowCost

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {N n D i : ℕ} {q : Point} {P : Pair D} {tree : Tape.Tree} {M : Torus → ℂ} {B : ℝ}

def patches (N i : ℕ) (q : Point) := (WindowCost.box N i q).image embed

def source (N n i : ℕ) (q : Point) (P : Pair D) :=
  ∑ z ∈ output (patches N i q) (m N i) n,
    |mask (m N i) n (patches N i q) z * U N P z|

theorem source_nn (N n i : ℕ) (q : Point) (P : Pair D) :
    0 ≤ source N n i q P := sum_nonneg fun _ _ => abs_nonneg _

theorem regularLeft (hl : Side.long = false) (hq : q ∈ selected N i) :
    AlignedCube.Anchored N (m N i) (H N i) (tile false N i q) (anchor N i q) :=
  AlignedCube.ofFiber (fun _ hu => (mem_cellsAt hu).1) (fun _ hu => leftBand hl hu)
    (mem_filter.mp hq).1 _ _

theorem regularRight (hr : Side.long = true) (hq : q ∈ selected N i) :
    LongFirstArcs.Anchored N (m N i) (H N i) (tile false N i q) (anchor N i q) :=
  LongFirstArcs.ofFiber (fun _ hu => (mem_cellsAt hu).1) (fun _ hu => rightBand hr hu)
    (mem_filter.mp hq).1 _ _

structure Geometry (N i : ℕ) (c : Tile) : Prop where
  ha : c.a ∈ Set.Icc 0 1
  hb : c.b ∈ Set.Icc 0 1
  terminal : ∀ {n v}, AlignedCube.Scale (m N i) n (H N i) →
    v ∈ c.cells → RateBand.Terminal N c.K c.F (H N i) c.a c.b v
  aligned : ∀ {n z}, AlignedCube.Scale (m N i) n (H N i) →
    z ∈ input (patch c) (m N i) n → Aligned N c.a c.b (m N i) (AlignedCube.L n) z

theorem regular (hq : q ∈ selected N i) : Geometry N i (tile false N i q) := by
  cases h : Side.long with
  | false =>
    have hw := regularLeft h hq
    exact ⟨hw.ha,hw.hb,fun hs hv => hw.terminal hs hv,fun hs hz => hw.aligned hs hz⟩
  | true =>
    have hw := regularRight h hq
    exact ⟨hw.ha,hw.hb,fun hs hv => hw.terminal hs hv,fun hs hz => hw.aligned hs hz⟩

theorem test (hM : Integrable M)
    (hk : ∀ z : Point, ∑ u ∈ WindowCost.box N i q,
      fraction tree N u * ‖kernel centered M (embed u-z)‖ ≤ B) :
    WindowCost.mass N n i q P tree M ≤ B * source N n i q P := by
  let s := patches N i q
  let g := fun z => mask (m N i) n s z * U N P z
  let t := output s (m N i) n
  calc
    _ ≤ ∑ u ∈ WindowCost.box N i q, ∑ z ∈ t,
      fraction tree N u * ‖kernel centered M (embed u-z)‖ * |g z| := by
      apply sum_le_sum
      intro u _
      unfold evaluate
      rw [convolution _ _ _ _ hM]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (fractionNonneg _ _ _)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
      exact le_rfl
    _ ≤ _ := by
      rw [sum_comm,source,mul_sum]
      apply sum_le_sum
      intro z _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hk z) (abs_nonneg _)

theorem extended (hM : Integrable M) (hr : Sectors.IsReal M)
    (hk : ∀ z : Point, ∑ u ∈ WindowCost.box N i q,
      fraction tree N u * ‖kernel centered M (embed u-z)‖ ≤ B) :
    WindowCost.mass N n i q P tree (Sectors.extend M) ≤ 32 * B * source N n i q P := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (test hM hk) (by norm_num : (0:ℝ) ≤ 32))
  unfold WindowCost.mass
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm (32:ℝ)]
  exact mul_le_mul_of_nonneg_left (Sectors.bound hM hr _ _ _) (fractionNonneg _ _ _)

def coeff (n : ℕ) := (2*((7*n:ℕ):ℝ)+1)^3 *
  (SourceMass.coefficient n (AlignedCube.L n) * 5324)

omit side in
theorem coeff_nn (n : ℕ) : 0 ≤ coeff n := by
  have hc := SourceMass.coeff_nonneg n (AlignedCube.L_nonneg n)
  unfold coeff
  positivity

theorem budget (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N P) :
    (∑ q ∈ selected N i, source N n i q P) ≤ coeff n * H N i ^ 2 := by
  have hs := (valid hn hi).1
  have hw := hs.width
  have hh := zero_lt_one.trans_le hw.H1
  have hc := SourceMass.coeff_nonneg n hw.L0
  let F := fun q z => |mask (m N i) n (patches N i q) z * U N P z|
  let A := selected N i
  let S := patches N i
  have key : ∀ q ∈ A, ∀ z ∈ S q, CubeKey.key (m N i) z = q :=
    fun q _ => AlignedCube.patch_key (N:=N) (m N i) (cellsAt N i) q (anchor N i q) 0 0
  by_cases hl : Side.long = false
  swap
  · apply LongFirstBudget.budget hs hp key
    exact fun q hq => ⟨_,_,regularRight (Bool.eq_true_of_not_eq_false hl) hq,rfl⟩
  unfold coeff
  rw [mul_assoc _ (_ * 5324),mul_assoc _ 5324]
  apply CubeKey.sum_output_le hw.m0 n key F
  intro d _
  let Z := CubeKey.sources (m N i) A (fun q => output (S q) (m N i) n) d
  have hspan (z) (hz : z ∈ Z) : 0 ≤ z.1 ∧ (z.1:ℝ)+1 ≤ 4*H N i ^ 2 := by
    obtain ⟨hq,hz'⟩ := CubeKey.mem_sources.mp hz
    exact (regularLeft hl hq).range hs hz'
  have hr : 0 ≤ 4*H N i ^ 2-1 := by nlinarith [hw.H1]
  have he := SourceMass.total (s:=Z) hp ⌊4*H N i ^ 2-1⌋₊
    (by linarith [Nat.floor_le hr] : _ ≤ 4*H N i ^ 2) (by
      intro z hz
      obtain ⟨hz0,hz1⟩ := hspan z hz
      have hz2 : (z.1.toNat:ℝ) ≤ 4*H N i ^ 2-1 := by
        rw [←Int.cast_natCast,Int.toNat_of_nonneg hz0]
        linarith
      exact ⟨hz0,(Int.toNat_of_nonneg hz0).symm.le.trans (by exact_mod_cast Nat.le_floor hz2)⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left he hc)
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨hq,hz'⟩ := CubeKey.mem_sources.mp hz
  have h := regular hq
  have hb := SourceMass.power_bound P hw.m0 hh hw.width hw.L0 h.ha h.hb
    (by decide : 0 ≤ 5) hn hz' (fun _ hy => h.aligned hs hy)
  rw [pow_zero,one_mul] at hb
  exact hb

end CubeTest
