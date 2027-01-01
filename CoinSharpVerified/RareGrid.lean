import CubeTest
import RareRoot

/-! Small-rate cubes with one fixed convention for the shorter tape.
Both length orders use the same rate coordinates and the same tests. -/
noncomputable section
namespace RareGrid
open Localization IntegerCounts Charges Oscillatory Finset Reconstruction MeasureTheory
open Realize Comparison
open SplitScale (H m large Side length)
open RateCoords (l u odds)
open CriticalGeometry (D E)

section
variable {a b x y : ℝ}

private theorem odds_eq (ha : 0 < a) (ha' : a < 1) :
    a * odds a ^ 2 = 1-a := by
  rw [odds, Real.sq_sqrt (div_nonneg (by linarith) ha.le),mul_div_cancel₀ _ ha.ne']

private theorem odds_ge (ha : 0 < a) (ha' : a ≤ 1/2) : 1 ≤ odds a := by
  unfold odds
  exact Real.one_le_sqrt.mpr ((le_div_iff₀ ha).mpr (by linarith))

private theorem odds_antitone (ha : 0 < a) (hab : a ≤ b) : odds b ≤ odds a :=
  Real.sqrt_le_sqrt ((div_le_div_iff₀ (ha.trans_le hab) ha).mpr (by linarith))

private theorem rare_order (ha₀ : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    0 ≤ u a b ∧ u a b ≤ l a b ∧ l a b < 1 := by
  have hb₀ := ha₀.trans_le hab
  have hxy := odds_antitone ha₀ hab
  have hy := odds_ge hb₀ hb
  have hx := hy.trans hxy
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := zero_lt_one.trans_le hy
  unfold l u
  refine ⟨div_nonneg (sub_nonneg.mpr hxy) (by positivity),?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n:=2)) hx₀.le
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

private theorem relations (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    (1-2*a)*(1+l a b*u a b) = l a b+u a b ∧
    (1-2*b)*(1-l a b*u a b) = l a b-u a b := by
  have hb₀ := ha.trans_le hab
  have hx := zero_lt_one.trans_le (odds_ge ha (hab.trans hb))
  have hy := zero_lt_one.trans_le (odds_ge hb₀ hb)
  have he := odds_eq ha (by linarith)
  have hf := odds_eq hb₀ (by linarith)
  unfold l u
  constructor
  · field_simp
    linear_combination -4 * odds b * he
  · field_simp
    linear_combination -4 * odds a * hf

private theorem recover (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) (hx' : x < 1)
    (h : (1-2*a)*(1+x*y) = x+y ∧ (1-2*b)*(1-x*y) = x-y) :
    1-a-b = D x y ∧ b-a = E x y := by
  have hd : 0 < 1-x^2*y^2 := by
    have hxy := (mul_le_of_le_one_right hx (hyx.trans hx'.le)).trans_lt hx'
    have hm := mul_pos (sub_pos.mpr hxy) (show 0 < 1+x*y by positivity)
    linarith only [hm]
  unfold D E
  constructor
  · rw [eq_div_iff hd.ne']
    linear_combination ((1-x*y)/2) * h.1 + ((1+x*y)/2) * h.2
  · rw [eq_div_iff hd.ne']
    linear_combination ((1-x*y)/2) * h.1 - ((1+x*y)/2) * h.2

theorem spec (ha : 0 < a) (ha' : a ≤ 1/20) (hab : a ≤ b) (hb : b ≤ 1/2) :
    RareRoot.Rates a b (l a b) (u a b) := by
  obtain ⟨hu,hu',hl⟩ := rare_order ha hab hb
  obtain ⟨hd,he⟩ := recover (hu.trans hu') hu hu' hl (relations ha hab hb)
  exact ⟨ha,ha',hab,hb,hu,hu',hl,hd,he⟩

end

def oriented (N : ℕ) (z : Cell) : Prop :=
  0 < TapeSymmetry.firstRate z ∧ TapeSymmetry.firstRate z ≤ 1/20 ∧
  TapeSymmetry.firstRate z ≤ TapeSymmetry.secondRate N z ∧
  TapeSymmetry.secondRate N z ≤ 1/2 ∧ (N:ℝ)^((-1:ℝ)/7) ≤ TapeSymmetry.firstRate z

set_option linter.concreteInstances false
variable [side : SplitScale.Side]
variable {N n i j D : ℕ} {q : Point} {P : Pair D} {tree : Tape.Tree} {M G : Torus → ℂ} {B : ℝ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def goodCell (N i : ℕ) (u : Cell) : Prop :=
  u.1 ≤ N ∧ H N i ^ 2 ≤ (u.1:ℝ) ∧ H N i ^ 2 ≤ ((N-u.1:ℕ):ℝ) ∧
    (SplitScale.length N u:ℝ) < 2*H N i^2 ∧ oriented N u

open scoped Classical in
def cellsAt (N i : ℕ) := (cells N).filter (goodCell N i)

open scoped Classical in
theorem cellsAt_iff {u : Cell} :
    u ∈ cellsAt N i ↔ u ∈ cells N ∧ goodCell N i u := mem_filter

theorem mem_cellsAt {u : Cell} (hu : u ∈ cellsAt N i) : u ∈ cells N ∧ goodCell N i u :=
  cellsAt_iff.mp hu

theorem leftBand (h : Side.long = false) {u : Cell} (hu : u ∈ cellsAt N i) :
    AlignedCube.Band N (H N i) u := by
  obtain ⟨_,hN,hk,hl,hh,_⟩ := mem_cellsAt hu
  exact ⟨hN,hk,hl,by simpa only [SplitScale.length,h,ite_false,Bool.false_eq_true] using hh.le⟩

theorem rightBand (h : Side.long = true) {u : Cell} (hu : u ∈ cellsAt N i) :
    LongFirstArcs.Band N (H N i) u := by
  obtain ⟨_,hN,hk,hl,hh,_⟩ := mem_cellsAt hu
  exact ⟨hN,hk,hl,by simpa only [SplitScale.length,h,ite_true] using hh.le⟩

theorem split_disjoint (h : i < j) : Disjoint (cellsAt N i) (cellsAt N j) := by
  rw [disjoint_left]
  intro u hi hj
  obtain ⟨_,_,h₁,h₂,_⟩ := mem_cellsAt hi
  have hk : H N i^2 ≤ (SplitScale.length N u:ℝ) := by
    unfold SplitScale.length
    split <;> assumption
  have hk' := (mem_cellsAt hj).2.2.2.2.1
  have hs : 2*H N j ^ 2 ≤ H N i ^ 2 := by
    unfold H
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),pow_succ _ j,
      show ∀ x y : ℝ, 2 * (x / (y * 2)) = x/y from fun x y => by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) h)
  exact not_lt_of_ge (hs.trans hk) hk'

def selected (N i : ℕ) := (cellsAt N i).image (AlignedCube.tag (m N i))
def anchor (N i : ℕ) (q : Point) := AlignedCube.anchor (m N i) (cellsAt N i) q
def a (N i : ℕ) (q : Point) := TapeSymmetry.firstRate (anchor N i q)
def b (N i : ℕ) (q : Point) := TapeSymmetry.secondRate N (anchor N i q)
def x (N i : ℕ) (q : Point) := RateCoords.l (a N i q) (b N i q)
def y (N i : ℕ) (q : Point) := RateCoords.u (a N i q) (b N i q)
def box (N i : ℕ) (q : Point) := AlignedCube.fiber (m N i) (cellsAt N i) q
def tile (N i : ℕ) (q : Point) :=
  AlignedCube.tile N (box N i q) (anchor N i q) (x N i q) (y N i q)

theorem anchor_mem (hq : q ∈ selected N i) : anchor N i q ∈ cellsAt N i :=
  (mem_filter.mp (AlignedCube.anchor_mem (m:=m N i) (E:=cellsAt N i) hq)).1

theorem selected_rates (hq : q ∈ selected N i) : oriented N (anchor N i q) :=
  (mem_cellsAt (anchor_mem hq)).2.2.2.2.2

theorem rates (hq : q ∈ selected N i) :
    RareRoot.Rates (a N i q) (b N i q) (x N i q) (y N i q) := by
  obtain ⟨ha,ha',hab,hb,_⟩ := selected_rates hq
  exact spec ha ha' hab hb

theorem floor (hq : q ∈ selected N i) : (N:ℝ)^((-1:ℝ)/7) ≤ a N i q :=
  (selected_rates hq).2.2.2.2

def evaluate (N n i : ℕ) (q : Point) (P : Pair D) (M : Torus → ℂ) (u : Cell) :=
  let s := (box N i q).image embed
  restore centered M (output s (m N i) n) (fun x => mask (m N i) n s x * U N P x) (embed u)

def mass (N n i : ℕ) (q : Point) (P : Pair D) (tree : Tape.Tree) (M : Torus → ℂ) :=
  ∑ u ∈ box N i q, fraction tree N u * ‖evaluate N n i q P M u‖



theorem evaluate_sum {ι : Type*} {s : Finset ι} {F : ι → Torus → ℂ}
    (h : ∀ j ∈ s, Integrable (F j)) (u : Cell) :
    evaluate N n i q P (fun w => ∑ j ∈ s, F j w) u =
      ∑ j ∈ s, evaluate N n i q P (F j) u := by
  unfold evaluate restore
  simp_rw [sum_mul]
  rw [integral_finsetSum]
  exact fun j hj => BandRestore.integrable_weighted (h j hj) _ _ _

theorem mass_sum {ι : Type*} {s : Finset ι} {F : ι → Torus → ℂ}
    (h : ∀ j ∈ s, Integrable (F j)) :
    mass N n i q P tree (fun w => ∑ j ∈ s, F j w) ≤
      ∑ j ∈ s, mass N n i q P tree (F j) := by
  unfold mass
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro u _
  rw [evaluate_sum h,←mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (fractionNonneg _ _ _)

theorem mass_add (hM : Integrable M) (hG : Integrable G) :
    mass N n i q P tree (fun w => M w + G w) ≤
      mass N n i q P tree M + mass N n i q P tree G := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  unfold evaluate restore
  simp_rw [add_mul]
  rw [integral_add (BandRestore.integrable_weighted hM _ _ _)
    (BandRestore.integrable_weighted hG _ _ _)]
  exact norm_add_le _ _

theorem reconstruction (hm : 0 < m N i) (hM : Integrable M) :
    (∑ u ∈ box N i q, fraction tree N u * |U N P (embed u)|) ≤
      mass N n i q P tree M + mass N n i q P tree (fun w => 1 - M w) := by
  have hh := mass_add (N:=N) (n:=n) (i:=i) (q:=q) (P:=P) (tree:=tree)
    hM ((integrable_const (1:ℂ)).sub hM)
  simp only [Pi.sub_apply,add_sub_cancel] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro u hu
  have h₁ : evaluate N n i q P (fun _ => 1) u = ↑(U N P (embed u)) :=
    restore_one centered hm _ _ _ _ (mem_image_of_mem embed hu)
  rw [h₁,Complex.norm_real,Real.norm_eq_abs]


def patches (N i : ℕ) (q : Point) := (box N i q).image embed

def source (N n i : ℕ) (q : Point) (P : Pair D) :=
  ∑ z ∈ output (patches N i q) (m N i) n,
    |mask (m N i) n (patches N i q) z * U N P z|

theorem source_nn (N n i : ℕ) (q : Point) (P : Pair D) :
    0 ≤ source N n i q P := sum_nonneg fun _ _ => abs_nonneg _

theorem regularLeft (hl : Side.long = false) (hq : q ∈ selected N i) :
    AlignedCube.Anchored N (m N i) (H N i) (tile N i q) (anchor N i q) :=
  AlignedCube.ofFiber (fun _ hu => (mem_cellsAt hu).1) (fun _ hu => leftBand hl hu)
    hq _ _

theorem regularRight (hr : Side.long = true) (hq : q ∈ selected N i) :
    LongFirstArcs.Anchored N (m N i) (H N i) (tile N i q) (anchor N i q) :=
  LongFirstArcs.ofFiber (fun _ hu => (mem_cellsAt hu).1) (fun _ hu => rightBand hr hu)
    hq _ _

theorem regular (hq : q ∈ selected N i) : CubeTest.Geometry N i (tile N i q) := by
  cases h : Side.long with
  | false =>
    have hw := regularLeft h hq
    exact ⟨hw.ha,hw.hb,fun hs hv => hw.terminal hs hv,fun hs hz => hw.aligned hs hz⟩
  | true =>
    have hw := regularRight h hq
    exact ⟨hw.ha,hw.hb,fun hs hv => hw.terminal hs hv,fun hs hz => hw.aligned hs hz⟩

theorem test (hM : Integrable M)
    (hk : ∀ z : Point, ∑ u ∈ box N i q,
      fraction tree N u * ‖kernel centered M (embed u-z)‖ ≤ B) :
    mass N n i q P tree M ≤ B * source N n i q P := by
  let s := patches N i q
  let g := fun z => mask (m N i) n s z * U N P z
  let t := output s (m N i) n
  calc
    _ ≤ ∑ u ∈ box N i q, ∑ z ∈ t,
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
    (hk : ∀ z : Point, ∑ u ∈ box N i q,
      fraction tree N u * ‖kernel centered M (embed u-z)‖ ≤ B) :
    mass N n i q P tree (Sectors.extend M) ≤ 32 * B * source N n i q P := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (test hM hk) (by norm_num : (0:ℝ) ≤ 32))
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm (32:ℝ)]
  exact mul_le_mul_of_nonneg_left (Sectors.bound hM hr _ _ _) (fractionNonneg _ _ _)

theorem budget (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N P) :
    (∑ q ∈ selected N i, source N n i q P) ≤ CubeTest.coeff n * H N i ^ 2 := by
  have hs := (SplitScale.valid hn hi).1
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
  unfold CubeTest.coeff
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


theorem local_cube (hn : 5 ≤ n) (hi : i < (large N n).card) (hq : q ∈ selected N i) :
    LocalMass.Cube N (tile N i q).K (tile N i q).F 2
      (H N i) (a N i q) (b N i q) (box N i q) := by
  have hs := (SplitScale.valid hn hi).1
  exact RateBand.cube hs.one (fun _ hu => (regular hq).terminal hs hu)

theorem boxes (N i : ℕ) (f : Cell → ℝ) :
    (∑ q ∈ selected N i, ∑ u ∈ box N i q, f u) = ∑ u ∈ cellsAt N i, f u :=
  sum_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem _ hu) f

/-- A separate local multiplier may be chosen on every rare cube. -/
theorem row (hn : 5 ≤ n) (hi : i < (large N n).card)
    (M : Point → Torus → ℂ) (hM : ∀ q ∈ selected N i, Integrable (M q)) :
    TapeSymmetry.mass N P tree (cellsAt N i) ≤
      (∑ q ∈ selected N i, mass N n i q P tree (M q)) +
      ∑ q ∈ selected N i, mass N n i q P tree (fun w => 1-M q w) := by
  rw [TapeSymmetry.mass,← boxes,← sum_add_distrib]
  exact sum_le_sum fun q hq => reconstruction (SplitScale.valid hn hi).1.width.m0 (hM q hq)

theorem rowSum (hn : 5 ≤ n) (hi : i < (large N n).card) (hp : eligible N P)
    (M : Point → Torus → ℂ) (hM : ∀ q ∈ selected N i, Integrable (M q))
    (hB : 0 ≤ B)
    (hk : ∀ q ∈ selected N i, ∀ z : Point, ∑ u ∈ box N i q,
      fraction tree N u * ‖kernel centered (M q) (embed u-z)‖ ≤ B) :
    (∑ q ∈ selected N i, mass N n i q P tree (M q)) ≤
      B * (CubeTest.coeff n * H N i ^ 2) := by
  apply (sum_le_sum (fun q hq => test (n:=n) (P:=P) (hM q hq) (hk q hq))).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (budget hn hi hp) hB

end RareGrid
