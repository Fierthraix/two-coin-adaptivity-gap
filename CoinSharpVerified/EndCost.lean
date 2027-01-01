import EndMass
import EndKernel
import CubeTest
import SectorBridge

/-! Uniform per-source summability for the three actual angular end
rectangles and their quarter translations. -/
noncomputable section
namespace EndCost
-- The two orientations use the same definitions with different local instances.
set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Finset Oscillatory Localization Reconstruction IntegerCounts
open AngularCount (tau)
open EndGeometry EndMass LocalMass
open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n N K F : ℕ} {a b H r C : ℝ} {G : Finset Cell}

omit side in
private theorem coords (x : Cell) (z : Point) :
    Centered.d (embed x-z) = (x.1:ℝ)-Centered.d z ∧
    Centered.X (embed x-z) = X x-Centered.X z ∧
    Centered.Y (embed x-z) = Y x-Centered.Y z := by
  simp [embed,Centered.d,Centered.X,Centered.Y,X,Y]
  constructor <;> ring

def Profile (C : ℝ) :=
  ∀ (n : ℕ) {r t : ℝ}, 0 < r → r ≤ 1 → 0 < t → t ≤ 1 →
    ∀ q : Point, ‖kernel centered (rect n r t) q‖ ≤
      C * tau n * r * t / ((1+tau n*|Centered.d q|)^5 *
        (1+r*|Centered.X q|)^5 * (1+t*|Centered.Y q|)^5)

def cost (M : Torus → ℂ) (tree : Tape.Tree) (N : ℕ) (G : Finset Cell) (z : Point) :=
  ∑ x ∈ G, fraction tree N x * ‖kernel centered M (embed x-z)‖

omit side in
theorem first (hC : 0 < C) (hp : Profile C)
    (hh : tau n ≤ 1/16) (hH : 128 ≤ H*(tau n)^2)
    (ha : 1/20 ≤ a) (ha' : a ≤ 19/20) (hb : 1/20 ≤ b) (hb' : b ≤ 19/20)
    (hr : tau n ≤ r) (hr' : r ≤ 1) (hd : |b-a| * r ≤ 16*tau n)
    (hc : Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point) :
    cost (rect n (16*tau n) r) tree N G z ≤ 3456*C*massC*(tau n)^((3:ℝ)/4) := by
  have ht : 0 < tau n := by unfold tau; positivity
  have hr₀ := ht.trans_le hr
  have h := of_scale ht hh hH ha ha' hb hb' hr hr' hd
  apply decay tree G (fun x => ‖kernel centered (rect n (16*tau n) r) (embed x-z)‖)
    X Y (Centered.d z) (Centered.X z) (Centered.Y z) ht hr₀ hC
  · intro i _
    have hi := hp n (r:=16*tau n) (by positivity) (by linarith only [hh]) hr₀ hr' (embed i-z)
    obtain ⟨hd,hx,hy⟩ := coords i z
    rw [hd,hx,hy] at hi
    exact hi
  · intro T hs d u v hT
    exact box_mass h (K:=K) (F:=F) (fun k i j hx => hc k i j (hs hx))
      (d:=d) (u:=u) (v:=v) hT tree

omit side in
theorem second (hC : 0 < C) (hp : Profile C)
    (hh : tau n ≤ 1/16) (hH : 128 ≤ H*(tau n)^2)
    (ha : 1/20 ≤ a) (ha' : a ≤ 19/20) (hb : 1/20 ≤ b) (hb' : b ≤ 19/20)
    (hr : tau n ≤ r) (hr' : r ≤ 1) (hd : |1-a-b| * r ≤ 16*tau n)
    (hc : Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point) :
    cost (rect n r (16*tau n)) tree N G z ≤ 3456*C*massC*(tau n)^((3:ℝ)/4) := by
  have ht : 0 < tau n := by unfold tau; positivity
  have hr₀ := ht.trans_le hr
  have h := of_scale (b:=1-b) ht hh hH ha ha' (by linarith only [hb'])
    (by linarith only [hb]) hr hr' (by rwa [show 1-b-a = 1-a-b by ring])
  apply decay tree G (fun x => ‖kernel centered (rect n r (16*tau n)) (embed x-z)‖)
    Y X (Centered.d z) (Centered.Y z) (Centered.X z) ht hr₀ hC
  · intro i _
    have hi := hp n hr₀ hr' (t:=16*tau n) (by positivity) (by linarith only [hh]) (embed i-z)
    obtain ⟨hd,hx,hy⟩ := coords i z
    rw [hd,hx,hy,mul_right_comm (C*tau n) r (16*tau n),mul_right_comm
      ((1+tau n*|(i.1:ℝ)-Centered.d z|)^5) ((1+r*|X i-Centered.X z|)^5)
      ((1+16*tau n*|Y i-Centered.Y z|)^5)] at hi
    exact hi
  · intro T hs d u v hT
    exact box_mass_flip h (K:=K) (F:=F) (fun k i j hx => hc k i j (hs hx))
      (d:=d) (u:=u) (v:=v) hT tree

omit side in
theorem rectangles (hC : 0 < C) (hp : Profile C)
    (hh : tau n ≤ 1/16) (hH : 128 ≤ H*(tau n)^2)
    (ha : 1/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1-a)
    (hc : Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point) :
    let B := 3456*C*massC*(tau n)^((3:ℝ)/4)
    cost (rect n (16*tau n) (width (tau n) (b-a))) tree N G z ≤ B ∧
    cost (rect n (width (tau n) (1-a-b)) (16*tau n)) tree N G z ≤ B ∧
    cost (rect n (16*tau n) (16*tau n)) tree N G z ≤ B := by
  have ht : 0 < tau n := by unfold tau; positivity
  have h₁ : tau n ≤ 16*tau n := by linarith only [ht]
  have h₂ : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ : |1-a-b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ : a ≤ 19/20 := by linarith
  have h₅ : b ≤ 19/20 := by linarith
  have h₆ := ha.trans hab
  exact ⟨first hC hp hh hH ha h₄ h₆ h₅ (h₁.trans (width_ge ht hh h₂))
    (width_le _ ht) (width_drift _ ht) hc tree z,
    second hC hp hh hH ha h₄ h₆ h₅ (h₁.trans (width_ge ht hh h₃))
      (width_le _ ht) (width_drift _ ht) hc tree z,
    first hC hp hh hH ha h₄ h₆ h₅ h₁ (by linarith only [hh])
      (mul_le_of_le_one_left (by positivity) h₂) hc tree z⟩

omit side in
theorem norm_kernel (n : ℕ) (a b : ℝ) (q : Point) :
    ‖kernel centered (ends n a b) q‖ ≤ 4 * (
      ‖kernel centered (rect n (16*tau n) (width (tau n) (b-a))) q‖ +
      ‖kernel centered (rect n (width (tau n) (1-a-b)) (16*tau n)) q‖ +
      ‖kernel centered (rect n (16*tau n) (16*tau n)) q‖) := by
  have he := EndKernel.decompose n a b {0} (fun _ => 1) q
  rw [convolution _ _ _ _ (EndKernel.ends_integrable n a b),
    convolution _ _ _ _ (EndKernel.rect_integrable _ _ _),
    convolution _ _ _ _ (EndKernel.rect_integrable _ _ _),
    convolution _ _ _ _ (EndKernel.rect_integrable _ _ _)] at he
  simpa using he

omit side in
/-- A single absolute constant controls every source, tree and local cube.
No upper bound on H*(tau n)^2 is required. -/
theorem source :
    ∃ C : ℝ, 0 < C ∧ ∀ {n N K F : ℕ} {a b H : ℝ} {G : Finset Cell},
      tau n ≤ 1/16 → 128 ≤ H*(tau n)^2 → 1/20 ≤ a → a ≤ b → b ≤ 1-a →
      Cube N K F 2 H a b G → ∀ (tree : Tape.Tree) (z : Point),
      (∑ x ∈ G, fraction tree N x * ‖kernel centered (ends n a b) (embed x-z)‖)
        ≤ C*(tau n)^((3:ℝ)/4) := by
  obtain ⟨C,hC,hp⟩ := EndKernel.bound 5
  have h₀ := massC_pos
  refine ⟨41472*C*massC,by positivity,?_⟩
  intro n N K F a b H G hh hH ha hab hb hc tree z
  obtain ⟨h₁,h₂,h₃⟩ := rectangles hC hp hh hH ha hab hb hc tree z
  unfold cost at h₁ h₂ h₃
  apply le_trans (sum_le_sum (s:=G) (fun x _ =>
    mul_le_mul_of_nonneg_left (norm_kernel n a b (embed x-z)) (fractionNonneg tree N x)))
  simp only [mul_left_comm _ (4:ℝ)]
  rw [← mul_sum]
  simp only [mul_add,sum_add_distrib]
  linarith only [h₁,h₂,h₃]

open SplitScale Canonical Realize Comparison

theorem cube :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n i D : ℕ} {P : Pair D} {J A : ℕ → ℕ} {q : Point},
      5 ≤ n → i < (large N n).card → q ∈ selected N i →
      0 < SectorBridge.scale N J i →
      1700/√(SectorBridge.scale N J i) ≤ tau (A i) → tau (A i) ≤ 1/16 →
      ∀ tree, WindowCost.mass N n i q P tree (ends (A i) (Canonical.a N i q) (Canonical.b N i q)) ≤
        C*(tau (A i))^((3:ℝ)/4) * CubeTest.source N n i q P := by
  obtain ⟨C,hC,h⟩ := source
  refine ⟨C,hC,?_⟩
  intro N n i D P J A q hn hi hq hp hs hh tree
  have ht := (SplitScale.valid hn hi).1
  have hc : Cube N (tile false N i q).K (tile false N i q).F 2
      (SplitScale.H N i) (Canonical.a N i q) (Canonical.b N i q) (WindowCost.box N i q) :=
    RateBand.cube ht.one (fun _ hu => (CubeTest.regular hq).terminal ht hu)
  have hg : SectorBridge.scale N J i ≤ SplitScale.H N i :=
    div_le_self (by linarith only [ht.one]) (one_le_pow₀ (by norm_num))
  have hl : 128 ≤ SplitScale.H N i*(tau (A i))^2 := by
    have hm := MatchedRoot.scaleAt hp hs le_rfl
    exact le_trans (by norm_num : (128:ℝ) ≤ 2880000)
      (hm.trans (mul_le_mul_of_nonneg_right hg (sq_nonneg _)))
  obtain ⟨_,ha,hab,hb⟩ := mem_filter.mp hq
  exact CubeTest.test (EndKernel.ends_integrable _ _ _) (h hh hl ha hab hb hc tree)

theorem rowSum (n : ℕ) (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N i D : ℕ} {P : Pair D} {J A : ℕ → ℕ}, eligible N P →
      i < (large N n).card → 0 < SectorBridge.scale N J i →
      1700/√(SectorBridge.scale N J i) ≤ tau (A i) → tau (A i) ≤ 1/16 →
      ∀ tree, (∑ q ∈ selected N i, WindowCost.mass N n i q P tree
        (ends (A i) (Canonical.a N i q) (Canonical.b N i q))) ≤
          C * (SplitScale.H N i ^ 2 * (tau (A i))^((3:ℝ)/4)) := by
  obtain ⟨C,hC,h⟩ := cube
  have hc := CubeTest.coeff_nn n
  refine ⟨C*(CubeTest.coeff n+1),by positivity,?_⟩
  intro N i D P J A he hi hp hs hh tree
  have ht : 0 < tau (A i) := by unfold tau; positivity
  apply (sum_le_sum (fun q hq => h (P:=P) (J:=J) (A:=A) hn hi hq hp hs hh tree)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (CubeTest.budget hn hi he) (by positivity :
    0 ≤ C*(tau (A i))^((3:ℝ)/4))).trans
  rw [show C*(tau (A i))^((3:ℝ)/4)*(CubeTest.coeff n * SplitScale.H N i ^ 2) =
    C*CubeTest.coeff n * (SplitScale.H N i ^ 2 * (tau (A i))^((3:ℝ)/4)) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hC.le) (by positivity)

end EndCost
