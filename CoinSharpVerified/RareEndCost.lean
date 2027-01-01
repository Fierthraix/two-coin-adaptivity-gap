import EndCost
import RareEndMass
import RareEndGeometry
import RareGrid

/-! One small-rate angular end, per source. -/
noncomputable section
namespace RareEndCost
open Finset Oscillatory Localization Reconstruction IntegerCounts
open AngularCount (tau)
open RareEndGeometry RareEndMass LocalMass
open EndGeometry (rect)
open EndCost (cost Profile)
open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n N K F : ℕ} {a b H r C : ℝ} {G : Finset Cell}

private theorem coords (x : Cell) (z : Point) :
    Centered.d (embed x-z) = (x.1:ℝ)-Centered.d z ∧
    Centered.X (embed x-z) = X x-Centered.X z ∧
    Centered.Y (embed x-z) = Y x-Centered.Y z := by
  simp [embed,Centered.d,Centered.X,Centered.Y,X,Y]
  constructor <;> ring

theorem rectangle (hC : 0 < C) (hp : Profile C)
    (hh : tau n ≤ 1/16) (hH : 128 ≤ a*H*(tau n)^2)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hr : tau n ≤ r) (hr' : r ≤ 1) (hd : |b-a| * r ≤ 256*b*tau n)
    (hc : Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point) :
    cost (rect n (16*tau n) r) tree N G z ≤ 3456*C*massC*(tau n)^((7:ℝ)/8) := by
  have ht : 0 < tau n := by unfold tau; positivity
  have hr₀ := ht.trans_le hr
  have h := of_scale ht hh hH ha hab hb hr hr' hd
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

theorem source :
    ∃ C : ℝ, 0 < C ∧ ∀ {n N K F : ℕ} {a b H : ℝ} {G : Finset Cell},
      tau n ≤ 1/16 → 128 ≤ a*H*(tau n)^2 → 0 < a → a ≤ b → b ≤ 1/2 →
      Cube N K F 2 H a b G → ∀ (tree : Tape.Tree) (z : Point),
      (∑ x ∈ G, fraction tree N x * ‖kernel centered (ends n a b) (embed x-z)‖)
        ≤ C*(tau n)^((7:ℝ)/8) := by
  obtain ⟨C,hC,hp⟩ := EndKernel.bound 5
  have h₀ := massC_pos
  refine ⟨4*(3456*C*massC),by positivity,?_⟩
  intro n N K F a b H G hh hH ha hab hb hc tree z
  obtain ⟨hr,hr',hd⟩ := width_spec (by unfold tau; positivity) hh ha hab
  have he := rectangle hC hp hh hH ha hab hb hr hr' hd hc tree z
  simp only [kernel_eq,norm_mul,show ‖(4:ℂ)‖ = 4 from Complex.norm_ofNat _,
    mul_left_comm _ (4:ℝ),← mul_sum]
  rw [mul_assoc (4:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

set_option linter.concreteInstances false
variable [side : SplitScale.Side]
open Realize Comparison
open SplitScale (large)
open RareGrid (selected)

theorem cube :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n i j D : ℕ} {P : Pair D} {q : Point},
      5 ≤ n → i < (large N n).card → q ∈ selected N i →
      tau j ≤ 1/16 → 128 ≤ RareGrid.a N i q * SplitScale.H N i * (tau j)^2 →
      ∀ tree, RareGrid.mass N n i q P tree (ends j (RareGrid.a N i q) (RareGrid.b N i q)) ≤
        C*(tau j)^((7:ℝ)/8) * RareGrid.source N n i q P := by
  obtain ⟨C,hC,h⟩ := source
  refine ⟨C,hC,?_⟩
  intro N n i j D P q hn hi hq hh hl tree
  have hr := RareGrid.rates hq
  exact RareGrid.test (ends_integrable _ _ _)
    (h hh hl hr.a0 hr.ab hr.b1 (RareGrid.local_cube hn hi hq) tree)

/-- A common upper bound on the 7/8-power of the end radius suffices.
The choice of angular cutoff is allowed to vary from one cube to another. -/
theorem rowSum (n : ℕ) (hn : 5 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N i D : ℕ} {P : Pair D} {j : Point → ℕ} {B : ℝ}, eligible N P →
      i < (large N n).card → 0 ≤ B →
      (∀ q ∈ selected N i, tau (j q) ≤ 1/16) →
      (∀ q ∈ selected N i, 128 ≤ RareGrid.a N i q * SplitScale.H N i * (tau (j q))^2) →
      (∀ q ∈ selected N i, (tau (j q))^((7:ℝ)/8) ≤ B) →
      ∀ tree, (∑ q ∈ selected N i, RareGrid.mass N n i q P tree
        (ends (j q) (RareGrid.a N i q) (RareGrid.b N i q))) ≤
          C * (SplitScale.H N i ^ 2 * B) := by
  obtain ⟨C,hC,h⟩ := cube
  have hc := CubeTest.coeff_nn n
  refine ⟨C*(CubeTest.coeff n+1),by positivity,?_⟩
  intro N i D P j B he hi hB ht hl hb tree
  have hh (q : Point) (hq : q ∈ selected N i) :
      RareGrid.mass N n i q P tree (ends (j q) (RareGrid.a N i q) (RareGrid.b N i q)) ≤
        C*B * RareGrid.source N n i q P := by
    apply (h (P:=P) (j:=j q) hn hi hq (ht q hq) (hl q hq) tree).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb q hq) hC.le)
      (RareGrid.source_nn _ _ _ _ _)
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (RareGrid.budget hn hi he) (by positivity :
    0 ≤ C*B)).trans
  rw [show C*B*(CubeTest.coeff n * SplitScale.H N i ^ 2) =
    C*CubeTest.coeff n * (SplitScale.H N i ^ 2 * B) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hC.le) (by positivity)

end RareEndCost
