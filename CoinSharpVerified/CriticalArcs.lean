import Regroup
import AlignedCube

noncomputable section
open Localization Comparison Realize IntegerCounts RateBand Oscillatory Finset Critical
open Charges

namespace CriticalArcs

/-- A finite choice of positive critical arcs in either branch on a dyadic split range.
Each active cube has one physical anchor and one frozen pair of rates. -/
structure Admitted (R : Row) (N n : ℕ) : Prop where
  scale : AlignedCube.Scale R.m n R.H
  anchored : ∀ q ∈ R.A, ∃ u, AlignedCube.Anchored N R.m R.H (R.c q) u
  key : ∀ q ∈ R.A, ∀ z ∈ patch (R.c q), CubeKey.key R.m z = q
  valid : ∀ q ∈ R.A, ∀ j ∈ R.angles q,
    Annuli.Valid (AngularCount.tau j) (R.c q).x (R.c q).y R.H R.J
  hd : ∀ q ∈ R.A, 1-(R.c q).a-(RateBand.bias R.sw (R.c q).b) = CriticalGeometry.D (R.c q).x (R.c q).y
  he : ∀ q ∈ R.A, (RateBand.bias R.sw (R.c q).b)-(R.c q).a = CriticalGeometry.E (R.c q).x (R.c q).y

variable {R : Row} {N n D J : ℕ} {P : Pair D} {rows : ℕ → Row} {C : ℝ}

theorem Admitted.good (h : Admitted R N n) (d : Point) :
    (R.batch n d).Good N n R.H (AlignedCube.L n) := by
  refine ⟨h.scale.width,?_,?_,?_,?_⟩
  · exact fun _ hz => (AlignedCube.at_source h.scale h.anchored hz).1
  · exact fun _ hz => (AlignedCube.at_source h.scale h.anchored hz).2.1
  · exact fun _ hz => (AlignedCube.at_source h.scale h.anchored hz).2.2
  intro z hz j hj
  have hq := (CubeKey.mem_sources.mp hz).1
  obtain ⟨u,hu⟩ := h.anchored _ hq
  refine ⟨h.valid _ hq j hj,rfl,rfl,hu.ha,?_,h.hd _ hq,h.he _ hq⟩
  have hb : ((R.batch n d).c z).b ∈ Set.Icc (0:ℝ) 1 := hu.hb
  unfold RateBand.bias
  split
  · exact ⟨by linarith [hb.2],by linarith [hb.1]⟩
  · exact hb

def family (rows : ℕ → Row) (J N n : ℕ) (P : Pair D) (tree : Tape.Tree)
    (C : ℝ) (d : Point) : Family where
  J := J
  N := fun i => ((rows i).batch n d).top (rows i).H
  scale := fun i => (rows i).H
  pieces := fun i => ((rows i).batch n d).piece N n P tree (rows i).H C

def cost (rows : ℕ → Row) (J N n : ℕ) (P : Pair D) (tree : Tape.Tree) :=
  ∑ i ∈ range J, (rows i).cost N n P tree

def Ranges (rows : ℕ → Row) (J N n : ℕ) :=
  ∀ i < J, Admitted (rows i) N n ∧ (rows i).H^2 ≤ (N:ℝ)/2^i

theorem to_family (h : Ranges rows J N n) (P : Pair D) (tree : Tape.Tree) (C : ℝ) :
    cost rows J N n P tree ≤
      ∑ d ∈ offsets (7*n), (family rows J N n P tree C d).cost N := by
  unfold Family.cost family
  simp only [Batch.regroup]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  have ha := (h i (mem_range.mp hi)).1
  exact Row.decompose ha.scale.width.m0 ha.scale.n5 ha.key ha.valid N P tree

/-- The sharp exponent for the actual reconstructed critical-band terms.
The constant may depend on the localization order n. It is independent
of the toss budget, number of cubes, policy, and all shell cutoffs. -/
theorem main (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D J : ℕ} {P : Pair D} {rows : ℕ → Row},
      0 < N → eligible N P → Ranges rows J N n →
      ∀ tree : Tape.Tree, cost rows J N n P tree ≤ C * (N:ℝ)^((6:ℝ)/7) := by
  obtain ⟨C,hC,hb⟩ := Batch.uniform n (AlignedCube.L_nonneg n)
  let B := 16 * Critical.constant 8 (15972*C)
  have hB : 0 < B := by unfold B Critical.constant; positivity
  refine ⟨(((2*(7*n)+1)^3:ℕ):ℝ)*B,by positivity,?_⟩
  intro N D J P rows hN hp h tree
  apply (to_family h P tree C).trans
  have one (d : Point) : (family rows J N n P tree C d).cost N ≤ B * (N:ℝ)^((6:ℝ)/7) := by
    apply Family.bound (D:=8) (C:=15972*C) _ hN (by norm_num) (by positivity)
    intro i hi
    obtain ⟨ha,hg⟩ := h i hi
    exact ⟨ha.scale.one,hg,fun a _ => hb (ha.good d) hp tree a⟩
  apply (sum_le_sum (fun d _ => one d)).trans
  rw [sum_const,nsmul_eq_mul,offsets_card,←mul_assoc]

end CriticalArcs
