import Batch
import CubeKey
import SwapRestore

noncomputable section
namespace Charges
open Localization Comparison Realize IntegerCounts RateBand Oscillatory Finset Critical

def contribution (sw : Bool) (N m n J : ℕ) (P : Pair D) (tree : Tape.Tree)
    (H : ℝ) (c : Tile) (z : Point) (j : ℕ) :=
  ∑ u ∈ c.cells, fraction tree N u * charge sw N m n J P H (AngularCount.tau j) c z u

namespace Batch

variable {N D n i j : ℕ} {P : Pair D} {H L C : ℝ}
  {B : Batch} {z : Point} {u : Cell} {tree : Tape.Tree}

def raw (B : Batch) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (H : ℝ) :=
  ∑ z ∈ B.s, ∑ j ∈ B.angles z, contribution B.sw N B.m n B.J P tree H (B.c z) z j

def top (B : Batch) (H : ℝ) :=
  B.s.sup (fun z => (B.angles z).sup (B.scale H z)) + 1

theorem lt_top (hz : z ∈ B.s) (hj : j ∈ B.angles z) : B.scale H z j < B.top H :=
  Nat.lt_succ_of_le ((le_sup hj).trans (le_sup (f:=fun z => (B.angles z).sup (B.scale H z)) hz))

theorem piece_total (B : Batch) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (H C : ℝ)
    (i j : ℕ) :
    (B.piece N n P tree H C i j).total N =
      ∑ z ∈ B.active H i j, contribution B.sw N B.m n B.J P tree H (B.c z) z j := by
  simp only [Piece.total,piece,sum_image Encodable.encode_injective.injOn,loc_encode]
  apply sum_congr rfl
  intro z hz
  have hs : (B.c z).cells ⊆ (B.active H i j).biUnion (fun w => (B.c w).cells) :=
    fun _ hu => mem_biUnion.mpr ⟨z,hz,hu⟩
  unfold contribution
  rw [← inter_eq_right.mpr hs]
  simp only [mul_ite,mul_zero,sum_ite_mem]
  simp [inter_eq_right.mpr hs]

theorem at_scale (B : Batch) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (H C : ℝ)
    (i : ℕ) :
    total N i (B.piece N n P tree H C i) =
      ∑ z ∈ B.s, ∑ j ∈ B.angles z with B.scale H z j = i,
        contribution B.sw N B.m n B.J P tree H (B.c z) z j := by
  unfold total
  simp_rw [piece_total,active,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←sum_filter,←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  rw [mem_filter,mem_filter,mem_range]
  have h : j ≤ B.scale H z j := AngularCount.le_scale _ _ _ _
  exact ⟨fun g => ⟨g.2.2,g.2.1⟩,fun g => ⟨Nat.lt_succ_of_le (h.trans g.2.le),g.2,g.1⟩⟩

theorem regroup (B : Batch) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (H C : ℝ) :
    (∑ i ∈ range (B.top H), total N i (B.piece N n P tree H C i)) =
      B.raw N n P tree H := by
  simp_rw [at_scale,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp [lt_top (H:=H) hz hj]

end Batch

open Reconstruction RadialIntegral

/-- Rows of lattice cubes within one dyadic split range. -/
structure Row where
  sw : Bool
  m : ℕ
  J : ℕ
  H : ℝ
  A : Finset Point
  c : Point → Tile
  angles : Point → Finset ℕ

namespace Row
def multiplier (sw : Bool) (t H : ℝ) (c : Tile) (J : ℕ) :=
  if sw then SwapRestore.swappedBand t c.x c.y H c.a c.b J else band t c.x c.y H c.a c.b J

def target (sw : Bool) (N m n J : ℕ) (P : Pair D) (tree : Tape.Tree)
    (H : ℝ) (c : Tile) (j : ℕ) :=
  ∑ u ∈ c.cells, fraction tree N u *
    ‖restore centered (multiplier sw (AngularCount.tau j) H c J)
      (output (patch c) m n) (fun y => mask m n (patch c) y * U N P y) (embed u)‖

def cost (R : Row) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) :=
  ∑ k ∈ R.A, ∑ j ∈ R.angles k, target R.sw N R.m n R.J P tree R.H (R.c k) j

def sources (R : Row) (n : ℕ) (d : Point) :=
  CubeKey.sources R.m R.A (fun k => output (patch (R.c k)) R.m n) d

def batch (R : Row) (n : ℕ) (d : Point) : Batch where
  sw := R.sw
  m := R.m
  J := R.J
  s := R.sources n d
  c := fun z => R.c (CubeKey.key R.m z+d)
  angles := fun z => R.angles (CubeKey.key R.m z+d)

variable {N D m n J i j : ℕ} {P : Pair D} {R : Row} {H : ℝ} {c : Tile}

theorem single (sw : Bool) (h : Annuli.Valid (AngularCount.tau j) c.x c.y H J)
    (hm : 0 < m) (hn : 5 ≤ n) (N : ℕ) (P : Pair D) (tree : Tape.Tree) :
    target sw N m n J P tree H c j ≤
      ∑ z ∈ output (patch c) m n, contribution sw N m n J P tree H c z j := by
  unfold contribution target
  rw [sum_comm (s:=output (patch c) m n)]
  apply sum_le_sum
  intro u _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  cases sw
  · exact BandRestore.bound h hm hn c.a c.b (patch c) (U N P) (embed u)
  · exact SwapRestore.bound h hm hn c.a c.b (patch c) (U N P) (embed u)

theorem decompose (hm : 0 < R.m) (hn : 5 ≤ n)
    (hs : ∀ k ∈ R.A, ∀ z ∈ patch (R.c k), CubeKey.key R.m z = k)
    (hv : ∀ k ∈ R.A, ∀ j ∈ R.angles k,
      Annuli.Valid (AngularCount.tau j) (R.c k).x (R.c k).y R.H R.J)
    (N : ℕ) (P : Pair D) (tree : Tape.Tree) :
    R.cost N n P tree ≤ ∑ d ∈ offsets (7*n), (R.batch n d).raw N n P tree R.H := by
  let F (k z : Point) := ∑ j ∈ R.angles k, contribution R.sw N R.m n R.J P tree R.H (R.c k) z j
  apply le_trans _ (le_of_eq (CubeKey.sum_output hm n (S:=fun k => patch (R.c k)) hs F))
  apply sum_le_sum
  intro k hk
  unfold F
  rw [sum_comm]
  exact sum_le_sum fun j hj => single R.sw (hv k hk j hj) hm hn N P tree

end Row

end Charges
