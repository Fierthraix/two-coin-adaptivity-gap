import RateBand
import Centered

noncomputable section
namespace Charges
open Localization Comparison Realize IntegerCounts RateBand Oscillatory Finset

variable {N D m n i j J : ℕ} {P : Pair D} {H t L : ℝ}
  {z : Point} {u : Cell}

/-- A cube and frozen rates, in the first orientation. -/
structure Tile where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  K : ℕ
  F : ℕ
  cells : Finset Cell

def patch (c : Tile) := c.cells.image embed

def density (N m n : ℕ) (P : Pair D) (H : ℝ) (c : Tile)
    (z : Point) (j : ℕ) (g : Bool) :=
  H^Annuli.m j g * |power (weights c.a c.b) (Annuli.m j g)
    (fun y => mask m n (patch c) y * U N P y) z|

def hor (sw : Bool) (v : Point) := if sw then Centered.Y v else Centered.X v
def ver (sw : Bool) (v : Point) := if sw then Centered.X v else Centered.Y v

def charge (sw : Bool) (N m n J : ℕ) (P : Pair D) (H t : ℝ) (c : Tile)
    (z : Point) (u : Cell) :=
  ∑ j ∈ range (J+1), ∑ g : Bool, density N m n P H c z j g *
    ‖Annuli.K t c.x c.y H (hor sw (embed u-z)) (ver sw (embed u-z))
      (Centered.d (embed u-z)) j g‖

structure Regular (N m n : ℕ) (H L : ℝ) (c : Tile) (z : Point) : Prop where
  out : z ∈ output (patch c) m n
  aligned : ∀ y ∈ input (patch c) m n, Aligned N c.a c.b m L y
  terminal : ∀ u ∈ c.cells, Terminal N c.K c.F H c.a c.b u

structure Width (m n : ℕ) (H L : ℝ) : Prop where
  n5 : 5 ≤ n
  m0 : 0 < m
  H1 : 1 ≤ H
  width : H ≤ 4*m
  L0 : 0 ≤ L

theorem order_bound (j : ℕ) (g : Bool) : Annuli.m j g ≤ 5 := by
  unfold Annuli.m ProfilesFixed.order
  split_ifs <;> decide

theorem charge_nn (sw : Bool) (N m n J : ℕ) (P : Pair D) (h : 0 ≤ H) (t : ℝ) (c : Tile)
    (z : Point) (u : Cell) : 0 ≤ charge sw N m n J P H t c z u := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro g _
  unfold density
  positivity

theorem axes (sw : Bool) (u : Cell) (z : Point) :
    hor sw (embed u-z) = LocalMass.wide (sign sw) u - hor sw z ∧
    ver sw (embed u-z) = LocalMass.narrow (sign sw) u - ver sw z ∧
    Centered.d (embed u-z) = (u.1:ℝ) - z.1 := by
  cases sw <;> simp [hor,ver,sign,Centered.X,Centered.Y,Centered.d,LocalMass.wide,LocalMass.narrow,embed] <;> constructor <;> ring

/-- Majorant using the same weight on every shell. -/
theorem bound (n : ℕ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {sw : Bool} {m : ℕ} {H : ℝ}, Width m n H L → ∀ {N D J i j : ℕ} (P : Pair D) {t : ℝ} {c : Tile} {z : Point},
      Regular N m n H L c z → ArcData t c.x c.y H c.a (bias sw c.b) J i j →
      ∀ u, charge sw N m n J P H t c z u ≤
        Annuli.cost (C * SourceMass.weight N P z) H t (2^i)
          (LocalMass.wide (sign sw) u - hor sw z) (LocalMass.narrow (sign sw) u - ver sw z)
          ((z.1:ℝ) - u.1) := by
  obtain ⟨C,hC,h⟩ := Annuli.summed
  have hd := SourceMass.coeff_nonneg n hL
  refine ⟨(SourceMass.coefficient n L+1)*C,by positivity,?_⟩
  intro sw m H hw N D J i j P t c z hz ha u
  have hh := zero_lt_one.trans_le hw.H1
  let A := (SourceMass.coefficient n L+1) * SourceMass.weight N P z
  have hn := SourceMass.nonneg N P z
  have hA : 0 ≤ A := by unfold A; positivity
  have hbr : c.b ∈ Set.Icc (0:ℝ) 1 := by
    have hq := ha.hb
    cases sw
    · exact hq
    · change 1-c.b ∈ Set.Icc (0:ℝ) 1 at hq
      exact ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have hb (r : ℕ) (g : Bool) : density N m n P H c z r g ≤ A :=
    (SourceMass.power_bound P hw.m0 hh hw.width hw.L0 ha.ha hbr
      (order_bound r g) hw.n5 hz.out hz.aligned).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn)
  have hu := h ha.valid i j ha.angle ha.size (hor sw (embed u-z))
    (ver sw (embed u-z)) (Centered.d (embed u-z))
  apply le_trans _ ((mul_le_mul_of_nonneg_left hu hA).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro r _
    rw [Fintype.sum_bool,add_comm,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hb r false) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hb r true) (norm_nonneg _))
  · obtain ⟨hx,hy,hd⟩ := axes sw u z
    rw [hx,hy,hd]
    unfold Annuli.cost AtomSum.ker A
    rw [abs_sub_comm (u.1:ℝ)]
    exact le_of_eq (by ring)

end Charges
