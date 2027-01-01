import Charges

noncomputable section
namespace Charges
open Localization Comparison Realize IntegerCounts RateBand Oscillatory Finset Critical

/-- The source set for one split range, one orientation and one cube displacement. -/
structure Batch where
  sw : Bool
  m : ℕ
  J : ℕ
  s : Finset Point
  c : Point → Tile
  angles : Point → Finset ℕ

namespace Batch

def scale (B : Batch) (H : ℝ) (z : Point) (j : ℕ) :=
  AngularCount.scale H (B.c z).x (B.c z).y j

def active (B : Batch) (H : ℝ) (i j : ℕ) :=
  B.s.filter (fun z => B.scale H z j = i ∧ j ∈ B.angles z)

def loc : ℕ → Point := Function.invFun Encodable.encode

@[simp] theorem loc_encode (z : Point) : loc (Encodable.encode z) = z :=
  Function.leftInverse_invFun Encodable.encode_injective z

structure Good (B : Batch) (N n : ℕ) (H L : ℝ) : Prop where
  width : Width B.m n H L
  span : ∀ z ∈ B.s, 0 ≤ z.1 ∧ (z.1:ℝ) + 1 ≤ 4*H^2
  box : ∀ z ∈ B.s, Regular N B.m n H L (B.c z) z
  short : ∀ z ∈ B.s, ((B.c z).K:ℝ) ≤ 2*H^2
  valid : ∀ z ∈ B.s, ∀ j ∈ B.angles z,
    ArcData (AngularCount.tau j) (B.c z).x (B.c z).y H (B.c z).a (bias B.sw (B.c z).b)
      B.J (B.scale H z j) j

variable {N D n i j : ℕ} {P : Pair D} {H L C : ℝ}
  {B : Batch} {z : Point} {u : Cell} {tree : Tape.Tree}

def piece (B : Batch) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (H C : ℝ) (i j : ℕ) : Piece where
  tree := tree
  source := (B.active H i j).image Encodable.encode
  terminal := (B.active H i j).biUnion (fun z => (B.c z).cells)
  split := fun k => (loc k).1.toNat
  weight := fun k => C * SourceMass.weight N P (loc k)
  amount := fun k u => if u ∈ (B.c (loc k)).cells then
    charge B.sw N B.m n B.J P H (AngularCount.tau j) (B.c (loc k)) (loc k) u else 0

theorem arc (h : Good B N n H L) (hz : z ∈ B.active H i j) :
    ArcData (AngularCount.tau j) (B.c z).x (B.c z).y H (B.c z).a (bias B.sw (B.c z).b)
      B.J i j := by
  obtain ⟨hz,he,hj⟩ := mem_filter.mp hz
  rw [← he]
  exact h.valid z hz j hj

theorem mass (B : Batch) (N n : ℕ) (P : Pair D) (tree : Tape.Tree) (H C : ℝ) (i j : ℕ) :
    (B.piece N n P tree H C i j).mass =
      C * ∑ z ∈ B.active H i j, SourceMass.weight N P z := by
  simp only [Piece.mass,piece,sum_image Encodable.encode_injective.injOn,loc_encode,mul_sum]

theorem budget (h : Good B N n H L) (hp : eligible N P) (hC : 0 ≤ C) (tree : Tape.Tree)
    (i : ℕ) :
    ∑ j ∈ range (i+1), (B.piece N n P tree H C i j).mass ≤ (15972*C)*H^2 := by
  simp_rw [mass]
  rw [←mul_sum]
  have hw := AngularCount.weighted_by_angle B.s (SourceMass.weight N P)
    (fun _ => H) (fun z => (B.c z).x) (fun z => (B.c z).y) i (range (i+1))
    (fun z _ => SourceMass.nonneg N P z)
  have hr : 0 ≤ 4*H^2-1 := by nlinarith [h.width.H1]
  have hs := SourceMass.total (s:=B.s) hp ⌊4*H^2-1⌋₊ (by linarith [Nat.floor_le hr] : _ ≤ 4*H^2)
    (by
      intro z hz
      obtain ⟨hz0,hz1⟩ := h.span z hz
      refine ⟨hz0,?_⟩
      have hz2 : (z.1.toNat:ℝ) ≤ 4*H^2-1 := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg hz0]
        linarith
      exact (Int.toNat_of_nonneg hz0).symm.le.trans (by exact_mod_cast Nat.le_floor hz2))
  apply le_trans _ ((mul_le_mul_of_nonneg_left hw hC).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ hC
    apply sum_le_sum
    intro j _
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => SourceMass.nonneg N P _)
    exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3)) hC).trans
      (le_of_eq (by ring))

theorem slice (h : Good B N n H L) (hp : eligible N P) (hC : 0 ≤ C) (tree : Tape.Tree)
    (i j k : ℕ) :
    let p := B.piece N n P tree H C i j
    ∑ x ∈ p.source with p.split x = k, p.weight x ≤ 15972*C := by
  dsimp only
  rw [sum_filter]
  simp only [piece,sum_image Encodable.encode_injective.injOn,loc_encode]
  rw [←sum_filter,←mul_sum]
  have hs : ∀ z ∈ (B.active H i j).filter (fun z => z.1.toNat = k), z.1 = (k:ℤ) := by
    intro z hz
    obtain ⟨hz,hk⟩ := mem_filter.mp hz
    rw [← hk,Int.toNat_of_nonneg (h.span z (mem_filter.mp hz).1).1]
  exact (mul_le_mul_of_nonneg_left (SourceMass.slice hp k hs) hC).trans (by linarith : C * 1331 ≤ 15972*C)


def Majorant (n : ℕ) (L C : ℝ) : Prop :=
  ∀ {sw : Bool} {m : ℕ} {H : ℝ}, Width m n H L → ∀ {N D J i j : ℕ} (P : Pair D)
    {t : ℝ} {c : Tile} {z : Point}, Regular N m n H L c z →
    ArcData t c.x c.y H c.a (bias sw c.b) J i j → ∀ u, charge sw N m n J P H t c z u ≤
      Annuli.cost (C * SourceMass.weight N P z) H t (2^i)
        (LocalMass.wide (sign sw) u - hor sw z) (LocalMass.narrow (sign sw) u - ver sw z)
        ((z.1:ℝ) - u.1)

theorem fit (h : Good B N n H L) (hp : eligible N P) (hC : 0 ≤ C)
    (hm : Majorant n L C) (tree : Tape.Tree) (i j : ℕ) :
    Fit N (B.piece N n P tree H C i j) H (2^i) (1/2^j) 8 (15972*C) := by
  refine ⟨fun _ _ => mul_nonneg hC (SourceMass.nonneg _ _ _),?_,slice h hp hC tree i j,?_,?_⟩
  · intro k _ u _
    simp only [piece]
    split
    · exact charge_nn _ _ _ _ _ _ (zero_le_one.trans h.width.H1) _ _ _ _
    · exact le_rfl
  · refine ⟨⌊2*H^2⌋₊,H/2,H/2,sign B.sw,Nat.floor_le (by positivity),(sign_abs _).le,?_⟩
    intro u hu
    obtain ⟨z,hz,hu⟩ := mem_biUnion.mp hu
    have hs := (mem_filter.mp hz).1
    have hb := band_oriented (arc h hz) ((h.box z hs).terminal _ hu)
    exact ⟨hb.1.trans (Nat.le_floor (h.short z hs)),hb.2⟩
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    have hs := (mem_filter.mp hz).1
    have hc := h.box z hs
    have ha := arc h hz
    refine ⟨(B.c z).K,(B.c z).F,2,H,(B.c z).a,(B.c z).b,sign B.sw,hor B.sw z,
      ver B.sw z,geom_oriented ha,RateBand.cube h.width.H1 ?_,?_⟩
    · intro u hu
      apply hc.terminal
      have hn := (mem_filter.mp hu).2
      simp only [piece,loc_encode] at hn
      by_contra hh
      exact hn (ite_eq_right hh)
    intro u _
    have he : (z.1.toNat:ℝ) = (z.1:ℝ) := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (h.span z hs).1]
    simp only [piece,loc_encode,he]
    split
    · exact hm h.width P hc ha u
    · exact Annuli.cost_nn (mul_nonneg hC (SourceMass.nonneg N P z))
        (zero_le_one.trans h.width.H1) ha.valid.ht.le (by positivity) _ _ _

theorem chargedScale (h : Good B N n H L) (hp : eligible N P) (hC : 0 ≤ C)
    (hm : Majorant n L C) (tree : Tape.Tree) (i : ℕ) :
    Scale N i H 8 (15972*C) (B.piece N n P tree H C i) :=
  ⟨fun j _ => fit h hp hC hm tree i j,budget h hp hC tree i⟩

theorem uniform (n : ℕ) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {H : ℝ} {P : Pair D} {B : Batch},
      Good B N n H L → eligible N P → ∀ tree i,
        Scale N i H 8 (15972*C) (B.piece N n P tree H C i) := by
  obtain ⟨C,hC,hm⟩ := bound n hl
  exact ⟨C,hC,fun hg hp => chargedScale hg hp hC.le hm⟩

end Batch
end Charges
