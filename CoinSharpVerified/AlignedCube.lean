import Charges
import CubeKey

/-! A lattice cube of terminals, with rates frozen at a single physical cell.
The shorter tape determines the width, while the second tape may be much longer. -/
noncomputable section
namespace AlignedCube
open Localization IntegerCounts Oscillatory Charges Finset

def L (n : ℕ) : ℝ := 100*((n:ℝ)+1)

structure Scale (m n : ℕ) (H : ℝ) : Prop where
  n5 : 5 ≤ n
  large : 100*((n:ℝ)+1) ≤ H
  lo : H ≤ 4*m
  hi : 2*(m:ℝ) ≤ H

def Band (N : ℕ) (H : ℝ) (u : Cell) : Prop :=
  u.1 ≤ N ∧ H^2 ≤ (u.1:ℝ) ∧ H^2 ≤ ((N-u.1:ℕ):ℝ) ∧ (u.1:ℝ) ≤ 2*H^2

/-- A single anchor, membership in the dyadic range, and attained length bounds. -/
structure Anchored (N m : ℕ) (H : ℝ) (c : Tile) (u : Cell) : Prop where
  mem : u ∈ c.cells
  common : ∀ v ∈ c.cells, CubeKey.key m (embed v) = CubeKey.key m (embed u)
  band : ∀ v ∈ c.cells, Band N H v
  ha : c.a ∈ Set.Icc 0 1
  hb : c.b ∈ Set.Icc 0 1
  a : c.a = (u.2.1:ℝ)/u.1
  b : c.b = (u.2.2:ℝ)/((N-u.1:ℕ):ℝ)
  K : ∀ v ∈ c.cells, v.1 ≤ c.K
  F : ∀ v ∈ c.cells, N-v.1 ≤ c.F
  K_at : ∃ v ∈ c.cells, v.1 = c.K
  F_at : ∃ v ∈ c.cells, N-v.1 = c.F

def tile (N : ℕ) (s : Finset Cell) (u : Cell) (x y : ℝ) : Tile :=
  ⟨x, y, (u.2.1:ℝ)/u.1, (u.2.2:ℝ)/((N-u.1:ℕ):ℝ), s.sup Prod.fst,
    s.sup (fun v => N-v.1), s⟩

variable {N m n : ℕ} {H : ℝ} {c : Tile} {u v : Cell} {z : Point}

theorem L_nonneg (n : ℕ) : 0 ≤ L n := by unfold L; positivity

theorem Scale.floor (hn : 5 ≤ n) (hH : 100*((n:ℝ)+1) ≤ H) :
    Scale ⌊H/2⌋₊ n H := by
  refine ⟨hn,hH,?_,?_⟩
  · linarith [Nat.lt_floor_add_one (H/2),Nat.cast_nonneg (α:=ℝ) n]
  · linarith [Nat.floor_le (show 0 ≤ H/2 by linarith [Nat.cast_nonneg (α:=ℝ) n])]

theorem Scale.one (hs : Scale m n H) : 1 ≤ H := by
  linarith [hs.large,Nat.cast_nonneg (α:=ℝ) n]

theorem Scale.width (hs : Scale m n H) : Width m n H (L n) := by
  have hm : (0:ℝ) < m := by linarith [hs.one,hs.lo]
  exact ⟨hs.n5,by exact_mod_cast hm,hs.one,hs.lo,L_nonneg n⟩

theorem Anchored.K_le (h : Anchored N m H c u) : (c.K:ℝ) ≤ 2*H^2 := by
  obtain ⟨v,hv,e⟩ := h.K_at
  rw [← e]
  exact (h.band v hv).2.2.2

/-- Build the cube data from a finite terminal set and any physical anchor.
Only the anchor needs the two empirical counts to be valid. -/
theorem ofTile {s : Finset Cell} (hu : u ∈ s) (hp : u ∈ cells N)
    (hk : ∀ v ∈ s, CubeKey.key m (embed v) = CubeKey.key m (embed u))
    (hb : ∀ v ∈ s, Band N H v) (x y : ℝ) : Anchored N m H (tile N s u x y) u := by
  have hi : u.2.1 ≤ u.1 ∧ u.2.2 ≤ N-u.1 := by
    simp only [cells,mem_filter,mem_product,mem_range] at hp
    omega
  have hrate {i k : ℕ} (h : i ≤ k) : (i:ℝ) / k ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rcases Nat.eq_zero_or_pos k with he|he
    · simp [he]
    · exact (div_le_one (by exact_mod_cast he : 0 < (k:ℝ))).mpr (by exact_mod_cast h)
  refine ⟨hu,hk,hb,hrate hi.1,hrate hi.2,rfl,rfl,fun v hv => le_sup (f:=Prod.fst) hv,
    fun v hv => le_sup (f:=fun t : Cell => N-t.1) hv,
    ?_,?_⟩
  · obtain ⟨v,hv,e⟩ := exists_mem_eq_sup s (show s.Nonempty from ⟨u,hu⟩) Prod.fst
    exact ⟨v,hv,e.symm⟩
  · obtain ⟨v,hv,e⟩ := exists_mem_eq_sup s (show s.Nonempty from ⟨u,hu⟩)
      (fun t : Cell => N-t.1)
    exact ⟨v,hv,e.symm⟩

private theorem coords {x y : Point} {r : ℕ} (h : x-y ∈ offsets r) :
    |(x.1:ℝ)-y.1| ≤ r ∧ |(x.2.1:ℝ)-y.2.1| ≤ r ∧ |(x.2.2:ℝ)-y.2.2| ≤ r := by
  simp only [offsets,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub] at h
  simp only [abs_le]
  exact_mod_cast h

private theorem error {i j k l a w : ℝ} (he : j = a*l) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hi : |i-j| ≤ w) (hk : |k-l| ≤ w) : |i-a*k| ≤ 2*w := by
  have h := abs_add_le (i-j) (-(a*(k-l)))
  rw [abs_neg,abs_mul,abs_of_nonneg ha.1, show i-j+-(a*(k-l)) = i-a*k by rw [he];ring] at h
  rw [two_mul]
  exact h.trans (add_le_add hi ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hk))

theorem Anchored.errors {r : ℕ} (h : Anchored N m H c u) (hh : 1 ≤ H)
    (hz : z - embed u ∈ offsets r) :
    |(z.2.1:ℝ) - c.a*z.1| ≤ 2*r ∧ |(z.2.2:ℝ) - c.b*((N:ℝ)-z.1)| ≤ 2*r := by
  obtain ⟨hN, hk, hl, _⟩ := h.band u h.mem
  have hp := sq_pos_of_pos (zero_lt_one.trans_le hh)
  have h₁ : (u.2.1:ℝ) = c.a * u.1 := by
    rw [h.a,div_mul_cancel₀ _ (hp.trans_le hk).ne']
  have h₂ : (u.2.2:ℝ) = c.b * ((N:ℝ)-u.1) := by
    rw [h.b,← Nat.cast_sub hN,div_mul_cancel₀ _ (hp.trans_le hl).ne']
  have hd := coords hz
  simp only [embed,Int.cast_natCast] at hd
  refine ⟨error h₁ h.ha hd.2.1 hd.1,error h₂ h.hb hd.2.2 ?_⟩
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact hd.1

private theorem empirical {i k a : ℝ} (hs : Scale m n H) (hk : H^2 ≤ k)
    (hi : |i - a*k| ≤ 2*m) : H * |i/k - a| ≤ 2 := by
  have hp := zero_lt_one.trans_le hs.one
  have hkp := (sq_pos_of_pos hp).trans_le hk
  rw [div_sub' hkp.ne',mul_comm k a,abs_div,abs_of_pos hkp,← mul_div_assoc,div_le_iff₀ hkp]
  apply (mul_le_mul_of_nonneg_left (hi.trans hs.hi) hp.le).trans
  nlinarith [sq_nonneg H]

theorem Anchored.terminal (h : Anchored N m H c u) (hs : Scale m n H)
    (hv : v ∈ c.cells) : RateBand.Terminal N c.K c.F H c.a c.b v := by
  obtain ⟨hN,hk,hl,_⟩ := h.band v hv
  have hclose (w) (hw : w ∈ c.cells) : |(w.1:ℝ)-v.1| ≤ m := by
    have hh := (coords (CubeKey.near hs.width.m0
      ((h.common w hw).trans (h.common v hv).symm))).1
    simpa only [embed,Int.cast_natCast] using hh
  have he := h.errors hs.one (CubeKey.near hs.width.m0 (h.common v hv))
  simp only [embed,Int.cast_natCast,← Nat.cast_sub hN] at he
  refine ⟨hN,hk,hl,h.K v hv,h.F v hv,?_,?_,empirical hs hk he.1,empirical hs hl he.2⟩
  · obtain ⟨w,hw,e⟩ := h.K_at
    rw [← e]
    linarith [(abs_le.mp (hclose w hw)).2,hs.hi,hs.one]
  · obtain ⟨w,hw,e⟩ := h.F_at
    rw [← e,Nat.cast_sub (h.band w hw).1,Nat.cast_sub hN]
    linarith [(abs_le.mp (hclose w hw)).1,hs.hi,hs.one]

theorem Anchored.near (h : Anchored N m H c u) (hs : Scale m n H)
    (hz : z ∈ input (patch c) m n) :
    z - embed u ∈ offsets ((8*n+1)*m) := by
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_grow.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have h₁ := CubeKey.near hs.width.m0 (h.common v hv)
  have h₂ := offsets_add h₁ hw
  rw [add_sub_right_comm]
  apply offsets_mono _ h₂
  unfold radius
  nlinarith [Nat.mul_le_mul_left n hs.width.m0]

/-- The full enlarged input stays far from either tape boundary. -/
theorem Anchored.lengths (h : Anchored N m H c u) (hs : Scale m n H)
    (hz : z ∈ input (patch c) m n) :
    (m:ℝ)^2 ≤ (z.1:ℝ) ∧ (m:ℝ)^2 ≤ (N:ℝ) - z.1 ∧ (z.1:ℝ)+1 ≤ 4*H^2 := by
  obtain ⟨hN,hk,hl,hupper⟩ := h.band u h.mem
  rw [Nat.cast_sub hN] at hl
  have he := (coords (h.near hs hz)).1
  simp only [embed,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat] at he
  have hp := hs.one
  have hm : (m:ℝ) ≤ H/2 := by linarith [hs.hi]
  have h₀ := Nat.cast_nonneg (α:=ℝ) m
  have hn : 8*(n:ℝ)+1 ≤ H := by linarith [hs.large,Nat.cast_nonneg (α:=ℝ) n]
  have hd : (8*(n:ℝ)+1)*m ≤ H*(H/2) :=
    mul_le_mul hn hm h₀ (by linarith)
  have hsq := pow_le_pow_left₀ h₀ hm 2
  obtain ⟨hlow,hhigh⟩ := abs_le.mp (he.trans hd)
  exact ⟨by linarith [sq_nonneg H],by linarith [sq_nonneg H],by nlinarith⟩

theorem Anchored.aligned (h : Anchored N m H c u) (hs : Scale m n H)
    (hz : z ∈ input (patch c) m n) : Aligned N c.a c.b m (L n) z := by
  have hb : 2*(((8*n+1)*m:ℕ):ℝ) ≤ L n * m := by
    unfold L
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨hk,hl,_⟩ := h.lengths hs hz
  obtain ⟨hi,hj⟩ := h.errors hs.one (h.near hs hz)
  exact ⟨hk,hl,hi.trans hb,hj.trans hb⟩

theorem Anchored.regular (h : Anchored N m H c u) (hs : Scale m n H)
    (hz : z ∈ output (patch c) m n) : Regular N m n H (L n) c z :=
  ⟨hz,fun _ hy => h.aligned hs hy,fun _ hv => h.terminal hs hv⟩

theorem Anchored.range (h : Anchored N m H c u) (hs : Scale m n H)
    (hz : z ∈ output (patch c) m n) : 0 ≤ z.1 ∧ (z.1:ℝ)+1 ≤ 4*H^2 := by
  have hi : z ∈ input (patch c) m n := grow_mono (Nat.le_add_right _ n) hz
  obtain ⟨hk,_,hr⟩ := h.lengths hs hi
  exact ⟨by exact_mod_cast (sq_nonneg (m:ℝ)).trans hk,hr⟩

/-! Canonical partition and displacement indexing for a finite dyadic band. -/

def tag (m : ℕ) (v : Cell) := CubeKey.key m (embed v)
def fiber (m : ℕ) (E : Finset Cell) (q : Point) := E.filter (fun v => tag m v = q)

def anchor (m : ℕ) (E : Finset Cell) (q : Point) : Cell :=
  if h : (fiber m E q).Nonempty then h.choose else 0

variable {E : Finset Cell} {q d : Point}

theorem anchor_mem (hq : q ∈ E.image (tag m)) : anchor m E q ∈ fiber m E q := by
  obtain ⟨v,hv,he⟩ := mem_image.mp hq
  have h : (fiber m E q).Nonempty := ⟨v,mem_filter.mpr ⟨hv,he⟩⟩
  rw [anchor,dite_eq_left h]
  exact h.choose_spec

theorem ofFiber (hp : E ⊆ cells N) (hb : ∀ v ∈ E, Band N H v)
    (hq : q ∈ E.image (tag m)) (x y : ℝ) :
    Anchored N m H (tile N (fiber m E q) (anchor m E q) x y) (anchor m E q) := by
  have ha := anchor_mem hq
  obtain ⟨hu,he⟩ := mem_filter.mp ha
  exact ofTile ha (hp hu)
    (fun _ h => (mem_filter.mp h).2.trans he.symm)
    (fun _ h => hb _ (mem_filter.mp h).1) _ _

/-- All properties used by the source budget for a fixed displacement.
The two chart coordinates can be chosen separately for every cube. -/
theorem at_source {A : Finset Point} {T : Point → Tile}
    (hs : Scale m n H) (ha : ∀ q ∈ A, ∃ u, Anchored N m H (T q) u)
    (hz : z ∈ CubeKey.sources m A (fun q => output (patch (T q)) m n) d) :
    let c := T (CubeKey.key m z + d)
    (0 ≤ z.1 ∧ (z.1:ℝ)+1 ≤ 4*H^2) ∧ Regular N m n H (L n) c z ∧ (c.K:ℝ) ≤ 2*H^2 := by
  obtain ⟨hq,hz'⟩ := CubeKey.mem_sources.mp hz
  obtain ⟨u,hu⟩ := ha _ hq
  exact ⟨hu.range hs hz',hu.regular hs hz',hu.K_le⟩

theorem sum_fibers {M : Type*} [AddCommMonoid M] (m : ℕ) (E : Finset Cell) (f : Cell → M) :
    (∑ v ∈ E, f v) = ∑ q ∈ E.image (tag m), ∑ v ∈ fiber m E q, f v :=
  CubeKey.sum_cubes m E embed f

theorem patch_key (m : ℕ) (E : Finset Cell) (q : Point) (u : Cell) (x y : ℝ) :
    ∀ z ∈ patch (tile N (fiber m E q) u x y), CubeKey.key m z = q := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hv).2

end AlignedCube
