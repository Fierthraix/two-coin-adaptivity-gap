import LongFirst
import CriticalArcs

/-!
Critical arcs when the shorter tape is the second one. The tile, key,
anchor, width, cost and dual frequency data are the same as in the first
orientation. Only the upper length bound uses the complementary split.
-/
noncomputable section
namespace LongFirstArcs
open Localization IntegerCounts Oscillatory Charges Finset
open AlignedCube (L Scale tile tag anchor fiber anchor_mem)
open CriticalArcs (family cost)

section Cube

def Band (N : ℕ) (H : ℝ) (u : Cell) : Prop :=
  u.1 ≤ N ∧ H^2 ≤ (u.1:ℝ) ∧ H^2 ≤ ((N-u.1:ℕ):ℝ) ∧ ((N-u.1:ℕ):ℝ) ≤ 2*H^2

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

variable {N m n : ℕ} {H : ℝ} {c : Tile} {u v : Cell} {z : Point}

theorem Anchored.F_le (h : Anchored N m H c u) : (c.F:ℝ) ≤ 2*H^2 := by
  obtain ⟨v,hv,e⟩ := h.F_at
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
    (m:ℝ)^2 ≤ (z.1:ℝ) ∧ (m:ℝ)^2 ≤ (N:ℝ) - z.1 ∧ (N:ℝ)-z.1+1 ≤ 4*H^2 := by
  obtain ⟨hN,hk,hl,hupper⟩ := h.band u h.mem
  rw [Nat.cast_sub hN] at hl hupper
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
    (hz : z ∈ output (patch c) m n) : 0 ≤ z.1 ∧ z.1 ≤ (N:ℤ) ∧ (N:ℝ)-z.1+1 ≤ 4*H^2 := by
  have hi : z ∈ input (patch c) m n := grow_mono (Nat.le_add_right _ n) hz
  obtain ⟨hk,hl,hr⟩ := h.lengths hs hi
  exact ⟨by exact_mod_cast (sq_nonneg (m:ℝ)).trans hk,
    by exact_mod_cast (sub_nonneg.mp ((sq_nonneg (m:ℝ)).trans hl)),hr⟩

variable {E : Finset Cell} {q d : Point}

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
    (0 ≤ z.1 ∧ z.1 ≤ (N:ℤ) ∧ (N:ℝ)-z.1+1 ≤ 4*H^2) ∧ Regular N m n H (L n) c z ∧ (c.F:ℝ) ≤ 2*H^2 := by
  obtain ⟨hq,hz'⟩ := CubeKey.mem_sources.mp hz
  obtain ⟨u,hu⟩ := ha _ hq
  exact ⟨hu.range hs hz',hu.regular hs hz',hu.F_le⟩

end Cube

open Realize Comparison RateBand Critical

/-- A finite choice of positive critical arcs in either branch on a dyadic split range.
Each active cube has one physical anchor and one frozen pair of rates. -/
structure Admitted (R : Row) (N n : ℕ) : Prop where
  scale : AlignedCube.Scale R.m n R.H
  anchored : ∀ q ∈ R.A, ∃ u, Anchored N R.m R.H (R.c q) u
  key : ∀ q ∈ R.A, ∀ z ∈ patch (R.c q), CubeKey.key R.m z = q
  valid : ∀ q ∈ R.A, ∀ j ∈ R.angles q,
    Annuli.Valid (AngularCount.tau j) (R.c q).x (R.c q).y R.H R.J
  hd : ∀ q ∈ R.A, 1-(R.c q).a-(RateBand.bias R.sw (R.c q).b) = CriticalGeometry.D (R.c q).x (R.c q).y
  he : ∀ q ∈ R.A, (RateBand.bias R.sw (R.c q).b)-(R.c q).a = CriticalGeometry.E (R.c q).x (R.c q).y

variable {R : Row} {N n D J : ℕ} {P : Pair D} {rows : ℕ → Row} {C : ℝ}

theorem Admitted.good (h : Admitted R N n) (d : Point) :
    LongFirst.Good (R.batch n d) N n R.H (AlignedCube.L n) := by
  refine ⟨h.scale.width,?_,?_,?_,?_⟩
  · exact fun _ hz => (at_source h.scale h.anchored hz).1
  · exact fun _ hz => (at_source h.scale h.anchored hz).2.1
  · exact fun _ hz => (at_source h.scale h.anchored hz).2.2
  intro z hz j hj
  have hq := (CubeKey.mem_sources.mp hz).1
  obtain ⟨u,hu⟩ := h.anchored _ hq
  refine ⟨h.valid _ hq j hj,rfl,rfl,hu.ha,?_,h.hd _ hq,h.he _ hq⟩
  have hb : ((R.batch n d).c z).b ∈ Set.Icc (0:ℝ) 1 := hu.hb
  unfold RateBand.bias
  split
  · exact ⟨by linarith [hb.2],by linarith [hb.1]⟩
  · exact hb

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
  obtain ⟨C,hC,hb⟩ := LongFirst.uniform n (AlignedCube.L_nonneg n)
  let B := 16 * Critical.constant 8 (15972*C)
  have hB : 0 < B := by unfold B Critical.constant; positivity
  refine ⟨(((2*(7*n)+1)^3:ℕ):ℝ)*B,by positivity,?_⟩
  intro N D J P rows hN hp h tree
  apply (to_family h P tree C).trans
  have one (d : Point) : (family rows J N n P tree C d).cost N ≤ B * (N:ℝ)^((6:ℝ)/7) := by
    apply LongFirst.family_bound (D:=8) (C:=15972*C) _ hN (by norm_num) (by positivity)
    intro i hi
    obtain ⟨ha,hg⟩ := h i hi
    exact ⟨ha.scale.one,hg,fun a _ => hb (ha.good d) hp tree a⟩
  apply (sum_le_sum (fun d _ => one d)).trans
  rw [sum_const,nsmul_eq_mul,offsets_card,←mul_assoc]

end LongFirstArcs
