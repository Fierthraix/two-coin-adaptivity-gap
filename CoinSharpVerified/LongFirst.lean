import Batch
import TapeExchange

/-!
The critical mass test when the second tape controls the split scale.

Only square counting is performed on the exchanged tree. The frequency
coordinates, sheared rectangles, kernels and source splits stay in the
original orientation. This keeps the constants in Critical.Scale unchanged
and permits the full range of shears |σ| ≤ 1.
-/
noncomputable section
namespace LongFirst
open Oscillatory Finset
open GlobalMass (index cover index_mem error size longitudinal)
open TapeSymmetry (exchange exchangeTree exchange_invol exchange_fraction)
open Critical (Piece total constant Family)
open LocalMass

section
variable {n K : ℕ} {H U V A B σ : ℝ}

theorem second_square {R : ℝ} (A B : ℝ) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (n:ℝ)) (E : Finset Cell)
    (hs : ∀ k i j, (k,i,j) ∈ E →
      n-k ≤ K ∧ H^2 ≤ (k:ℝ) ∧ H^2 ≤ ((n-k:ℕ):ℝ) ∧
        |(i:ℝ)/k-A| ≤ R/H ∧ |(j:ℝ)/((n-k:ℕ):ℝ)-B| ≤ R/H)
    (t : Tape.Tree) :
    (∑ x ∈ E, fraction t n x) ≤ 3300*R^2*n := by
  have hk (x : Cell) (hx : x ∈ E) : x.1 ≤ n := by
    have h := (hs x.1 x.2.1 x.2.2 hx).2.2.1
    by_contra! hu
    rw [Nat.sub_eq_zero_of_le hu.le,Nat.cast_zero] at h
    linarith only [h,one_le_pow₀ hH (n:=2)]
  have hinj : Set.InjOn (exchange n) E := by
    intro x hx y hy he
    rw [← exchange_invol x (hk x hx),← exchange_invol y (hk y hy),he]
  have he : ∑ x ∈ E, fraction t n x =
      ∑ y ∈ E.image (exchange n), fraction (exchangeTree t) n y := by
    rw [sum_image hinj]
    exact sum_congr rfl fun x hx => (exchange_fraction x (hk x hx) t).symm
  rw [he]
  apply sumGlobalSquare B A hR hH hK hn
  intro k i j hz
  obtain ⟨⟨k',i',j'⟩,hx,hx'⟩ := mem_image.mp hz
  change (n-k',j',i') = (k,i,j) at hx'
  simp only [Prod.mk.injEq] at hx'
  obtain ⟨rfl,rfl,rfl⟩ := hx'
  have hu : k' ≤ n := hk _ hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hs k' i' j' hx
  rw [Nat.sub_sub_self hu]
  exact ⟨h₀,h₂,h₁,h₄,h₃⟩

def Band (K n : ℕ) (H U V A B σ : ℝ) (x : Cell) : Prop :=
  let k := x.1
  let u := H*((x.2.1:ℝ)/k) - A
  let v := H*((x.2.2:ℝ)/((n-k:ℕ):ℝ)) - B - σ*u
  n-k ≤ K ∧ H^2 ≤ (k:ℝ) ∧ H^2 ≤ ((n-k:ℕ):ℝ) ∧ |u| ≤ U ∧ |v| ≤ V

theorem sheared (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (n:ℝ)) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hs : |σ| ≤ 1)
    (t : Tape.Tree) (E : Finset Cell) (hb : ∀ x ∈ E, Band K n H U V A B σ x) :
    (∑ x ∈ E, fraction t n x) ≤ 118800 * U * V * n := by
  let u := fun x : Cell => H*((x.2.1:ℝ)/x.1) - A
  let v := fun x : Cell => H*((x.2.2:ℝ)/((n-x.1:ℕ):ℝ)) - B - σ*u x
  let j := fun x => (index U (u x),index V (v x))
  have hm (x) (hx : x ∈ E) : j x ∈ cover U ×ˢ cover V :=
    mem_product.mpr ⟨index_mem (hb x hx).2.2.2.1,index_mem (hb x hx).2.2.2.2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hw : 0 < H := by linarith
  calc
    _ ≤ ∑ _ ∈ cover U ×ˢ cover V, 3300*(2:ℝ)^2*n := by
      apply sum_le_sum
      rintro ⟨a,b⟩ _
      apply second_square ((A + (a-U))/H) ((B + (b-V) + σ*(a-U))/H)
        (by norm_num) hH hK hn
      intro k i l hx
      obtain ⟨hy,hj⟩ := mem_filter.mp hx
      obtain ⟨hk,hl,hr,ha,hb'⟩ := hb _ hy
      have e := error ha
      have f := error hb'
      change |u (k,i,l) - (index U (u (k,i,l)) - U)| ≤ 1 at e
      change |v (k,i,l) - (index V (v (k,i,l)) - V)| ≤ 1 at f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
      have he := (mul_le_mul hs e (abs_nonneg _) (by norm_num)).trans (le_of_eq (one_mul _))
      rw [← abs_mul] at he
      refine ⟨hk,hl,hr,?_,?_⟩
      · rw [le_div_iff₀ hw,← abs_of_pos hw,← abs_mul,abs_of_pos hw]
        unfold u at e
        simp only at e
        rw [sub_mul,div_mul_cancel₀ _ hw.ne']
        apply abs_le.mpr
        obtain ⟨e1,e2⟩ := abs_le.mp e
        constructor <;> linarith
      · rw [le_div_iff₀ hw,← abs_of_pos hw,← abs_mul,abs_of_pos hw]
        rw [sub_mul,div_mul_cancel₀ _ hw.ne']
        unfold v at f
        simp only at f
        apply abs_le.mpr
        obtain ⟨e1,e2⟩ := abs_le.mp he
        obtain ⟨f1,f2⟩ := abs_le.mp f
        constructor <;> linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
      have hp : 0 ≤ U := by linarith
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul (size hu) (size hv) (by positivity) (by positivity)) (by positivity)).trans
      exact le_of_eq (by ring)

/-- A sheared rate band of the critical dimensions, sampled against
    source masses bounded at each split. C controls the total source
    mass per split even when sources repeat across cubes. -/
theorem globalCost {L τ D C : ℝ} (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (n:ℝ))
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hl : 1 ≤ L) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlt : 1 ≤ L*τ) (hs : |σ| ≤ 1) (hc : 0 ≤ C)
    (t : Tape.Tree) (E : Finset Cell) (S : Finset ℕ)
    (split : ℕ → ℕ) (s : ℕ → ℝ) (v : ℕ → Cell → ℝ)
    (hb : ∀ x ∈ E, Band K n H (D*L^2/τ) (D*(L*τ)^2) A B σ x)
    (h : ∀ k, ∑ j ∈ S with split j = k, s j ≤ C)
    (hv : ∀ j ∈ S, ∀ x ∈ E, v j x ≤
        s j * AtomSum.ker (L^2/τ) ((split j:ℝ)-x.1) / (H^2*τ*L)) :
    (∑ j ∈ S, ∑ x ∈ E, fraction t n x * v j x) ≤
      (475200*D^2*C*n/H^2)*L^6*(1/τ)/L := by
  have hh : 0 < H := by linarith
  have hl' : 0 < L := by linarith
  have hr : 1 ≤ L^2/τ := (one_le_div ht).mpr (ht'.trans (one_le_pow₀ hl))
  have hu : 1 ≤ D*L^2/τ := by
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le hD hr
  have hv' : 1 ≤ D*(L*τ)^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hlt)
  rw [sum_comm]
  have hg := sheared hK hn hH hu hv' hs t E hb
  apply le_trans _ ((mul_le_mul_of_nonneg_right hg
    (show 0 ≤ C*(4*(L^2/τ))/(H^2*τ*L) by positivity)).trans (le_of_eq ?_))
  swap
  · field_simp
    ring
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg t n x)
  apply (sum_le_sum (fun j hj => hv j hj x hx)).trans
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (longitudinal S split s hr hc h _) (by positivity)

variable {a b : ℕ} {L τ D C : ℝ}

/-- The amplitude includes the scaled source mass and kernel constant.
    The index j may encode a source location, cube, orientation and band.
    At any j, the nonzero entries lie in a single admissible cube. -/
structure Fit (n : ℕ) (P : Piece) (H L τ D C : ℝ) : Prop where
  pos : ∀ j ∈ P.source, 0 ≤ P.weight j
  nn : ∀ j ∈ P.source, ∀ x ∈ P.terminal, 0 ≤ P.amount j x
  slice : ∀ k, ∑ j ∈ P.source with P.split j = k, P.weight j ≤ C
  rate : ∃ (K : ℕ) (A B σ : ℝ), (K:ℝ) ≤ 2*H^2 ∧ |σ| ≤ 1 ∧
    ∀ x ∈ P.terminal, Band K n H (D*L^2/τ) (D*(L*τ)^2) A B σ x
  kernel : ∀ j ∈ P.source, ∃ (K F : ℕ) (d T p q s u v : ℝ),
    Geometry d T p q (D*H) τ s ∧
    Cube n K F d T p q (P.terminal.filter (fun x => P.amount j x ≠ 0)) ∧
    ∀ x ∈ P.terminal, P.amount j x ≤
       (P.weight j * AtomSum.ker (L^2/τ) ((P.split j:ℝ)-x.1) / (H^2*τ*L)) /
        (1+|wide s x-u|/H+|narrow s x-v|/(H*τ))^5

variable {P : Piece}

theorem Fit.total_nn (h : Fit n P H L τ D C) : 0 ≤ P.total n :=
  sum_nonneg fun j hj => sum_nonneg fun x hx =>
    mul_nonneg (fractionNonneg _ _ _) (h.nn j hj x hx)

theorem Fit.global (h : Fit n P H L τ D C) (hn : H^2 ≤ (n:ℝ))
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hl : 1 ≤ L) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlt : 1 ≤ L*τ) (hc : 0 ≤ C) :
    P.total n ≤ (475200*D^2*C*n/H^2)*L^6*(1/τ)/L := by
  obtain ⟨K,A,B,σ,hK,hs,hb⟩ := h.rate
  apply globalCost hK hn hH hD hl ht ht' hlt hs hc P.tree P.terminal P.source
    P.split P.weight P.amount hb h.slice
  intro j hj x hx
  obtain ⟨_,_,_,_,_,_,s,u,v,_,_,he⟩ := h.kernel j hj
  apply (he x hx).trans
  have hp := h.pos j hj
  have h0 : 0 < H := by linarith
  have h1 : 0 < L := by linarith
  apply div_le_self (by unfold AtomSum.ker; positivity)
  apply one_le_pow₀
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem Fit.localCost (h : Fit n P H L τ D C) (hH : 0 < H) (hD : 1 ≤ D)
    (hl : 0 < L) (ht : 0 < τ) :
    P.total n ≤ 19440*D^2/L * P.mass := by
  unfold Piece.total Piece.mass
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨K,F,d,T,p,q,s,u,v,hg,hc,he⟩ := h.kernel j hj
  let E := P.terminal.filter (fun x => P.amount j x ≠ 0)
  have h0 : (∑ x ∈ E, fraction P.tree n x * P.amount j x) =
      ∑ x ∈ P.terminal, fraction P.tree n x * P.amount j x :=
    sum_filter_of_ne (fun x _ hn hx => hn (by rw [hx,mul_zero]))
  rw [← h0]
  have hw := h.pos j hj
  have hz := LocalMass.tail hg hc hH (le_mul_of_one_le_left hH.le hD) u v P.tree
  apply le_trans _ ((mul_le_mul_of_nonneg_left hz
    (show 0 ≤ P.weight j/(H^2*τ*L) by positivity)).trans (le_of_eq ?_))
  swap
  · field_simp
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  apply le_trans (mul_le_mul_of_nonneg_left
    (he x (mem_filter.mp hx).1) (fractionNonneg _ _ _))
  rw [show ∀ (r w z m : ℝ), r * (w/z/m) = w/z*(r/m) by intros; ring]
  apply mul_le_mul_of_nonneg_right _ (by
    have := fractionNonneg P.tree n x
    positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right hw (AtomSum.ker_le (by positivity) _)

/-- Pointwise majorization, geometry, per-split mass, and total mass. -/
structure Scale (n a : ℕ) (H D C : ℝ) (f : ℕ → Piece) : Prop where
  pieces : ∀ b ≤ a, Fit n (f b) H (2^a) (1/2^b) D C
  budget : ∑ b ∈ range (a+1), (f b).mass ≤ C*H^2

/-- Local and global bounds (11), now with the angular sum included. -/
theorem Scale.both {f : ℕ → Piece} (h : Scale n a H D C f) (hH : 1 ≤ H)
    (hn : H^2 ≤ n) (hD : 1 ≤ D) (hc : 0 < C) :
    0 ≤ total n a f ∧ total n a f ≤ constant D C*H^2 / 2^a ∧
    total n a f ≤ (constant D C*n/H^2) * (2^a)^6 := by
  have hp : 0 < H := by linarith
  refine ⟨sum_nonneg (fun b hb => (h.pieces b (Nat.le_of_lt_succ (mem_range.mp hb))).total_nn),?_,?_⟩
  · unfold total
    calc
      _ ≤ ∑ b ∈ range (a+1), 19440*D^2/2^a * (f b).mass := by
        apply sum_le_sum
        intro b hb
        exact (h.pieces b (Nat.le_of_lt_succ (mem_range.mp hb))).localCost hp hD
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left h.budget (by positivity)).trans
        unfold constant
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [show 0 ≤ D^2*C*H^2 by positivity]
  · let B := (475200*D^2*C*n/H^2)*(2^a)^6
    have ht (b : ℕ) (hb : b ≤ a) : (f b).total n ≤ B * 2^b / 2^a := by
      have ha : (2:ℝ)^b ≤ (2:ℝ)^a := pow_le_pow_right₀ (by norm_num) hb
      apply ((h.pieces b hb).global hn hH hD (one_le_pow₀ (by norm_num))
        (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
        (by rw [← mul_div_assoc,mul_one]; exact (one_le_div (by positivity)).mpr ha) hc.le).trans
      simp [B]
    apply (Dyadic.angular a B (by unfold B; positivity) _ ht).trans
    exact le_of_eq (by unfold B constant; ring)

def valid (F : Family) (n : ℕ) (D C : ℝ) :=
  ∀ i < F.J, 1 ≤ F.scale i ∧ F.scale i ^ 2 ≤ (n:ℝ)/2^i ∧
    ∀ a < F.N i, Scale n a (F.scale i) D C (F.pieces i a)

theorem family_bound {F : Family} (h : valid F n D C) (hn : 0 < n)
    (hD : 1 ≤ D) (hc : 0 < C) :
    F.cost n ≤ 16*constant D C*(n:ℝ)^(6/7:ℝ) := by
  let m := fun i => if i < F.J then F.scale i ^ 2 else (n:ℝ)/2^i
  let f := fun i a => if i < F.J ∧ a < F.N i then total n a (F.pieces i a) else 0
  have h0 : 0 < constant D C := by
    have : 0 < D := by linarith
    unfold constant
    positivity
  have hm (i) : 0 < m i := by
    unfold m
    split
    next hi => exact pow_pos (by linarith [(h i hi).1]) _
    next => positivity
  have hm' (i) : m i ≤ (n:ℝ)/2^i := by
    unfold m
    split
    next hi => exact (h i hi).2.1
    next => exact le_rfl
  have hboth (i a) : 0 ≤ f i a ∧ f i a ≤ constant D C*m i / 2^a ∧
      f i a ≤ (constant D C*n/m i) * (2^a)^6 := by
    unfold f
    split
    next hi =>
      obtain ⟨h1,h2,h3⟩ := h i hi.1
      have h4 := h2.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
      rw [show m i = F.scale i ^ 2 by exact ite_eq_left hi.1]
      exact (h3 a hi.2).both h1 h4 hD hc
    next =>
      have := hm i
      exact ⟨le_rfl,by positivity,by positivity⟩
  apply le_trans _ (Dyadic.critical f m h0 (by positivity : 0 < (n:ℝ))
    hm hm' (fun i a => (hboth i a).1) (fun i a => (hboth i a).2.1)
    (fun i a => (hboth i a).2.2) F.N F.J)
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro a ha
  exact le_of_eq (ite_eq_left (And.intro (mem_range.mp hi) (mem_range.mp ha))).symm

end

open Localization Comparison Realize IntegerCounts RateBand Charges
open Charges.Batch (mass Majorant piece loc loc_encode)

variable {N D n i j : ℕ} {P : Pair D} {H L C : ℝ}
  {B : Batch} {z : Point} {u : Cell} {tree : Tape.Tree}

/-- Long-first batches only need the reflected upper bound for
the source split. All deletions still act on the original lattice. -/
structure Good (B : Batch) (N n : ℕ) (H L : ℝ) : Prop where
  width : Width B.m n H L
  span : ∀ z ∈ B.s, 0 ≤ z.1 ∧ z.1 ≤ (N:ℤ) ∧ (N:ℝ)-(z.1:ℝ)+1 ≤ 4*H^2
  box : ∀ z ∈ B.s, Regular N B.m n H L (B.c z) z
  short : ∀ z ∈ B.s, ((B.c z).F:ℝ) ≤ 2*H^2
  valid : ∀ z ∈ B.s, ∀ j ∈ B.angles z,
    ArcData (AngularCount.tau j) (B.c z).x (B.c z).y H (B.c z).a (bias B.sw (B.c z).b)
      B.J (B.scale H z j) j

theorem source_total (hp : eligible N P) (hH : 1 ≤ H) {s : Finset Point}
    (hs : ∀ z ∈ s, z.1 ≤ (N:ℤ) ∧ (N:ℝ)-(z.1:ℝ)+1 ≤ 4*H^2) :
    ∑ z ∈ s, SourceMass.weight N P z ≤ 5324 * H^2 := by
  let R := ⌊4*H^2-1⌋₊
  let I := Icc ((N:ℤ)-R) (N:ℤ)
  have hr : (R:ℝ)+1 ≤ 4*H^2 := by
    unfold R
    linarith only [Nat.floor_le (show 0 ≤ 4*H^2-1 by nlinarith)]
  have hm : ∀ z ∈ s, z.1 ∈ I := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := hs z hz
    have hh : (((N:ℤ)-z.1).toNat:ℝ) ≤ 4*H^2-1 := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h₁)]
      push_cast
      linarith
    have : ((N:ℤ)-z.1).toNat ≤ R := Nat.le_floor hh
    exact mem_Icc.mpr ⟨by omega,h₁⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun z : Point => z.1) hm]
  apply (sum_le_sum (g:=fun _ => (1331:ℝ)) ?_).trans
  · rw [sum_const,nsmul_eq_mul,show I.card = R+1 by
      rw [show I = Icc ((N:ℤ)-R) (N:ℤ) from rfl,Int.card_Icc]; omega]
    push_cast
    linarith only [hr]
  intro k _
  exact SourceMass.slice hp k (fun _ hz => (mem_filter.mp hz).2)

theorem arc (h : Good B N n H L) (hz : z ∈ B.active H i j) :
    ArcData (AngularCount.tau j) (B.c z).x (B.c z).y H (B.c z).a (bias B.sw (B.c z).b)
      B.J i j := by
  obtain ⟨hz,he,hj⟩ := mem_filter.mp hz
  rw [← he]
  exact h.valid z hz j hj

theorem budget (h : Good B N n H L) (hp : eligible N P) (hC : 0 ≤ C) (tree : Tape.Tree)
    (i : ℕ) :
    ∑ j ∈ range (i+1), (B.piece N n P tree H C i j).mass ≤ (15972*C)*H^2 := by
  simp_rw [mass]
  rw [←mul_sum]
  have hw := AngularCount.weighted_by_angle B.s (SourceMass.weight N P)
    (fun _ => H) (fun z => (B.c z).x) (fun z => (B.c z).y) i (range (i+1))
    (fun z _ => SourceMass.nonneg N P z)
  have hs := source_total (s:=B.s) hp h.width.H1 (fun z hz => (h.span z hz).2)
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
    exact ⟨((h.box z hs).terminal _ hu).2.2.2.2.1.trans (Nat.le_floor (h.short z hs)),hb.2⟩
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

end LongFirst
