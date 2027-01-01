import GlobalMass
import LocalMass
import IntegerCounts
import Gap

/-! Cost of critical charts. The concrete decomposition into charts
    is a hypothesis. The two mass tests and their sums are proved here. -/
noncomputable section
namespace Critical
open Finset Oscillatory GlobalMass LocalMass

structure Piece where
  tree : Tape.Tree
  terminal : Finset Cell
  source : Finset ℕ
  split : ℕ → ℕ
  weight : ℕ → ℝ
  amount : ℕ → Cell → ℝ

variable {n a b : ℕ} {L H τ D C : ℝ}

def Piece.total (P : Piece) (n : ℕ) :=
  ∑ j ∈ P.source, ∑ x ∈ P.terminal, fraction P.tree n x * P.amount j x

def Piece.mass (P : Piece) := ∑ j ∈ P.source, P.weight j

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

def total (n a : ℕ) (f : ℕ → Piece) :=
  ∑ b ∈ range (a+1), (f b).total n

def constant (D C : ℝ) := 950400*D^2*C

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

/-- A branch in one orientation over all split ranges and curvatures. -/
structure Family where
  J : ℕ
  N : ℕ → ℕ
  scale : ℕ → ℝ
  pieces : ℕ → ℕ → ℕ → Piece

def Family.cost (F : Family) (n : ℕ) :=
  ∑ i ∈ range F.J, ∑ a ∈ range (F.N i), total n a (F.pieces i a)

def Family.valid (F : Family) (n : ℕ) (D C : ℝ) :=
  ∀ i < F.J, 1 ≤ F.scale i ∧ F.scale i ^ 2 ≤ (n:ℝ)/2^i ∧
    ∀ a < F.N i, Scale n a (F.scale i) D C (F.pieces i a)

theorem Family.bound {F : Family} (h : F.valid n D C) (hn : 0 < n)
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

/-- Remaining hypothesis. E covers omitted splits, reproduction errors
    and noncritical charts. The critical contribution needs pointwise
    kernel, support geometry and source budget data, not (11). -/
def Decomposition (n R : ℕ) (D C E : ℝ) : Prop :=
  ∀ P : Realize.Pair n, Comparison.eligible n P → ∀ t : Score.Policy n,
    ∃ f : Fin R → Family, (∀ i, (f i).valid n D C) ∧
      ∑ x ∈ IntegerCounts.domain n, IntegerCounts.h t x * |IntegerCounts.U n P x| ≤
        E*(n:ℝ)^(6/7:ℝ) + ∑ i, (f i).cost n

theorem upper {R : ℕ} {E : ℝ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hc : 0 < C) (he : 0 ≤ E)
    (h : Decomposition n R D C E) :
    Gap.C n ≤ (E + R*(16*constant D C))*(n:ℝ)^(6/7:ℝ) := by
  have h0 : 0 ≤ (E + R*(16*constant D C))*(n:ℝ)^(6/7:ℝ) := by
    unfold constant
    positivity
  rw [Gap.upper_iff hn h0, IntegerCounts.upper_iff _ h0]
  intro P hp t
  obtain ⟨f,hv,hh⟩ := h P hp t
  apply hh.trans
  rw [add_mul,mul_assoc (R:ℝ)]
  apply add_le_add_right
  have h1 := sum_le_sum (s:=univ) (fun i _ => Family.bound (hv i) (by omega) hD hc)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h1

end Critical
