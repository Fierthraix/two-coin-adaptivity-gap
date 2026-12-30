import Reconstruction
import Comparison
import Oscillatory

/-!
Integer lattice formulation of adaptive and fixed total variation.
N is the toss budget, D controls grid size independently. We normalize by
the maximum fixed TV after putting the conventional factor 1/2 into the
signed grid weights, giving unit mass at the maximizing split.
-/
noncomputable section
namespace IntegerCounts
open Realize Comparison Localization Finset

variable {D N k i j : ℕ}

/-- Positive precisely when at least one split has positive TV. -/
def best (N : ℕ) (P : Pair D) : ℝ :=
  (range (N+1)).sup' ⟨0, mem_range.mpr (by omega)⟩ (fixed N P)

theorem best_at (N : ℕ) (P : Pair D) : ∃ k ≤ N, best N P = fixed N P k := by
  obtain ⟨k,hk,he⟩ := exists_mem_eq_sup'
    (show (range (N+1)).Nonempty from ⟨0, mem_range.mpr (by omega)⟩) (fixed N P)
  exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), he⟩

theorem fixed_le (P : Pair D) (hk : k ≤ N) : fixed N P k ≤ best N P :=
  le_sup' (fixed N P) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem best_pos {P : Pair D} (hp : eligible N P) : 0 < best N P := by
  obtain ⟨k,hk,he⟩ := hp
  exact he.trans_le (fixed_le P hk)

theorem eligible_iff {P : Pair D} : eligible N P ↔ 0 < best N P := by
  refine ⟨best_pos, fun h => ?_⟩
  obtain ⟨k,hk,he⟩ := best_at N P
  exact ⟨k,hk,he ▸ h⟩

abbrev Sites (D : ℕ) := Idx D × Idx D

def bias₁ (P : Pair D) (x : Sites D) : ℝ := P.x x.1
def bias₂ (P : Pair D) (x : Sites D) : ℝ := P.x x.2

def coeff (N : ℕ) (P : Pair D) (x : Sites D) : ℝ :=
  (P.μ x.1 x.2 - P.ν x.1 x.2) / (2 * best N P)

/-- The normalized signed source array on all integer triples. -/
def U (N : ℕ) (P : Pair D) : Arr :=
  counts N (bias₁ P) (bias₂ P) (coeff N P)

/-- The full deletion equation holds at every integer pair of count indices. -/
theorem deletion (P : Pair D) {x : Point} (hk : 1 ≤ x.1) (hl : x.1 ≤ N) :
    Deletion N (U N P) x :=
  counts_deletion _ _ _ hk hl

def embed (x : Oscillatory.Cell) : Point := (x.1, x.2.1, x.2.2)
def natCell (x : Point) : Oscillatory.Cell := (x.1.toNat, x.2.1.toNat, x.2.2.toNat)

theorem nat_embed (x : Oscillatory.Cell) : natCell (embed x) = x := by
  simp [natCell,embed]

theorem embed_inj : Function.Injective embed :=
  Function.LeftInverse.injective nat_embed

def physical (N : ℕ) (x : Point) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ N ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ x.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ N-x.1

instance (N : ℕ) (x : Point) : Decidable (physical N x) := by
  unfold physical
  infer_instance

theorem embed_nat {x : Point} (hx : physical N x) : embed (natCell x) = x := by
  simp only [physical] at hx
  simp [natCell,embed,Int.toNat_of_nonneg hx.1,Int.toNat_of_nonneg hx.2.2.1,
    Int.toNat_of_nonneg hx.2.2.2.2.1]

theorem embed_physical {x : Oscillatory.Cell} :
    physical N (embed x) ↔ x ∈ Oscillatory.cells N := by
  simp only [physical,embed,Oscillatory.cells,mem_filter,mem_product,mem_range]
  omega

theorem U_nat (P : Pair D) (hk : k ≤ N) (i j : ℕ) :
    U N P (embed (k,i,j)) =
      Oscillatory.countWeight (Score.diff P) N (k,i,j) / (2 * best N P) := by
  unfold U
  rw [show embed (k,i,j) = ((k:ℤ),(i:ℤ),(j:ℤ)) from rfl,
    counts_nat _ _ _ k i (N-k) j (by omega)]
  simp only [Tape.signedCounts, Tape.bino, Fintype.sum_prod_type, bias₁, bias₂, coeff,
    Oscillatory.countWeight, Score.diff, law, word, ← sum_sub_distrib, mul_sum, sum_div]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

theorem U_zero (P : Pair D) {x : Point} (hx : ¬physical N x) : U N P x = 0 := by
  unfold physical at hx
  unfold U counts
  split
  next h =>
    have hj : x.1.toNat < x.2.1.toNat ∨ N-x.1.toNat < x.2.2.toNat := by omega
    rcases hj with hi|hj <;>
      simp [Tape.signedCounts, Tape.bino, Nat.choose_eq_zero_of_lt (by assumption)]
  next => rfl

theorem abs_U {P : Pair D} (hp : eligible N P) (hk : k ≤ N) (i j : ℕ) :
    |U N P (embed (k,i,j))| =
      Oscillatory.countWeight (Score.tv P) N (k,i,j) / best N P := by
  rw [U_nat P hk, abs_div, abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) (best_pos hp))]
  simp only [Oscillatory.countWeight, Score.tv, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  ring

/-- Fixed TV expansion for arbitrary grid size D and toss budget N. -/
theorem fixed_expansion (P : Pair D) (N k : ℕ) :
    fixed N P k = ∑ i ∈ range (k+1), ∑ j ∈ range (N-k+1),
      Oscillatory.countWeight (Score.tv P) N (k,i,j) := by
  unfold fixed Score.cost
  rw [Oscillatory.rollFormula, sum_div]
  apply sum_congr rfl
  intro i _
  rw [Oscillatory.rollFormula, mul_sum, sum_div]
  apply sum_congr rfl
  intro j _
  simp only [Oscillatory.countWeight, Score.tv]
  ring

def slice (N k : ℕ) : Finset Point :=
  (range (k+1) ×ˢ range (N-k+1)).image (fun ij => embed (k,ij))

theorem slice_sum (N k : ℕ) (f : Arr) :
    ∑ x ∈ slice N k, f x = ∑ i ∈ range (k+1), ∑ j ∈ range (N-k+1), f (embed (k,i,j)) := by
  have h : Function.Injective (fun ij : ℕ × ℕ => embed (k,ij)) :=
    fun _ _ he => (Prod.mk.inj (embed_inj he)).2
  rw [slice, sum_image (Set.injOn_of_injective h), sum_product]

theorem slice_norm {P : Pair D} (hp : eligible N P) (hk : k ≤ N) :
    ∑ x ∈ slice N k, |U N P x| = fixed N P k / best N P := by
  rw [slice_sum, fixed_expansion, sum_div]
  simp_rw [abs_U hp hk, sum_div]

theorem max_slice {P : Pair D} (hp : eligible N P) :
    ∃ k ≤ N, ∑ x ∈ slice N k, |U N P x| = 1 := by
  obtain ⟨k,hk,he⟩ := best_at N P
  exact ⟨k,hk,by rw [slice_norm hp hk, ← he, div_self (best_pos hp).ne']⟩

theorem slice_mem {x : Point} (hx : physical N x) (hk : x.1 = (k:ℤ)) :
    x ∈ slice N k := by
  refine mem_image.mpr ⟨(natCell x).2, ?_, ?_⟩
  · simp only [mem_product,mem_range,natCell]
    unfold physical at hx
    omega
  · have he : k = (natCell x).1 := by simp [natCell,hk]
    rw [he]
    exact embed_nat hx

/-- Exactly the source hypothesis of Localization.per_split, even for
    negative split coordinates or a finite set containing nonphysical cells. -/
theorem unit_mass {P : Pair D} (hp : eligible N P)
    (k : ℤ) (s : Finset Point) (hs : ∀ x ∈ s, x.1 = k) :
    ∑ x ∈ s, |U N P x| ≤ 1 := by
  have he : ∑ x ∈ s with physical N x, |U N P x| = ∑ x ∈ s, |U N P x| := by
    apply sum_filter_of_ne
    intro x _ hx
    by_contra hn
    exact hx (by rw [U_zero P hn, abs_zero])
  let j := min N k.toNat
  have hj : j ≤ N := min_le_left _ _
  have hsub : s.filter (physical N) ⊆ slice N j := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    apply slice_mem h2
    have hk := hs x h1
    unfold j
    unfold physical at h2
    omega
  rw [← he]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
  rw [slice_norm hp hj, div_le_iff₀ (best_pos hp), one_mul]
  exact fixed_le P hj

/-- A set meeting at most K specified split coordinates costs at most K. -/
theorem mass_by_splits {P : Pair D} (hp : eligible N P) (s : Finset Point)
    (K : Finset ℤ) (hK : ∀ x ∈ s, x.1 ∈ K) :
    ∑ x ∈ s, |U N P x| ≤ K.card := by
  have h (k : ℤ) : ∑ x ∈ s with x.1 = k, |U N P x| ≤ 1 :=
    unit_mass hp k _ (fun _ hx => (mem_filter.mp hx).2)
  have hh := sum_le_sum (s := K) (fun k _ => h k)
  simp only [sum_filter, sum_const, nsmul_eq_mul, mul_one] at hh
  rw [sum_comm] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro x hx
  simp [hK x hx]

/-- No separate derivative-source mass assumption remains for a localized
    power at a fixed split. -/
theorem power_unit_mass {P : Pair D} (hp : eligible N P) (s : Finset Point)
    {l : ℤ} {n : ℕ} {f : Arr} {a b H A L : ℝ}
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hf : ∀ x ∈ s, Jet H x n f A)
    (hy : ∀ x ∈ s, Near n x (Aligned N a b H L))
    (hl : ∀ x ∈ s, x.1 = l) :
    H^n * ∑ x ∈ s, |power (weights a b) n (fun y => f y * U N P y) x| ≤
      constant n L A * (2*(n:ℝ)+1)^3 := by
  simpa only [mul_one, U] using per_split (bias₁ P) (bias₂ P) (coeff N P) s
    hH hL hA ha hb hf hy hl (unit_mass hp)

/-- Physical count triples as integer points. -/
def domain (N : ℕ) : Finset Point := (Oscillatory.cells N).image embed

theorem domain_iff (x : Point) : x ∈ domain N ↔ physical N x := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact embed_physical.mpr hy
  · intro hx
    refine mem_image.mpr ⟨natCell x, embed_physical.mp ?_, embed_nat hx⟩
    rwa [embed_nat hx]

/-- Zero extension of the policy's fraction of successful word pairs. -/
def h (t : Score.Policy N) : Arr := fun x =>
  if physical N x then Oscillatory.fraction (Oscillatory.toTree t) N (natCell x) else 0

theorem h_zero (t : Score.Policy N) {x : Point} (hx : ¬physical N x) : h t x = 0 :=
  ite_eq_right hx

theorem h_nn (t : Score.Policy N) (x : Point) : 0 ≤ h t x := by
  unfold h
  split
  · exact Oscillatory.fractionNonneg _ _ _
  · exact le_rfl

theorem h_le (t : Score.Policy N) (x : Point) : h t x ≤ 1 := by
  unfold h
  split
  · exact Oscillatory.fractionLeOne _ _ _
  · exact zero_le_one

theorem h_embed (t : Score.Policy N) {x : Oscillatory.Cell} (hx : x ∈ Oscillatory.cells N) :
    h t (embed x) = Oscillatory.fraction (Oscillatory.toTree t) N x := by
  rw [h, ite_eq_left (embed_physical.mpr hx), nat_embed]

theorem adaptive_expansion (P : Pair D) (t : Score.Policy N) :
    adaptive P t = ∑ x ∈ Oscillatory.cells N, Oscillatory.fraction (Oscillatory.toTree t) N x *
      Oscillatory.countWeight (Score.tv P) N x :=
  (Oscillatory.weightedLeaves (Score.tv P) N t 0 0 0 0 (by omega)).symm

/-- The transcript-to-fixed TV ratio is exactly the weighted absolute
    normalized source mass from §1 of SharpUpper.md. No equality D=N is
    required between grid size and toss budget. -/
theorem adaptive_ratio {P : Pair D} (hp : eligible N P) (t : Score.Policy N) :
    adaptive P t / best N P = ∑ x ∈ domain N, h t x * |U N P x| := by
  rw [adaptive_expansion, sum_div, domain, sum_image (Set.injOn_of_injective embed_inj)]
  apply sum_congr rfl
  rintro ⟨k,i,j⟩ hx
  have hk : k ≤ N := by
    simp only [Oscillatory.cells,mem_filter,mem_product,mem_range] at hx
    omega
  rw [h_embed t hx, abs_U hp hk, mul_div_assoc]

theorem weighted_split {P : Pair D} (hp : eligible N P) (t : Score.Policy N)
    (l : ℤ) (s : Finset Point) (hs : ∀ x ∈ s, x.1 = l) :
    ∑ x ∈ s, h t x * |U N P x| ≤ 1 := by
  apply le_trans _ (unit_mass hp l s hs)
  exact sum_le_sum fun x _ => mul_le_of_le_one_left (abs_nonneg _) (h_le t x)

theorem bound_by_splits {P : Pair D} (hp : eligible N P) (t : Score.Policy N)
    (s : Finset Point) (K : Finset ℤ) (hK : ∀ x ∈ s, x.1 ∈ K) :
    ∑ x ∈ s, h t x * |U N P x| ≤ K.card := by
  apply le_trans _ (mass_by_splits hp s K hK)
  exact sum_le_sum fun x _ => mul_le_of_le_one_left (abs_nonneg _) (h_le t x)

/-- This is equivalent to the original upper bound on the supremum.
    The specialization to D=N uses the existing grid reduction. -/
theorem upper_iff (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Upper N B ↔ ∀ P : Pair N, eligible N P → ∀ t : Score.Policy N,
      ∑ x ∈ domain N, h t x * |U N P x| ≤ B := by
  rw [gridSuffices]
  constructor
  · intro H P hp t
    obtain ⟨k,hk,he⟩ := H P hp t
    rw [← adaptive_ratio hp t, div_le_iff₀ (best_pos hp)]
    exact he.trans (mul_le_mul_of_nonneg_left (fixed_le P hk) hB)
  · intro H P hp t
    obtain ⟨k,hk,he⟩ := best_at N P
    refine ⟨k,hk,?_⟩
    rw [← he, ← div_le_iff₀ (best_pos hp), adaptive_ratio hp t]
    exact H P hp t

theorem elementary_upper (N : ℕ) : Upper N (N+1:ℝ) := by
  apply (upper_iff N (by positivity)).mpr
  intro P hp t
  let K := Icc (0:ℤ) (N:ℤ)
  have hK (x : Point) (hx : x ∈ domain N) : x.1 ∈ K := by
    have hx' := (domain_iff x).mp hx
    exact mem_Icc.mpr ⟨hx'.1,hx'.2.1⟩
  apply (bound_by_splits hp t _ K hK).trans
  simp [K,Int.card_Icc]

/-! Oscillatory's strip and square estimates on finite sets of lattice points. -/

def project (N : ℕ) (s : Finset Point) : Finset Oscillatory.Cell :=
  (s.filter (physical N)).image natCell

theorem project_mem {s : Finset Point} {x : Oscillatory.Cell} (hx : x ∈ project N s) :
    embed x ∈ s ∧ physical N (embed x) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have h1 := mem_filter.mp hy
  rwa [embed_nat h1.2]

theorem project_sum (s : Finset Point) (t : Score.Policy N) :
    ∑ x ∈ s, h t x =
    ∑ y ∈ project N s, Oscillatory.fraction (Oscillatory.toTree t) N y := by
  have he : ∑ x ∈ s with physical N x, h t x = ∑ x ∈ s, h t x := by
    apply sum_filter_of_ne
    intro x _ hx
    by_contra hn
    exact hx (h_zero t hn)
  have hinj : Set.InjOn natCell ↑(s.filter (physical N)) := by
    intro x hx y hy heq
    have H := congrArg embed heq
    rwa [embed_nat (mem_filter.mp hx).2, embed_nat (mem_filter.mp hy).2] at H
  rw [← he, project, sum_image hinj]
  apply sum_congr rfl
  intro x hx
  exact ite_eq_left (mem_filter.mp hx).2

theorem global_square (s : Finset Point) (t : Score.Policy N)
    {K : ℕ} {R H : ℝ} (a b : ℝ) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hK : (K:ℝ) ≤ 2*H^2) (hn : H^2 ≤ (N:ℝ))
    (hs : ∀ x ∈ s, physical N x →
      x.1 ≤ (K:ℤ) ∧ H^2 ≤ (x.1:ℝ) ∧ H^2 ≤ (N:ℝ)-x.1 ∧
      |(x.2.1:ℝ)/x.1-a| ≤ R/H ∧ |(x.2.2:ℝ)/((N:ℝ)-x.1)-b| ≤ R/H) :
    ∑ x ∈ s, h t x ≤ 3300*R^2*N := by
  rw [project_sum]
  apply Oscillatory.sumGlobalSquare a b hR hH hK hn
  intro k i j hx
  obtain ⟨hy,hz⟩ := project_mem hx
  have h1 := hs _ hy hz
  have hk : k ≤ N := by
    unfold physical embed at hz
    simp only at hz
    omega
  simpa only [embed, Int.cast_natCast, Int.ofNat_le, Nat.cast_sub hk] using h1

theorem local_strips (s : Finset Point) (t : Score.Policy N)
    (K L : ℕ) (D T p q W Z A B : ℝ)
    (hD : 1 ≤ D) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hs : ∀ x ∈ s, physical N x →
      Oscillatory.driftStrip K D T p W A x.1.toNat x.2.1.toNat ∧
      Oscillatory.driftStrip L D T q Z B (N-x.1.toNat) x.2.2.toNat) :
    ∑ x ∈ s, h t x ≤ 324*(W+D+Real.sqrt (p*T))*(Z+D+Real.sqrt (q*T)) := by
  rw [project_sum]
  apply Oscillatory.sumLocalStrips N K L D T p q W Z A B hD hT hp hq hW hZ
  intro k i j hx
  obtain ⟨hy,hz⟩ := project_mem hx
  simpa only [embed,Int.toNat_natCast] using hs _ hy hz

/-- Even a support enlargement crossing the boundary has total normalized
    source mass at most N+1. -/
theorem global_mass {P : Pair D} (hp : eligible N P) (s : Finset Point) :
    ∑ y ∈ s, |U N P y| ≤ (N:ℝ)+1 := by
  have he : ∑ x ∈ s with physical N x, |U N P x| = ∑ x ∈ s, |U N P x| := by
    apply sum_filter_of_ne
    intro x _ hx
    by_contra hn
    exact hx (by rw [U_zero P hn, abs_zero])
  rw [← he]
  have hs (x : Point) (hx : x ∈ s.filter (physical N)) :
      x.1 ∈ Icc (0:ℤ) (N:ℤ) :=
    mem_Icc.mpr ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩
  apply (mass_by_splits hp _ _ hs).trans
  simp [Int.card_Icc]

section Fourier
open MeasureTheory
open Reconstruction

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Local reduction to the kernel test for the actual transcript policy,
    with the enlarged source mass absorbed in a budget-dependent error.
    Here m is the integer spatial scale and n the power, distinct from N. -/
theorem local_kernel_test {P : Pair D} (hp : eligible N P) (t : Score.Policy N)
    (C : Reconstruction.Chart) (s : Finset Point) {m n : ℕ}
    {a b L S B : ℝ} {M : Torus → ℂ}
    (hS : 0 ≤ S) (hm : 0 < m) (hL : 0 ≤ L)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hy : ∀ y ∈ input s m n, Aligned N a b m L y)
    (hM : AEStronglyMeasurable M) (hB : ∀ z, ‖M z‖ ≤ B)
    (h1 : ∀ z, S * ‖symbol (character C z) (weights a b)‖ ≤ 1 → M z = 1) :
    ∑ x ∈ s, h t x * |U N P x| ≤
      (s.card:ℝ) * ((B+1) * ((S/m)^n * (constant n L (2^n) * (2*(n:ℝ)+1)^3 *
        ((N:ℝ)+1)))) +
      ∑ y ∈ output s m n, |mask m n s y * U N P y| *
        ∑ x ∈ s, h t x * ‖kernel C M (x-y)‖ := by
  apply (localized_kernel_test C (bias₁ P) (bias₂ P) (coeff N P) s hS hm hL ha hb hy
    hM hB h1 (h t) (fun x _ => h_nn t x)).trans
  have hA := constant_nn n hL (by positivity : (0:ℝ) ≤ 2^n)
  have hBp := (norm_nonneg _).trans (hB 0)
  have hh : ∑ x ∈ s, h t x ≤ (s.card:ℝ) := by
    simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul s (h t) 1
      (fun x _ => h_le t x)
  apply add_le_add_left
  apply mul_le_mul hh _ (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left (global_mass hp _) (by positivity)

end Fourier


/-- A finite cover can overlap. The omitted split coordinates K cost at
    most their cardinality, and arbitrary upper bounds on the remaining
    boxes add without any factor for multiplicity. -/
theorem adaptive_cover {P : Pair D} (hp : eligible N P) (t : Score.Policy N)
    (K : Finset ℤ) (I : Finset ℕ) (box : ℕ → Finset Point) (cost : ℕ → ℝ)
    (cover : ∀ x, physical N x → x.1 ∉ K → ∃ r ∈ I, x ∈ box r)
    (bounds : ∀ r ∈ I, ∑ x ∈ box r, h t x * |U N P x| ≤ cost r) :
    adaptive P t / best N P ≤ K.card + ∑ r ∈ I, cost r := by
  let A := (domain N).filter (fun x => x.1 ∉ K)
  have choose_one (x : Point) : ∃ r, x ∈ A → r ∈ I ∧ x ∈ box r := by
    by_cases hx : x ∈ A
    · obtain ⟨hx,hk⟩ := mem_filter.mp hx
      obtain ⟨r,hr,he⟩ := cover x ((domain_iff _).mp hx) hk
      exact ⟨r,fun _ => ⟨hr,he⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose idBox hbox using choose_one
  rw [adaptive_ratio hp t, ← sum_filter_add_sum_filter_not (domain N) (fun x => x.1 ∈ K)]
  apply add_le_add
  · exact bound_by_splits hp t _ K (fun _ hx => (mem_filter.mp hx).2)
  have maps : ∀ x ∈ A, idBox x ∈ I := fun x hx => (hbox x hx).1
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro r hr
  apply le_trans _ (bounds r hr)
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => mul_nonneg (h_nn t x) (abs_nonneg _))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [← he]
  exact (hbox x hx).2

end IntegerCounts

