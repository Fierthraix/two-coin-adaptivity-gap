import IntegerCounts
import EndMass
import TapeExchange

/-! Symmetries of signed tape arrays and adaptive terminal fractions.
A single-tape complement uses separate copies of the common bias grid,
with one copy reflected. No scaling of the signed law is needed. -/
noncomputable section
namespace TapeSymmetry
open Realize Comparison IntegerCounts Oscillatory Finset

variable {D N i j k : ℕ} {x : Cell} {P : Pair D}


theorem valid (hx : x ∈ cells N) : x.1 ≤ N ∧ x.2.1 ≤ x.1 ∧ x.2.2 ≤ N-x.1 := by
  simp only [cells,mem_filter,mem_product,mem_range] at hx
  omega

def exchangePair (P : Pair D) : Pair D where
  x := P.x
  bounds := P.bounds
  μ i j := P.μ j i
  ν i j := P.ν j i
  posμ i j := P.posμ j i
  posν i j := P.posν j i
  sumμ := sum_comm.trans P.sumμ
  sumν := sum_comm.trans P.sumν
  rows := P.cols
  cols := P.rows

theorem exchange_diff (P : Pair D) (a b c d : ℕ) :
    Score.diff (exchangePair P) c d a b = Score.diff P a b c d := by
  have ht (w : Grid D) : law P.x (fun i j => w j i) c d a b = law P.x w a b c d := by
    rw [law,sum_comm,law]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  exact congrArg₂ (· - ·) (ht P.μ) (ht P.ν)

theorem exchange_weight (P : Pair D) (x : Cell) (hx : x.1 ≤ N) :
    countWeight (Score.diff (exchangePair P)) N (exchange N x) =
      countWeight (Score.diff P) N x := by
  simp only [countWeight,exchange,Nat.sub_sub_self hx,exchange_diff]
  rw [mul_comm (↑((N-x.1).choose x.2.2):ℝ)]

theorem exchange_fixed (P : Pair D) (hk : k ≤ N) :
    fixed N (exchangePair P) (N-k) = fixed N P k := by
  rw [fixed_expansion,fixed_expansion,Nat.sub_sub_self hk,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [countWeight,Score.tv,Nat.sub_sub_self hk,exchange_diff]
  rw [mul_comm (↑((N-k).choose j):ℝ)]

theorem exchange_best (N : ℕ) (P : Pair D) : best N (exchangePair P) = best N P := by
  apply le_antisymm
  · obtain ⟨k,hk,he⟩ := best_at N (exchangePair P)
    have hh := exchange_fixed P (show N-k ≤ N by omega)
    rw [Nat.sub_sub_self hk] at hh
    exact he.le.trans (hh.le.trans (fixed_le P (by omega)))
  · obtain ⟨k,hk,he⟩ := best_at N P
    rw [he,← exchange_fixed P hk]
    exact fixed_le _ (by omega)

theorem exchange_eligible (hp : eligible N P) : eligible N (exchangePair P) := by
  rwa [eligible_iff,exchange_best,← eligible_iff]

theorem exchange_U (P : Pair D) (x : Cell) (hx : x.1 ≤ N) :
    U N (exchangePair P) (embed (exchange N x)) = U N P (embed x) := by
  rcases x with ⟨k,i,j⟩
  have h := exchange_weight P (k,i,j) hx
  rw [exchange,U_nat _ (Nat.sub_le _ _),U_nat P hx,exchange_best]
  exact congrArg (· / (2*best N P)) h

def reflect (f : Bool) (p : ℝ) := if f then 1-p else p
def heads (f : Bool) (k i : ℕ) := if f then k-i else i

theorem reflect_bounds (f : Bool) {p : ℝ} (hp : 1/4 ≤ p ∧ p ≤ 3/4) :
    1/4 ≤ reflect f p ∧ reflect f p ≤ 3/4 := by
  cases f
  · exact hp
  · simp only [reflect,ite_true]
    constructor <;> linarith [hp.1,hp.2]

theorem reflect_word (f : Bool) (p : ℝ) (hi : i ≤ k) :
    word (reflect f p) (heads f k i) (k-heads f k i) = word p i (k-i) := by
  cases f
  · rfl
  · simp [word,reflect,heads,Nat.sub_sub_self hi,mul_comm]

theorem heads_choose (f : Bool) (hi : i ≤ k) :
    k.choose (heads f k i) = k.choose i := by
  cases f
  · rfl
  · exact Nat.choose_symm hi

theorem heads_sum (f : Bool) (k : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ range (k+1), F (heads f k i)) = ∑ i ∈ range (k+1), F i := by
  cases f
  · rfl
  · simpa only [heads,ite_true,Nat.add_sub_cancel] using sum_range_reflect F (k+1)

/-- The upper-right block is the only occupied block. The same grid
indexes the pair of laws, as required by Realize.Pair. -/
def copies (D : ℕ) : Idx D ⊕ Idx D ≃ Idx (D+1+D) := finSumFinEquiv

def block (w : Grid D) : Idx D ⊕ Idx D → Idx D ⊕ Idx D → ℝ
  | .inl i, .inr j => w i j
  | _, _ => 0

def padded (w : Grid D) : Grid (D+1+D) := fun i j =>
  block w ((copies D).symm i) ((copies D).symm j)

def biases (P : Pair D) (f g : Bool) : Row (D+1+D) := fun i =>
  Sum.elim (fun j => reflect f (P.x j)) (fun j => reflect g (P.x j)) ((copies D).symm i)

theorem padded_nn {w : Grid D} (h : ∀ i j, 0 ≤ w i j) :
    ∀ i j, 0 ≤ padded w i j := by
  intro i j
  unfold padded
  cases (copies D).symm i <;> cases (copies D).symm j <;> simp [block,h]

theorem total_copy (F : Idx (D+1+D) → ℝ) :
    (∑ i, F i) = ∑ i, F (copies D (.inl i)) + ∑ i, F (copies D (.inr i)) := by
  rw [← (copies D).sum_comp F,Fintype.sum_sum_type]

theorem padded_sum (w : Grid D) :
    (∑ i, ∑ j, padded w i j) = ∑ i, ∑ j, w i j := by
  simp only [total_copy,padded,Equiv.symm_apply_apply,block,sum_const_zero,add_zero,zero_add]

def flipPair (f g : Bool) (P : Pair D) : Pair (D+1+D) where
  x := biases P f g
  bounds := by
    intro i
    unfold biases
    cases (copies D).symm i <;> exact reflect_bounds _ (P.bounds _)
  μ := padded P.μ
  ν := padded P.ν
  posμ := padded_nn P.posμ
  posν := padded_nn P.posν
  sumμ := (padded_sum _).trans P.sumμ
  sumν := (padded_sum _).trans P.sumν
  rows := by
    intro i
    rw [total_copy,total_copy]
    unfold padded
    cases (copies D).symm i <;> simp [block,P.rows]
  cols := by
    intro j
    rw [total_copy,total_copy]
    unfold padded
    cases (copies D).symm j <;> simp [block,P.cols]

theorem padded_law (P : Pair D) (f g : Bool) (w : Grid D) (a b c d : ℕ) :
    law (biases P f g) (padded w) a b c d =
      ∑ i, ∑ j, w i j * word (reflect f (P.x i)) a b * word (reflect g (P.x j)) c d := by
  simp only [law,total_copy,padded,biases,Equiv.symm_apply_apply,block,
    Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,zero_add]

def flip (N : ℕ) (f g : Bool) (x : Cell) : Cell :=
  (x.1,heads f x.1 x.2.1,heads g (N-x.1) x.2.2)

theorem flip_diff (f g : Bool) (P : Pair D) (hi : i ≤ k) (hj : j ≤ N-k) :
    Score.diff (flipPair f g P) (heads f k i) (k-heads f k i)
      (heads g (N-k) j) (N-k-heads g (N-k) j) =
    Score.diff P i (k-i) j (N-k-j) := by
  simp only [Score.diff,flipPair,padded_law,reflect_word f _ hi,reflect_word g _ hj]
  rfl

theorem flip_weight (f g : Bool) (P : Pair D) (hi : i ≤ k) (hj : j ≤ N-k) :
    countWeight (Score.diff (flipPair f g P)) N (flip N f g (k,i,j)) =
      countWeight (Score.diff P) N (k,i,j) := by
  simp only [countWeight,flip,heads_choose f hi,heads_choose g hj,flip_diff f g P hi hj]

theorem flip_fixed (f g : Bool) (P : Pair D) (N k : ℕ) :
    fixed N (flipPair f g P) k = fixed N P k := by
  rw [fixed_expansion,fixed_expansion,← heads_sum f k]
  apply sum_congr rfl
  intro i hi
  rw [← heads_sum g (N-k)]
  apply sum_congr rfl
  intro j hj
  have h₁ : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have h₂ : j ≤ N-k := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [countWeight,Score.tv,heads_choose f h₁,heads_choose g h₂,flip_diff f g P h₁ h₂]

theorem flip_best (f g : Bool) (N : ℕ) (P : Pair D) :
    best N (flipPair f g P) = best N P := by
  rw [best,best,funext (flip_fixed f g P N)]

theorem flip_eligible (f g : Bool) (hp : eligible N P) :
    eligible N (flipPair f g P) := by
  rwa [eligible_iff,flip_best,← eligible_iff]

theorem flip_U (f g : Bool) (P : Pair D) (hx : x ∈ cells N) :
    U N (flipPair f g P) (embed (flip N f g x)) = U N P (embed x) := by
  rcases x with ⟨k,i,j⟩
  obtain ⟨hk,hi,hj⟩ := valid hx
  have hh := flip_weight (N:=N) f g P hi hj
  rw [flip,U_nat _ hk,U_nat P hk,flip_best]
  exact congrArg (· / (2*best N P)) hh

theorem flip_mem (f g : Bool) (hx : x ∈ cells N) : flip N f g x ∈ cells N := by
  cases f <;> cases g <;>
    simp only [cells,mem_filter,mem_product,mem_range,flip,heads,ite_true,
      Bool.false_eq_true,ite_false] at hx ⊢ <;> omega

theorem flip_invol (f g : Bool) (hx : x ∈ cells N) :
    flip N f g (flip N f g x) = x := by
  obtain ⟨_,hi,hj⟩ := valid hx
  cases f <;> cases g <;> simp [flip,heads,Nat.sub_sub_self hi,Nat.sub_sub_self hj]

def flipTree (f g : Bool) (t : Tape.Tree) : Tape.Tree :=
  let t' := if g then EndMass.mirror t else t
  if f then exchangeTree (EndMass.mirror (exchangeTree t')) else t'

theorem fraction_first (hx : x ∈ cells N) (t : Tape.Tree) :
    fraction (exchangeTree (EndMass.mirror (exchangeTree t))) N (flip N true false x) =
      fraction t N x := by
  obtain ⟨hk,hi,hj⟩ := valid hx
  have h₁ := exchange_mem hx
  have h₂ : EndMass.flip N (exchange N x) ∈ cells N := flip_mem false true h₁
  have he : flip N true false x = exchange N (EndMass.flip N (exchange N x)) := by
    simp [exchange,EndMass.flip,flip,heads,Nat.sub_sub_self hk]
  rw [he,exchange_fraction _ (valid h₂).1,EndMass.mirror_fraction _ (valid h₁).2.2,
    exchange_fraction x hk]

theorem flip_fraction (f g : Bool) (hx : x ∈ cells N) (t : Tape.Tree) :
    fraction (flipTree f g t) N (flip N f g x) = fraction t N x := by
  cases f <;> cases g
  · rfl
  · exact EndMass.mirror_fraction x (valid hx).2.2 t
  · exact fraction_first hx t
  · exact (fraction_first (flip_mem false true hx) (EndMass.mirror t)).trans
      (EndMass.mirror_fraction x (valid hx).2.2 t)

/-- Exchange first when the first flag is true. The second and third flags
then complement the new first and second tapes respectively. -/
abbrev Orientation := Bool × Bool × Bool

def orient (N : ℕ) (o : Orientation) (x : Cell) :=
  flip N o.2.1 o.2.2 (if o.1 then exchange N x else x)

def orientPair (o : Orientation) (P : Pair D) : Pair (D+1+D) :=
  flipPair o.2.1 o.2.2 (if o.1 then exchangePair P else P)

def orientTree (o : Orientation) (t : Tape.Tree) : Tape.Tree :=
  flipTree o.2.1 o.2.2 (if o.1 then exchangeTree t else t)

theorem orient_mem (o : Orientation) (hx : x ∈ cells N) : orient N o x ∈ cells N := by
  apply flip_mem
  split
  · exact exchange_mem hx
  · exact hx

theorem orient_inj (N : ℕ) (o : Orientation) : Set.InjOn (orient N o) ↑(cells N) := by
  intro x hx y hy he
  have h (z : Cell) (hz : z ∈ cells N) :
      flip N o.2.1 o.2.2 (orient N o z) = if o.1 then exchange N z else z := by
    apply flip_invol
    split
    · exact exchange_mem hz
    · exact hz
  have h₀ := congrArg (flip N o.2.1 o.2.2) he
  rw [h x hx,h y hy] at h₀
  split at h₀
  · rw [← exchange_invol x (valid hx).1,← exchange_invol y (valid hy).1,h₀]
  · exact h₀

theorem orient_best (o : Orientation) (N : ℕ) (P : Pair D) :
    best N (orientPair o P) = best N P := by
  rw [orientPair,flip_best]
  split
  · exact exchange_best N P
  · rfl

theorem orient_eligible (o : Orientation) (hp : eligible N P) :
    eligible N (orientPair o P) := by
  rwa [eligible_iff,orient_best,← eligible_iff]

theorem orient_U (o : Orientation) (P : Pair D) (hx : x ∈ cells N) :
    U N (orientPair o P) (embed (orient N o x)) = U N P (embed x) := by
  rw [orientPair,orient]
  split
  · exact (flip_U _ _ _ (exchange_mem hx)).trans (exchange_U P x (valid hx).1)
  · exact flip_U _ _ _ hx

theorem orient_fraction (o : Orientation) (hx : x ∈ cells N) (t : Tape.Tree) :
    fraction (orientTree o t) N (orient N o x) = fraction t N x := by
  rw [orientTree,orient]
  split
  · exact (flip_fraction _ _ (exchange_mem hx) _).trans (exchange_fraction x (valid hx).1 t)
  · exact flip_fraction _ _ hx _

def mass (N : ℕ) (P : Pair D) (t : Tape.Tree) (E : Finset Cell) :=
  ∑ x ∈ E, fraction t N x * |U N P (embed x)|

theorem orient_mass (o : Orientation) (P : Pair D) (t : Tape.Tree)
    {E : Finset Cell} (he : E ⊆ cells N) :
    mass N (orientPair o P) (orientTree o t) (E.image (orient N o)) = mass N P t E := by
  rw [mass,mass,sum_image ((orient_inj N o).mono he)]
  exact sum_congr rfl fun x hx => by rw [orient_fraction o (he hx),orient_U o P (he hx)]

theorem mass_mono (P : Pair D) (t : Tape.Tree) {E G : Finset Cell} (he : E ⊆ G) :
    mass N P t E ≤ mass N P t G :=
  sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => mul_nonneg (fractionNonneg _ _ _) (abs_nonneg _))

/-- An orientation may be chosen separately at each terminal. The eight
resulting estimates each involve just one transformed law and one tree. -/
theorem cover (P : Pair D) (t : Tape.Tree) {E : Finset Cell}
    (he : E ⊆ cells N) (G : Orientation → Finset Cell)
    (hcover : ∀ x ∈ E, ∃ o, orient N o x ∈ G o) :
    mass N P t E ≤ ∑ o : Orientation, mass N (orientPair o P) (orientTree o t) (G o) := by
  let F (o : Orientation) := E.filter fun x => orient N o x ∈ G o
  have hu (o) : mass N P t (F o) ≤ mass N (orientPair o P) (orientTree o t) (G o) := by
    rw [← orient_mass o P t (show F o ⊆ cells N from (filter_subset _ _).trans he)]
    apply mass_mono
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  apply le_trans _ (sum_le_sum (fun o _ => hu o))
  unfold mass F
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  obtain ⟨o,ho⟩ := hcover x hx
  apply le_trans _ (single_le_sum (f:=fun p : Orientation =>
    if orient N p x ∈ G p then fraction t N x * |U N P (embed x)| else 0)
      (fun _ _ => by
        split
        · exact mul_nonneg (fractionNonneg _ _ _) (abs_nonneg _)
        · exact le_rfl) (mem_univ o))
  rw [ite_eq_left ho]

theorem cover_uniform {E G : Finset Cell} {B : ℝ} (hp : eligible N P) (t : Tape.Tree)
    (he : E ⊆ cells N) (hc : ∀ x ∈ E, ∃ o, orient N o x ∈ G)
    (hb : ∀ (Q : Pair (D+1+D)), eligible N Q → ∀ v : Tape.Tree, mass N Q v G ≤ B) :
    mass N P t E ≤ 8*B := by
  apply (cover P t he (fun _ => G) hc).trans
  apply (sum_le_sum (fun o _ => hb _ (orient_eligible o hp) (orientTree o t))).trans
  simp only [sum_const,card_univ,Orientation,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num

def firstRate (x : Cell) := (x.2.1:ℝ) / x.1
def secondRate (N : ℕ) (x : Cell) := (x.2.2:ℝ) / ((N-x.1:ℕ):ℝ)

theorem heads_rate (f : Bool) (hi : i ≤ k) (hk : 0 < k) :
    ((heads f k i:ℕ):ℝ)/k = reflect f ((i:ℝ)/k) := by
  cases f
  · rfl
  · have hh : 0 < (k:ℝ) := by exact_mod_cast hk
    simp only [heads,reflect,ite_true,Nat.cast_sub hi,sub_div,div_self hh.ne']

theorem flip_rates (f g : Bool) (hx : x ∈ cells N) (hk : 0 < x.1) (hl : x.1 < N) :
    firstRate (flip N f g x) = reflect f (firstRate x) ∧
    secondRate N (flip N f g x) = reflect g (secondRate N x) :=
  ⟨heads_rate f (valid hx).2.1 hk,heads_rate g (valid hx).2.2 (by omega)⟩

theorem exchange_rates (x : Cell) (hx : x.1 ≤ N) :
    firstRate (exchange N x) = secondRate N x ∧ secondRate N (exchange N x) = firstRate x := by
  simp [exchange,firstRate,secondRate,Nat.sub_sub_self hx]

theorem orient_rates (o : Orientation) (hx : x ∈ cells N) (hk : 0 < x.1) (hl : x.1 < N) :
    firstRate (orient N o x) =
      reflect o.2.1 (if o.1 then secondRate N x else firstRate x) ∧
    secondRate N (orient N o x) =
      reflect o.2.2 (if o.1 then firstRate x else secondRate N x) := by
  unfold orient
  split
  · have hh : 0 < (exchange N x).1 ∧ (exchange N x).1 < N := by unfold exchange; simp; omega
    rw [← (exchange_rates x hl.le).1,← (exchange_rates x hl.le).2]
    exact flip_rates _ _ (exchange_mem hx) hh.1 hh.2
  · exact flip_rates _ _ hx hk hl

/-- Among the four rates p,q,1-p,1-q one can make the minimum the first
rate using only an exchange and a possible first-tape complement. -/
theorem sort (hx : x ∈ cells N) (hk : 0 < x.1) (hl : x.1 < N) :
    ∃ sw f : Bool, let y := orient N (sw,f,false) x
      firstRate y = min (min (firstRate x) (1-firstRate x))
        (min (secondRate N x) (1-secondRate N x)) ∧
      firstRate y ≤ secondRate N y ∧ secondRate N y ≤ 1-firstRate y := by
  let p := firstRate x
  let q := secondRate N x
  have aux (z : ℝ) : ∃ b : Bool, reflect b z = min z (1-z) := by
    rcases le_total z (1-z) with h|h
    · exact ⟨false,(min_eq_left h).symm⟩
    · exact ⟨true,(min_eq_right h).symm⟩
  rcases le_total (min p (1-p)) (min q (1-q)) with h|h
  · obtain ⟨f,hf⟩ := aux p
    refine ⟨false,f,?_⟩
    obtain ⟨h₁,h₂⟩ := orient_rates (false,f,false) hx hk hl
    change firstRate _ = reflect f p at h₁
    change secondRate _ _ = q at h₂
    dsimp only
    rw [h₁,h₂,hf,min_eq_left h]
    exact ⟨rfl,(le_min_iff.mp h).1,by linarith [(le_min_iff.mp h).2]⟩
  · obtain ⟨f,hf⟩ := aux q
    refine ⟨true,f,?_⟩
    obtain ⟨h₁,h₂⟩ := orient_rates (true,f,false) hx hk hl
    change firstRate _ = reflect f q at h₁
    change secondRate _ _ = p at h₂
    dsimp only
    rw [h₁,h₂,hf,min_eq_right h]
    exact ⟨rfl,(le_min_iff.mp h).1,by linarith [(le_min_iff.mp h).2]⟩

end TapeSymmetry

