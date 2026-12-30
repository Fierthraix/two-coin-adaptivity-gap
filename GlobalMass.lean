import Oscillatory
import AtomSum

/-! The critical global count of §4.6. Rectangles may be sheared
    and translated. Their centers need not lie in the probability square. -/
noncomputable section
namespace GlobalMass
open Oscillatory Finset

def index (U z : ℝ) := ⌊z+U⌋₊
def cover (U : ℝ) := range (⌊2*U⌋₊ + 1)

theorem index_mem {z U : ℝ} (h : |z| ≤ U) : index U z ∈ cover U := by
  apply mem_range.mpr
  exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp h).2] : z+U ≤ 2*U))

theorem error {z U : ℝ} (h : |z| ≤ U) : |z - (index U z - U)| ≤ 1 := by
  unfold index
  have he := Nat.floor_le (by linarith [(abs_le.mp h).1] : 0 ≤ z+U)
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (z+U)],by linarith [Nat.lt_floor_add_one (z+U)]⟩

theorem size {U : ℝ} (hu : 1 ≤ U) : ((cover U).card:ℝ) ≤ 3*U := by
  rw [cover,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 2*U by linarith)]

variable {n K : ℕ} {H U V A B σ : ℝ}

def Band (K n : ℕ) (H U V A B σ : ℝ) (x : Cell) : Prop :=
  let k := x.1
  let u := H*((x.2.1:ℝ)/k) - A
  let v := H*((x.2.2:ℝ)/((n-k:ℕ):ℝ)) - B - σ*u
  k ≤ K ∧ H^2 ≤ (k:ℝ) ∧ H^2 ≤ ((n-k:ℕ):ℝ) ∧ |u| ≤ U ∧ |v| ≤ V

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
      apply sumGlobalSquare ((A + (a-U))/H) ((B + (b-V) + σ*(a-U))/H)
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

theorem longitudinal (S : Finset ℕ) (split : ℕ → ℕ) (s : ℕ → ℝ)
    {D R : ℝ} (hR : 1 ≤ R) (hd : 0 ≤ D)
    (h : ∀ k, ∑ j ∈ S with split j = k, s j ≤ D) (x : ℝ) :
    (∑ j ∈ S, s j * AtomSum.ker R ((split j:ℝ)-x)) ≤ D*(4*R) := by
  have hm : ∀ j ∈ S, split j ∈ S.image split := fun _ hj => mem_image_of_mem _ hj
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (AtomSum.lattice (S.image split) R (-x) hR) hd)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  apply le_trans _ (mul_le_mul_of_nonneg_right (h k) (AtomSum.ker_nn _ _))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [(mem_filter.mp hj).2,sub_eq_add_neg]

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

end GlobalMass
