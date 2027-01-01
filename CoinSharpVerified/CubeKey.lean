import Localization

/-! Integer cubes and a bounded-overlap decomposition for localized sources. -/
namespace CubeKey
open Finset Localization

def key (m : ℕ) (x : Point) : Point :=
  (x.1 / m, x.2.1 / m, x.2.2 / m)

variable {m n r R : ℕ} {x y z c : Point} {s : Finset Point}

private theorem near_coord {a b : ℤ} (hm : 0 < (m : ℤ)) (h : a / m = b / m) :
    -(m:ℤ) ≤ a-b ∧ a-b ≤ m := by
  have ha := Int.lt_ediv_add_one_mul_self a hm
  have hb := Int.lt_ediv_add_one_mul_self b hm
  have h₁ := Int.ediv_mul_le a hm.ne'
  have h₂ := Int.ediv_mul_le b hm.ne'
  rw [h,add_mul,one_mul] at ha
  rw [h] at h₁
  rw [add_mul,one_mul] at hb
  omega

theorem near (hm : 0 < m) (h : key m x = key m y) : x-y ∈ offsets m := by
  have hp : 0 < (m : ℤ) := by exact_mod_cast hm
  simp only [key,Prod.mk.injEq] at h
  simp only [offsets,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub]
  exact ⟨near_coord hp h.1,near_coord hp h.2.1,near_coord hp h.2.2⟩

private theorem shift_coord {a v : ℤ} (hm : 0 < (m : ℤ))
    (h : -((R:ℤ)*m) ≤ v ∧ v ≤ (R:ℤ)*m) :
    -(R:ℤ) ≤ a/m - (a+v)/m ∧ a/m - (a+v)/m ≤ R := by
  have h₁ := Int.ediv_le_ediv hm (show a+v ≤ a+(R:ℤ)*m by omega)
  have h₂ := Int.ediv_le_ediv hm (show a ≤ a+v+(R:ℤ)*m by omega)
  rw [Int.add_mul_ediv_right _ _ hm.ne'] at h₁ h₂
  omega

/-- A shift of at most R whole cube widths crosses at most R cube faces
in any coordinate. This also holds at negative lattice positions. -/
theorem shift (hm : 0 < m) {v : Point} (hv : v ∈ offsets (R*m)) :
    key m x - key m (x+v) ∈ offsets R := by
  have hp : 0 < (m : ℤ) := by exact_mod_cast hm
  simp only [key,offsets,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Nat.cast_mul] at hv ⊢
  exact ⟨shift_coord hp hv.1,shift_coord hp hv.2.1,shift_coord hp hv.2.2⟩

theorem grow_shift (hm : 0 < m) (hr : r ≤ R*m)
    (hs : ∀ y ∈ s, key m y = c) (hz : z ∈ grow s r) :
    c - key m z ∈ offsets R := by
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_grow.mp hz
  rw [← hs y hy]
  exact shift hm (offsets_mono hr hv)

theorem output_shift (hm : 0 < m)
    (hs : ∀ y ∈ s, key m y = c) (hz : z ∈ output s m n) :
    c - key m z ∈ offsets (7*n) := by
  apply grow_shift hm _ hs hz
  unfold radius
  nlinarith [Nat.mul_le_mul_left n hm]

theorem input_shift (hm : 0 < m)
    (hs : ∀ y ∈ s, key m y = c) (hz : z ∈ input s m n) :
    c - key m z ∈ offsets (8*n) := by
  apply grow_shift hm _ hs hz
  unfold radius
  nlinarith [Nat.mul_le_mul_left n hm]

theorem overlap (hm : 0 < m) (_hx : x ∈ s) (hs : ∀ y ∈ s, key m y = key m x)
    (hz : z ∈ output s m n) : key m x - key m z ∈ offsets (7*n) :=
  output_shift hm hs hz

theorem overlap_small (hm : 0 < m) (hn : n ≤ 4*m)
    (hs : ∀ y ∈ s, key m y = key m x) (hz : z ∈ output s m n) :
    key m x - key m z ∈ offsets (6*n+4) := by
  apply grow_shift hm _ hs hz
  unfold radius
  linarith

variable {A : Finset Point} {t S : Point → Finset Point} {d : Point}

/-- At displacement d the tagged cube is uniquely determined by the source z. -/
def sources (m : ℕ) (A : Finset Point) (t : Point → Finset Point) (d : Point) :
    Finset Point :=
  (A.biUnion t).filter (fun z => key m z + d ∈ A ∧ z ∈ t (key m z + d))

theorem mem_sources :
    z ∈ sources m A t d ↔ key m z + d ∈ A ∧ z ∈ t (key m z + d) := by
  rw [sources,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨_,h.1,h.2⟩,h⟩⟩

theorem into_sources (hc : c ∈ A) (hz : z ∈ t c) :
    z ∈ sources m A t (c - key m z) := by
  rw [mem_sources,add_sub_cancel]
  exact ⟨hc,hz⟩

/-- Regroup arbitrary tagged summands by their displacement, counting
each source at most once for a given displacement. -/
theorem sum_shifts {M : Type*} [AddCommMonoid M]
    (h : ∀ c ∈ A, ∀ z ∈ t c, c - key m z ∈ offsets R) (F : Point → Point → M) :
    (∑ c ∈ A, ∑ z ∈ t c, F c z) =
      ∑ d ∈ offsets R, ∑ z ∈ sources m A t d, F (key m z + d) z := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun ⟨c,z⟩ _ => ⟨c - key m z,z⟩)
    (fun ⟨d,z⟩ _ => ⟨key m z + d,z⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c,z⟩ hcz
    obtain ⟨hc,hz⟩ := mem_sigma.mp hcz
    exact mem_sigma.mpr ⟨h c hc z hz,into_sources hc hz⟩
  · rintro ⟨d,z⟩ hdz
    exact mem_sigma.mpr (mem_sources.mp (mem_sigma.mp hdz).2)
  · rintro ⟨c,z⟩ _
    simp
  · rintro ⟨d,z⟩ _
    simp
  · rintro ⟨c,z⟩ _
    simp

theorem sum_output {M : Type*} [AddCommMonoid M] (hm : 0 < m) (n : ℕ)
    (hs : ∀ c ∈ A, ∀ y ∈ S c, key m y = c) (F : Point → Point → M) :
    (∑ c ∈ A, ∑ z ∈ output (S c) m n, F c z) =
      ∑ d ∈ offsets (7*n), ∑ z ∈ sources m A (fun c => output (S c) m n) d,
        F (key m z + d) z :=
  sum_shifts (fun c hc _ hz => output_shift hm (hs c hc) hz) F

/-- It suffices to bound the source sum for each individual displacement. -/
theorem sum_shifts_le {B : ℝ}
    (h : ∀ c ∈ A, ∀ z ∈ t c, c - key m z ∈ offsets R) (F : Point → Point → ℝ)
    (hB : ∀ d ∈ offsets R, ∑ z ∈ sources m A t d, F (key m z + d) z ≤ B) :
    (∑ c ∈ A, ∑ z ∈ t c, F c z) ≤ (2*(R:ℝ)+1)^3 * B := by
  rw [sum_shifts h]
  apply (sum_le_card_nsmul _ _ _ hB).trans
  rw [nsmul_eq_mul,offsets_card]
  push_cast
  exact le_rfl

/-- The source mass over all tagged cubes is at most the offset count
times the total mass on their union. No independence is needed. -/
theorem sum_union_le (h : ∀ c ∈ A, ∀ z ∈ t c, c - key m z ∈ offsets R)
    (f : Point → ℝ) (hf : ∀ z ∈ A.biUnion t, 0 ≤ f z) :
    (∑ c ∈ A, ∑ z ∈ t c, f z) ≤ (2*(R:ℝ)+1)^3 * ∑ z ∈ A.biUnion t, f z := by
  refine sum_shifts_le h (fun _ z => f z) ?_
  intro d _
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => hf z hz)

theorem sum_output_le {B : ℝ} (hm : 0 < m) (n : ℕ)
    (hs : ∀ c ∈ A, ∀ y ∈ S c, key m y = c) (F : Point → Point → ℝ)
    (hB : ∀ d ∈ offsets (7*n), ∑ z ∈ sources m A (fun c => output (S c) m n) d,
      F (key m z + d) z ≤ B) :
    (∑ c ∈ A, ∑ z ∈ output (S c) m n, F c z) ≤
      (2*((7*n:ℕ):ℝ)+1)^3 * B :=
  sum_shifts_le (fun c hc _ hz => output_shift hm (hs c hc) hz) F hB

/-- The same uniform source bound also applies to the larger input sets. -/
theorem sum_input_le {B : ℝ} (hm : 0 < m) (n : ℕ)
    (hs : ∀ c ∈ A, ∀ y ∈ S c, key m y = c) (F : Point → Point → ℝ)
    (hB : ∀ d ∈ offsets (8*n), ∑ z ∈ sources m A (fun c => input (S c) m n) d,
      F (key m z + d) z ≤ B) :
    (∑ c ∈ A, ∑ z ∈ input (S c) m n, F c z) ≤
      (2*((8*n:ℕ):ℝ)+1)^3 * B :=
  sum_shifts_le (fun c hc _ hz => input_shift hm (hs c hc) hz) F hB

/-- Partition into the finitely many occupied cubes. -/
theorem sum_cubes {ι M : Type*} [AddCommMonoid M] (m : ℕ)
    (E : Finset ι) (p : ι → Point) (f : ι → M) :
    (∑ i ∈ E, f i) = ∑ c ∈ E.image (fun i => key m (p i)),
      ∑ i ∈ E with key m (p i) = c, f i :=
  (sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem _ hi) f).symm

/-- A displacement straight to the left from the origin shows that
the condition r ≤ R*m for uniform control in grow_shift is necessary. -/
theorem sharp (hm : 0 < m) (hr : R*m < r) :
    ∃ z ∈ grow {0} r, key m 0 - key m z ∉ offsets R := by
  let z : Point := (-(r:ℤ),0,0)
  have hz : z ∈ offsets r := by simp [offsets,z]
  refine ⟨z,mem_grow.mpr ⟨0,mem_singleton_self _,z,hz,zero_add _⟩,?_⟩
  have h : (-(r:ℤ)) / m < -(R:ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul (by exact_mod_cast hm : 0 < (m:ℤ)),neg_mul,neg_lt_neg_iff]
    exact_mod_cast hr
  intro hc
  simp only [offsets,mem_product,mem_Icc,key,Prod.fst_zero,Prod.fst_sub,
    Int.zero_ediv,z] at hc
  omega

/-- At width one no smaller uniform radius than 7n covers the output. -/
theorem sharp_output {R : ℕ} (h : R < 7*n) :
    ∃ z ∈ output {0} 1 n, key 1 0 - key 1 z ∉ offsets R := by
  apply sharp (by decide)
  unfold radius
  linarith

end CubeKey

