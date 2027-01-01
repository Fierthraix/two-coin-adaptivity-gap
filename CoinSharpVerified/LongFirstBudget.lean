import LongFirstArcs

/-!
The masked source budget on a long-first split range. The set of
selected patches is arbitrary, subject to their key and anchor properties.
-/
noncomputable section
namespace LongFirstBudget
open Localization IntegerCounts Charges Oscillatory Finset Realize Comparison

def coeff (n : ℕ) := (2*((7*n:ℕ):ℝ)+1)^3 *
  (SourceMass.coefficient n (AlignedCube.L n) * 5324)

theorem coeff_nn (n : ℕ) : 0 ≤ coeff n := by
  have hc := SourceMass.coeff_nonneg n (AlignedCube.L_nonneg n)
  unfold coeff
  positivity

variable {N n m D : ℕ} {H : ℝ} {P : Pair D} {A : Finset Point} {S : Point → Finset Point}

/-- Sum of the localized input at the masked output sites. Neither the
policy nor the angles affect the bound. -/
theorem budget (hs : AlignedCube.Scale m n H) (hp : eligible N P)
    (key : ∀ q ∈ A, ∀ z ∈ S q, CubeKey.key m z = q)
    (ha : ∀ q ∈ A, ∃ c u, LongFirstArcs.Anchored N m H c u ∧ S q = patch c) :
    (∑ q ∈ A, ∑ z ∈ output (S q) m n, |mask m n (S q) z * U N P z|) ≤
      coeff n * H^2 := by
  have hw := hs.width
  have hh := zero_lt_one.trans_le hw.H1
  have hc := SourceMass.coeff_nonneg n hw.L0
  let F := fun q z => |mask m n (S q) z * U N P z|
  unfold coeff
  rw [mul_assoc _ (_ * 5324),mul_assoc _ 5324]
  apply CubeKey.sum_output_le hw.m0 n key F
  intro d _
  let Z := CubeKey.sources m A (fun q => output (S q) m n) d
  have he : ∑ z ∈ Z, SourceMass.weight N P z ≤ 5324 * H^2 := by
    apply LongFirst.source_total hp hw.H1
    intro z hz
    obtain ⟨hq,hz'⟩ := CubeKey.mem_sources.mp hz
    obtain ⟨c,u,hu,he⟩ := ha _ hq
    rw [he] at hz'
    exact (hu.range hs hz').2
  apply le_trans _ (mul_le_mul_of_nonneg_left he hc)
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨hq,hz'⟩ := CubeKey.mem_sources.mp hz
  obtain ⟨c,u,hu,he⟩ := ha _ hq
  rw [he] at hz'
  have hb := SourceMass.power_bound P hw.m0 hh hw.width hw.L0 hu.ha hu.hb
    (by decide : 0 ≤ 5) hs.n5 hz' (fun _ hy => hu.aligned hs hy)
  rw [pow_zero,one_mul] at hb
  unfold F
  rw [he]
  exact hb

theorem admitted {R : Row} (h : LongFirstArcs.Admitted R N n) (hp : eligible N P) :
    (∑ q ∈ R.A, ∑ z ∈ output (patch (R.c q)) R.m n,
      |mask R.m n (patch (R.c q)) z * U N P z|) ≤ coeff n * R.H^2 := by
  apply budget (S:=fun q => patch (R.c q)) h.scale hp h.key
  intro q hq
  obtain ⟨u,hu⟩ := h.anchored q hq
  exact ⟨R.c q,u,hu,rfl⟩

end LongFirstBudget
