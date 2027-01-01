import NormalFrame
import SymbolFamily
import FixedKernel

noncomputable section
open CriticalGeometry Real Set
open scoped ContDiff
namespace Parameters

def a (p : Param) (θ : ℝ) := A p (SymbolFamily.S (τ p) θ) (cos (τ p*θ))
def b (p : Param) (θ : ℝ) := B' p (SymbolFamily.S (τ p) θ) (cos (τ p*θ))
def e₁ (p : Param) (θ : ℝ) := a p θ / length (a p θ) (b p θ)
def e₂ (p : Param) (θ : ℝ) := b p θ / length (a p θ) (b p θ)

variable {p : Param} {θ : ℝ}

theorem positive (hp : p ∈ compactBox) (hθ : θ ∈ window) :
    0 < SymbolFamily.S (τ p) θ ∧ 0 < cos (τ p*θ) := by
  obtain ⟨hs,_,hc⟩ := trig (rates hp).1 hθ
  refine ⟨?_,by linarith⟩
  rcases eq_or_lt_of_le (rates hp).1.1 with he|ht
  · simpa [SymbolFamily.S,← he] using (by linarith [hθ.1] : 0 < θ)
  rw [← SymbolFamily.times_S] at hs
  exact pos_of_mul_pos_right (by linarith : 0 < τ p * SymbolFamily.S (τ p) θ) ht.le

theorem unit (hp : p ∈ compactBox) (hθ : θ ∈ window) :
    e₁ p θ ^ 2 + e₂ p θ ^ 2 = 1 := by
  have hh := positive hp hθ
  have hn : 0 < a p θ ^ 2 + b p θ ^ 2 := norm_pos hp hh.1 hh.2
  rw [e₁,e₂,div_pow,div_pow,← add_div,length,sq_sqrt hn.le,div_self hn.ne']

theorem frame_eq (hp : p ∈ compactBox) (ht : 0 < τ p)
    (hw : w p = ratio (τ p) (l p) (μ p)) (hθ : θ ∈ window) :
    e₁ p θ = FixedKernel.dirS (τ p) (l p) (μ p) θ ∧
    e₂ p θ = FixedKernel.dirT (τ p) (l p) (μ p) θ := by
  obtain ⟨hs,hc⟩ := positive hp hθ
  have he := frame hp ht hw hs hc
  dsimp only at he
  rw [SymbolFamily.times_S] at he
  exact he

theorem frame_smooth (hp : p ∈ compactBox) (hθ : θ ∈ window) :
    ContDiffAt ℝ ∞ (Function.uncurry e₁) (p,θ) ∧ ContDiffAt ℝ ∞ (Function.uncurry e₂) (p,θ) := by
  obtain ⟨hs,hc⟩ := positive hp hθ
  have hn : 0 < a p θ ^ 2 + b p θ ^ 2 := norm_pos hp hs hc
  have hA : ContDiffAt ℝ ∞ (Function.uncurry a) (p,θ) := by
    have hd : (cos (τ p*θ) ^ 2 + l p ^ 2 * (τ p * SymbolFamily.S (τ p) θ) ^ 2) ^ 2 ≠ 0 :=
      by positivity
    unfold Function.uncurry a A
    unfold l τ w at *
    fun_prop (disch:=exact hd)
  have hB : ContDiffAt ℝ ∞ (Function.uncurry b) (p,θ) := by
    have hd : (SymbolFamily.S (τ p) θ ^ 2 + u p ^ 2 * cos (τ p*θ) ^ 2) ^ 2 ≠ 0 :=
      by positivity
    unfold Function.uncurry b B'
    unfold μ
    unfold u τ w at *
    fun_prop (disch:=exact hd)
  have hl := ((hA.pow 2).add (hB.pow 2)).sqrt hn.ne'
  have hr : length (a p θ) (b p θ) ≠ 0 := (sqrt_pos.mpr hn).ne'
  exact ⟨hA.fun_div hl hr,hB.fun_div hl hr⟩

end Parameters
