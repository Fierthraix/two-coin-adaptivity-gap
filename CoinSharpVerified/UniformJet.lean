import Parameters
import FixedKernel

/-! A compact parameter family of smooth functions yields uniform jets of
every prescribed finite order on a closed interval. -/
noncomputable section
namespace UniformJet
open Parameters Longitudinal
open scoped ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : ℝ} {K : Set P}

private theorem level (hk : IsCompact K) (f : P → ℝ → ℂ)
    (hf : ∀ p ∈ K, ∀ t ∈ Set.Icc a b, ContDiffAt ℝ ∞ (Function.uncurry f) (p,t)) :
    ∃ B : ℝ, ∀ p ∈ K, Level false a b B (f p) := by
  have h : ContinuousOn (Function.uncurry f) (K ×ˢ Set.Icc a b) := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    exact (hf p hp t ht).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn h
  refine ⟨B,fun p hp => ⟨?_,fun t ht => hB (p,t) ⟨hp,ht⟩,by simp⟩⟩
  intro t ht
  have g : ContinuousAt (fun r : ℝ => (p,r)) t := by fun_prop
  exact ((hf p hp t ht).continuousAt.comp g).continuousWithinAt

/-- Uniform bound on the whole derivative tower of any finite order. -/
theorem family (hk : IsCompact K) (f : P → ℝ → ℂ)
    (hf : ∀ p ∈ K, ∀ t ∈ Set.Icc a b, ContDiffAt ℝ ∞ (Function.uncurry f) (p,t)) (m : ℕ) :
    ∃ B : ℝ, ∀ p ∈ K, Jet false a b B m (f p) := by
  induction m generalizing f with
  | zero => exact level hk f hf
  | succ m ih =>
    let g (p : P) (t : ℝ) := fderiv ℝ (Function.uncurry f) (p,t) ((0:P),(1:ℝ))
    have hg (p) (hp : p ∈ K) (t) (ht : t ∈ Set.Icc a b) :
        ContDiffAt ℝ ∞ (Function.uncurry g) (p,t) :=
      ((hf p hp t ht).fderiv_right (by simp : ∞+1 ≤ (∞ : WithTop ℕ∞))).clm_apply
        (contDiffAt_const (c:=((0:P),(1:ℝ))))
    obtain ⟨A,hA⟩ := level hk f hf
    obtain ⟨B,hB⟩ := ih g hg
    refine ⟨max A B,fun p hp => ⟨?_,g p,?_,(hB p hp).mono (le_max_right _ _)⟩⟩
    · exact ⟨(hA p hp).cont,fun t ht => ((hA p hp).bound t ht).trans (le_max_left _ _),by simp⟩
    · intro t ht
      have hi := (hasDerivAt_const t p).prodMk (hasDerivAt_id' t)
      have hd := (hf p hp t ht).differentiableAt (by simp)
      exact HasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (p,t)) t hd.hasFDerivAt hi

/-- Uniform real-valued specialization used for the moving unit direction. -/
theorem bound (e : Param → ℝ → ℝ)
    (he : ∀ p ∈ compactBox, ∀ θ ∈ window, ContDiffAt ℝ ∞ (Function.uncurry e) (p,θ)) :
    ∃ B : ℝ, 1250 ≤ B ∧ ∀ p ∈ compactBox,
      Jet false (1/2) (6/5) B 3 (fun θ => (e p θ : ℂ)) := by
  let f (p : Param) (t : ℝ) := (e p t:ℂ)
  have h (p) (hp : p ∈ compactBox) (t) (ht : t ∈ window) :
      ContDiffAt ℝ ∞ (Function.uncurry f) (p,t) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (p,t) (he p hp t ht)
  obtain ⟨B,hB⟩ := family (a:=1/2) (b:=6/5) compact f h 3
  exact ⟨max 1250 B,le_max_left _ _,fun p hp => (hB p hp).mono (le_max_right _ _)⟩

end UniformJet

