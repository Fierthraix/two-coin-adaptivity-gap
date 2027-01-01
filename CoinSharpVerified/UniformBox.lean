import FixedKernel
import Parameters

/-!
Uniform bounds for smooth, compactly supported slices of a family on the
parameter box. Only the longitudinal and transverse directions are
differentiated. No support restriction is imposed outside the parameter box.
-/
noncomputable section
namespace UniformBox
open Parameters Set Filter Topology
open scoped ContDiff

abbrev Point := Param × ℝ × ℝ × ℝ

def Smooth (F : Point → ℂ) : Prop :=
  ∀ p ∈ compactBox, ∀ θ Y X, ContDiffAt ℝ ∞ F (p,θ,Y,X)

def Support (F : Point → ℂ) : Prop :=
  ∀ p ∈ compactBox, ∀ θ Y X, F (p,θ,Y,X) ≠ 0 →
    21/40 ≤ θ ∧ θ ≤ 23/20 ∧ |X| ≤ 2 ∧ |Y| ≤ 2

abbrev Axis := ℝ × ℝ × ℝ

def step (F : Point → ℂ) (e : Axis) (z : Point) : ℂ := fderiv ℝ F z (0,e)

def tower (F : Point → ℂ) (e : Axis) : ℕ → Point → ℂ
  | 0 => F
  | j+1 => step (tower F e j) e

def G (F : Point → ℂ) (p : Param) (k : ℕ) (θ Y X : ℝ) : ℂ :=
  tower F (1,0,0) k (p,θ,Y,X)

def S (F : Point → ℂ) (p : Param) (k j : ℕ) (θ Y X : ℝ) : ℂ :=
  tower (tower F (1,0,0) k) (0,0,1) j (p,θ,Y,X)

def T (F : Point → ℂ) (p : Param) (k j : ℕ) (θ Y X : ℝ) : ℂ :=
  tower (tower F (1,0,0) k) (0,1,0) j (p,θ,Y,X)

theorem G_zero (F : Point → ℂ) (p : Param) (θ Y X : ℝ) :
    G F p 0 θ Y X = F (p,θ,Y,X) := rfl

theorem S_one (F : Point → ℂ) (p : Param) (θ Y X : ℝ) :
    S F p 0 1 θ Y X = fderiv ℝ F (p,θ,Y,X) (0,0,0,1) := rfl

theorem T_one (F : Point → ℂ) (p : Param) (θ Y X : ℝ) :
    T F p 0 1 θ Y X = fderiv ℝ F (p,θ,Y,X) (0,0,1,0) := rfl

def prism : Set Axis := Icc (21/40) (23/20) ×ˢ Icc (-2) 2 ×ˢ Icc (-2) 2

theorem prism_compact : IsCompact prism :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

variable {F : Point → ℂ} {p : Param}

theorem support_iff : Support F ↔
    ∀ p ∈ compactBox, ∀ z : Axis, F (p,z) ≠ 0 → z ∈ prism := by
  constructor
  · rintro h p hp ⟨θ,Y,X⟩ hz
    obtain ⟨hl,hr,hX,hY⟩ := h p hp θ Y X hz
    exact ⟨⟨hl,hr⟩,abs_le.mp hY,abs_le.mp hX⟩
  · intro h p hp θ Y X hz
    have h₀ := h p hp (θ,Y,X) hz
    exact ⟨h₀.1.1,h₀.1.2,abs_le.mpr h₀.2.2,abs_le.mpr h₀.2.1⟩

theorem Smooth.atPoint (hf : Smooth F) (hp : p ∈ compactBox) (z : Axis) :
    ContDiffAt ℝ ∞ F (p,z) := hf p hp z.1 z.2.1 z.2.2

theorem Smooth.differentiable (hf : Smooth F) (hp : p ∈ compactBox) (z : Axis) :
    HasFDerivAt F (fderiv ℝ F (p,z)) (p,z) :=
  ((hf.atPoint hp z).differentiableAt (by simp)).hasFDerivAt

theorem Smooth.next (hf : Smooth F) (e : Axis) : Smooth (step F e) := by
  intro p hp θ Y X
  have h : ContDiffAt ℝ ∞ (fderiv ℝ F) (p,θ,Y,X) :=
    (hf p hp θ Y X).fderiv_right (by simp)
  exact h.clm_apply contDiffAt_const

/-- Differentiation with a fixed parameter preserves support in the other
    variables. This uses only a line inside the parameter fiber, including
    at boundary points of the parameter box. -/
theorem Support.next (hs : Support F) (hf : Smooth F) (e : Axis) :
    Support (step F e) := by
  apply support_iff.mpr
  intro p hp z hz
  by_contra hout
  let γ : ℝ → Axis := fun t => z + t • e
  have hγ : HasDerivAt γ e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z)
  have h0 : γ 0 = z := by simp [γ]
  have hg : HasDerivAt (fun t => (p,γ t)) (0,e) 0 :=
    (hasDerivAt_const _ p).prodMk hγ
  have hd : HasDerivAt (fun t => F (p,γ t)) (step F e (p,z)) 0 := by
    have h := (hf.differentiable hp (γ 0)).comp_hasDerivAt 0 hg
    rw [h0] at h
    exact h
  have he : (fun t => F (p,γ t)) =ᶠ[𝓝 0] (fun _ => 0) := by
    have hU : prismᶜ ∈ 𝓝 (γ 0) :=
      prism_compact.isClosed.isOpen_compl.mem_nhds (by rw [h0]; exact hout)
    filter_upwards [hγ.continuousAt hU] with t ht
    exact not_ne_iff.mp (fun h => ht (support_iff.mp hs p hp (γ t) h))
  exact hz (hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he))

theorem Smooth.tower (hf : Smooth F) (e : Axis) (k : ℕ) :
    Smooth (UniformBox.tower F e k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.next e

theorem Support.tower (hs : Support F) (hf : Smooth F) (e : Axis) (k : ℕ) :
    Support (UniformBox.tower F e k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact ih.next (hf.tower e k) e

/-- A single field is uniformly bounded on the compact core and is
    identically zero elsewhere for the parameters of interest. -/
theorem boxes (hf : Smooth F) (hs : Support F) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ compactBox, ∀ θ,
      FixedKernel.Box (fun Y X => F (p,θ,Y,X)) B 2 := by
  have hc : ContinuousOn F (compactBox ×ˢ prism) :=
    fun z hz => (hf.atPoint hz.1 z.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (compact.prod prism_compact).exists_bound_of_continuousOn hc
  refine ⟨max 1 C,le_max_left _ _,fun p hp θ => ⟨?_,?_,?_⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    have h : Continuous (fun r : ℝ × ℝ => (p,θ,r)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact (hf.atPoint hp (θ,z)).continuousAt.comp (f := fun r : ℝ × ℝ => (p,θ,r))
      (h.continuousAt (x := z))
  · intro Y X
    by_cases he : F (p,θ,Y,X) = 0
    · rw [he,norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
    exact (hC (p,θ,Y,X) ⟨hp,support_iff.mp hs p hp (θ,Y,X) he⟩).trans (le_max_right _ _)
  · intro Y X he
    have h := hs p hp θ Y X he
    exact ⟨h.2.2.2,h.2.2.1⟩

theorem box_mono {f : FixedKernel.Fn} {B C : ℝ} (hb : FixedKernel.Box f B 2)
    (h : B ≤ C) : FixedKernel.Box f C 2 :=
  ⟨hb.cont,fun y x => (hb.bound y x).trans h,hb.supp⟩

/-- One constant for all mixed derivatives up to the requested two orders. -/
theorem tower_boxes (hf : Smooth F) (hs : Support F) (e : Axis) (K J : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ compactBox, ∀ k ≤ K, ∀ j ≤ J, ∀ θ,
      FixedKernel.Box (fun Y X => tower (tower F (1,0,0) k) e j (p,θ,Y,X)) B 2 := by
  have h (k j : ℕ) := boxes ((hf.tower (1,0,0) k).tower e j)
    ((hs.tower hf (1,0,0) k).tower (hf.tower (1,0,0) k) e j)
  choose C hC₁ hC using h
  let I := Finset.range (K+1) ×ˢ Finset.range (J+1)
  let f : ℕ × ℕ → ℝ := fun i => C i.1 i.2
  have hI : I.Nonempty :=
    ⟨(0,0),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩⟩
  refine ⟨I.sup' hI f,(hC₁ 0 0).trans ?_,fun p hp k hk j hj θ => ?_⟩
  · exact Finset.le_sup' f (show (0,0) ∈ I from Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
  · apply box_mono (hC k j p hp θ)
    exact Finset.le_sup' f (show (k,j) ∈ I from Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)

theorem Smooth.dX (hf : Smooth F) (hp : p ∈ compactBox) (θ Y X : ℝ) :
    HasDerivAt (fun x => F (p,θ,Y,x)) (step F (0,0,1) (p,θ,Y,X)) X := by
  have h : HasDerivAt (fun x => (p,θ,Y,x)) (0,0,0,1) X :=
    (hasDerivAt_const _ p).prodMk ((hasDerivAt_const _ θ).prodMk
      ((hasDerivAt_const _ Y).prodMk (hasDerivAt_id' X)))
  exact (hf.differentiable hp (θ,Y,X)).comp_hasDerivAt X h

theorem Smooth.dY (hf : Smooth F) (hp : p ∈ compactBox) (θ Y X : ℝ) :
    HasDerivAt (fun y => F (p,θ,y,X)) (step F (0,1,0) (p,θ,Y,X)) Y := by
  have h : HasDerivAt (fun y => (p,θ,y,X)) (0,0,1,0) Y :=
    (hasDerivAt_const _ p).prodMk ((hasDerivAt_const _ θ).prodMk
      ((hasDerivAt_id' Y).prodMk (hasDerivAt_const _ X)))
  exact (hf.differentiable hp (θ,Y,X)).comp_hasDerivAt Y h

theorem Smooth.dθ (hf : Smooth F) (hp : p ∈ compactBox) (θ Y X : ℝ) :
    HasDerivAt (fun t => F (p,t,Y,X)) (step F (1,0,0) (p,θ,Y,X)) θ := by
  have h : HasDerivAt (fun t => (p,t,Y,X)) (0,1,0,0) θ :=
    (hasDerivAt_const _ p).prodMk ((hasDerivAt_id' θ).prodMk
      ((hasDerivAt_const _ Y).prodMk (hasDerivAt_const _ X)))
  exact (hf.differentiable hp (θ,Y,X)).comp_hasDerivAt θ h

theorem Support.ends (hs : Support F) (hp : p ∈ compactBox) :
    (fun Y X => F (p,1/2,Y,X)) = (0 : FixedKernel.Fn) ∧
    (fun Y X => F (p,6/5,Y,X)) = (0 : FixedKernel.Fn) := by
  constructor
  · funext Y X
    exact not_ne_iff.mp (fun h => by linarith only [(hs p hp (1/2) Y X h).1])
  · funext Y X
    exact not_ne_iff.mp (fun h => by linarith only [(hs p hp (6/5) Y X h).2.1])

/-- A single compactness argument supplies the full fixed-axis input for
    all parameters, with the same constant, including on the boundary. -/
theorem uniform (hf : Smooth F) (hs : Support F) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ compactBox,
      FixedKernel.Input (1/2) (6/5) B 2 (G F p) (S F p) (T F p) := by
  obtain ⟨B,hB,hS⟩ := tower_boxes hf hs (0,0,1) 3 8
  obtain ⟨C,_,hT⟩ := tower_boxes hf hs (0,1,0) 3 8
  refine ⟨max B C,hB.trans (le_max_left _ _),fun p hp =>
    ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun k hk j hj θ => box_mono (hS p hp k hk j hj θ) (le_max_left _ _)
  · exact fun k hk j hj θ => box_mono (hT p hp k hk j hj θ) (le_max_right _ _)
  · exact fun k _ j _ θ Y X => ((hf.tower (1,0,0) k).tower (0,0,1) j).dX hp θ Y X
  · exact fun k _ j _ θ X Y => ((hf.tower (1,0,0) k).tower (0,1,0) j).dY hp θ Y X
  · exact fun k _ θ Y X => (hf.tower (1,0,0) k).dθ hp θ Y X
  · exact fun k _ Y X => continuous_iff_continuousAt.mpr
      (fun θ => ((hf.tower (1,0,0) k).dθ hp θ Y X).continuousAt)
  · exact fun k _ => (hs.tower hf (1,0,0) k).ends hp

end UniformBox
