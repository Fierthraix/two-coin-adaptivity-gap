import ProfilesFixed
import UniformJet
import UniformBox

noncomputable section
open Real Parameters Longitudinal FixedKernel ProfilesFixed

namespace Concrete

def data (j : ℕ) (d : Bool) (p : Param) (B : ℝ) : Prop :=
  Input (1/2) (6/5) B 2 (UniformBox.G (profile j d) p)
    (UniformBox.S (profile j d) p) (UniformBox.T (profile j d) p)

variable {B C : ℝ} {p : Param} {j : ℕ} {d : Bool}

theorem data.mono (h : data j d p B) (hb : B ≤ C) : data j d p C := by
  unfold data at *
  exact ⟨h.s0,h.t0,
    fun i hi r hr x => UniformBox.box_mono (h.sBox i hi r hr x) hb,
    fun i hi r hr x => UniformBox.box_mono (h.tBox i hi r hr x) hb,
    h.ds,h.dt,h.dx,h.cont,h.zero⟩

theorem single (j : ℕ) (d : Bool) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ compactBox, data j d p B :=
  UniformBox.uniform (F:=profile j d)
    (fun _ hp => smooth hp j d) (fun _ _ _ _ _ h => support h)

theorem pair (j : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ compactBox, ∀ d, data j d p B := by
  obtain ⟨B,hB,h⟩ := single j false
  obtain ⟨C,_,g⟩ := single j true
  refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
  intro p hp d
  cases d
  · exact (h p hp).mono (le_max_left _ _)
  · exact (g p hp).mono (le_max_right _ _)

theorem all_data :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ compactBox, ∀ j d, data j d p B := by
  obtain ⟨B,hB,h⟩ := pair 0
  obtain ⟨C,_,g⟩ := pair 1
  refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
  intro p hp j d
  by_cases hj : j = 0
  · subst j
    exact (h p hp d).mono (le_max_left _ _)
  · have h₁ : profile j d = profile 1 d := by
      have hf : f j = f 1 := by funext y; simp [f,SmoothPartition.psi,hj]
      simp [profile,order,hf,hj]
    unfold data
    rw [h₁]
    exact (g p hp d).mono (le_max_right _ _)

theorem jets :
    ∃ E : ℝ, 1250 ≤ E ∧ ∀ p ∈ compactBox,
      Jet false (1/2) (6/5) E 3 (fun θ => (e₁ p θ : ℂ)) ∧
      Jet false (1/2) (6/5) E 3 (fun θ => (e₂ p θ : ℂ)) := by
  obtain ⟨B,hB,h⟩ := UniformJet.bound e₁ (fun _ hp _ hθ => (frame_smooth hp hθ).1)
  obtain ⟨C,_,g⟩ := UniformJet.bound e₂ (fun _ hp _ hθ => (frame_smooth hp hθ).2)
  exact ⟨max B C,hB.trans (le_max_left _ _),fun p hp =>
    ⟨(h p hp).mono (le_max_left _ _),(g p hp).mono (le_max_right _ _)⟩⟩

/-- Direct Fourier amplitude of the directional derivative. -/
def amp (j : ℕ) (d : Bool) (p : Param) (ω η θ : ℝ) : ℂ :=
  Oscillatory.plane (fun Y X => value j d (p,θ,Y,X)) ω η

theorem split (j : ℕ) (d : Bool) (p : Param) (θ Y X : ℝ) :
    value j d (p,θ,Y,X) =
      (e₁ p θ : ℂ)*UniformBox.S (profile j d) p 0 1 θ Y X +
      (e₂ p θ : ℂ)*UniformBox.T (profile j d) p 0 1 θ Y X := by
  have h : e (p,θ,Y,X) =
      e₁ p θ • ((0,0,0,1) : Point) + e₂ p θ • ((0,0,1,0) : Point) := by
    simp [e,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk]
  rw [value,Primitive.Dv,h,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,
    UniformBox.S_one,UniformBox.T_one]

theorem amp_eq (j : ℕ) (d : Bool) (p : Param) (ω η : ℝ) :
    amp j d p ω η = directional (UniformBox.S (profile j d) p) (UniformBox.T (profile j d) p)
      (e₁ p) (e₂ p) ω η := by
  funext θ
  unfold amp directional
  simp_rw [split]


def K (p : Param) (j : ℕ) (d : Bool) (H r X Y m : ℝ) :=
  kernel H r (1/2) (6/5) (GraphPhase.phase (τ p) (l p) (μ p) X Y m)
    (amp j d p ((r/H)*X) ((r/H)*(Y/τ p)))

/-- Concrete global constant for all critical-arc integrals. The cutoff,
primitive, direction, and both derivative towers are fixed in this statement. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ compactBox,
      0 < τ p → w p = ratio (τ p) (l p) (μ p) →
      ∀ H r M : ℝ, 0 < H → 1 ≤ r → 1 ≤ M →
      H*l p*τ p ≤ M → H*μ p/(τ p)^2 ≤ M →
      M ≤ 4 * max (1/(τ p)^2) (max (H*l p*τ p) (H*μ p/(τ p)^2)) →
      ∀ j d X Y m,
      ‖K p j d H r X Y m‖ ≤
        C * (r^2*√r) / (H^2*τ p*√M) /
          (1+|X|/H+|Y|/(H*τ p))^5 / (1+τ p*|m|/M)^2 := by
  obtain ⟨B,hB,hdata⟩ := all_data
  obtain ⟨E,hE,hjets⟩ := jets
  refine ⟨constant 2 PhaseBounds.sizeConstant * coeff B 2 E,?_,?_⟩
  · have hc := constantPos 2 ((by norm_num : (1:ℝ) ≤ 2).trans PhaseBounds.sizeConstantGe)
    have hb : 0 < B := by linarith
    have he : 0 < E := by linarith
    unfold coeff
    positivity
  intro p hp ht hw H r M hH hr hM h₁ h₂ h₃ j d X Y m
  obtain ⟨ht',hl,hm,hmt,_⟩ := rates hp
  obtain ⟨he₁,he₂⟩ := hjets p hp
  have hi := hdata p hp j d
  unfold data at hi
  rw [K,amp_eq]
  apply graphKernel (by norm_num) (by norm_num) hH hM ht ht'.2 hr hl.1
    (by linarith [hl.2]) hm.1 hmt h₁ h₂ h₃
    (fun _ hx => (trig ht' hx).1) (fun _ hx => (trig ht' hx).2.1)
    (fun _ hx => (trig ht' hx).2.2)
    (by linarith : 0 ≤ B) (by norm_num) (by linarith : 0 ≤ E) hi he₁ he₂
  intro _ x hx
  obtain ⟨hs,ht'⟩ := frame_eq hp ht hw hx
  rw [hs,ht']
  exact arcProjection hH hr hE (arc hp ht hx) X Y

/-- An unconditional critical-arc estimate in the variables used by the count sum. -/
theorem envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ compactBox,
      0 < τ p → w p = ratio (τ p) (l p) (μ p) →
      ∀ H r : ℝ, 0 < H → 1 ≤ r →
      ∀ i b : ℕ, τ p = AngularCount.tau b → AngularCount.scale H (l p) (μ p) b = i →
      ∀ j d X Y m,
      ‖K p j d H r X Y m‖ ≤
        ((C * (r^2*√r)) * AtomSum.ker ((2^i)^2/τ p) m / (H^2*τ p*2^i)) /
          (1+|X|/H+|Y|/(H*τ p))^5 := by
  obtain ⟨C,hC,hu⟩ := uniform
  refine ⟨C,hC,?_⟩
  intro p hp ht hw H r hH hr i b ht' h j d X Y m
  obtain ⟨ha,hb⟩ := AngularCount.band h
  rw [AngularCount.size_formula,← ht',max_assoc] at ha hb
  have hl1 := (max_le_iff.mp (max_le_iff.mp hb).2).1
  have hl2 := (max_le_iff.mp (max_le_iff.mp hb).2).2
  have he := hu p hp ht hw H r (4^i) hH hr (one_le_pow₀ (by norm_num))
    hl1 hl2 (by linarith only [ha]) j d X Y m
  rw [AngularCount.sqrt_scale] at he
  apply he.trans
  have hpow : ((2:ℝ)^i)^2 = 4^i := by
    rw [← AngularCount.sqrt_scale,Real.sq_sqrt (by positivity)]
  rw [AtomSum.ker,hpow,show |m|/(4^i/τ p)=τ p*|m|/4^i by rw [div_div_eq_mul_div,mul_comm]]
  exact le_of_eq (by ring)

end Concrete
