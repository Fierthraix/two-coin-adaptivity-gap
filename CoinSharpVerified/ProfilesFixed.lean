import SmoothFrame
import SectorGate

noncomputable section
open Parameters CriticalGeometry Real Set SmoothPartition
open scoped ContDiff

namespace ProfilesFixed

abbrev Point := Param × ℝ × ℝ × ℝ

/-- The product cutoff in normalized coordinates (p, θ, Y, X). -/
def f (j : ℕ) (g : Point) : ℂ :=
  ↑(SectorGate.cut (τ g.1) g.2.1 * psi j g.2.2.2 g.2.2.1)

def sym (g : Point) :=
  SymbolFamily.Z (τ g.1) (l g.1) (u g.1) (v g.1) g.2.1 g.2.2.2 g.2.2.1

def e (g : Point) : Point := (0,0,e₂ g.1 g.2.1,e₁ g.1 g.2.1)

def order (j : ℕ) : ℕ := if j = 0 then 0 else 4

/-- The Boolean selects the second of the consecutive powers. -/
def profile (j : ℕ) (d : Bool) : Point → ℂ :=
  if d then Primitive.Q (order j) (f j) sym e else Primitive.P (order j) (f j) sym e

variable {p : Param} {θ X Y : ℝ} {j : ℕ} {d : Bool}

theorem f_smooth (j : ℕ) : ContDiff ℝ ∞ (f j) := by
  apply Complex.ofRealCLM.contDiff.comp
  exact (SectorGate.cut_smooth.comp (by unfold τ; fun_prop : ContDiff ℝ ∞ (fun g : Point => (τ g.1,g.2.1)))).mul
    (psi_comp j (by fun_prop) (by fun_prop))

theorem sym_smooth (hp : p ∈ compactBox) (hθ : θ ∈ window) (X Y : ℝ) :
    ContDiffAt ℝ ∞ sym (p,θ,Y,X) := by
  obtain ⟨hs,hc⟩ := positive hp hθ
  unfold sym τ l u v
  apply SymbolFamily.smooth <;> first | fun_prop | exact hs | exact hc | exact (gaps hp).2.2

theorem e_smooth (hp : p ∈ compactBox) (hθ : θ ∈ window) (X Y : ℝ) :
    ContDiffAt ℝ ∞ e (p,θ,Y,X) := by
  have h : ContDiffAt ℝ ∞ (fun g : Point => (g.1,g.2.1)) (p,θ,Y,X) := by fun_prop
  obtain ⟨h₁,h₂⟩ := frame_smooth hp hθ
  exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
    ((h₂.comp (p,θ,Y,X) (f:=fun g : Point => (g.1,g.2.1)) h).prodMk (h₁.comp (p,θ,Y,X) (f:=fun g : Point => (g.1,g.2.1)) h)))

theorem vanish {g : Point} (hf : f j g = 0) (d : Bool) :
    profile j d g = 0 := by
  have h := Primitive.vanish (order j) hf sym e
  cases d
  · exact h.1
  · exact h.2

theorem support (hn : profile j d (p,θ,Y,X) ≠ 0) :
    21/40 ≤ θ ∧ θ ≤ 23/20 ∧ |X| ≤ 2 ∧ |Y| ≤ 2 := by
  have hf : f j (p,θ,Y,X) ≠ 0 := fun h => hn (vanish h d)
  have hα : SectorGate.cut (τ p) θ ≠ 0 := by intro h; exact hf (by simp [f,h])
  have hψ : psi j X Y ≠ 0 := by intro h; exact hf (by simp [f,h])
  have hxy : X^2+Y^2 < 4 := lt_of_not_ge (fun h => hψ (psi_outer h))
  exact ⟨(SectorGate.cut_support hα).1,(SectorGate.cut_support hα).2,
    abs_le.mpr ⟨by nlinarith [sq_nonneg Y],by nlinarith [sq_nonneg Y]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg X],by nlinarith [sq_nonneg X]⟩⟩

theorem smooth (hp : p ∈ compactBox) (j : ℕ) (d : Bool) (θ Y X : ℝ) :
    ContDiffAt ℝ ∞ (profile j d) (p,θ,Y,X) := by
  by_cases hθ : θ ∈ window
  · have h := Primitive.smooth (order j) (f_smooth j).contDiffAt
      (sym_smooth hp hθ X Y) (e_smooth hp hθ X Y)
    cases d
    · exact h.1
    · exact h.2
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  have hh : ∀ᶠ g : Point in nhds (p,θ,Y,X), g.2.1 ∉ window :=
    (show ContinuousAt (fun g : Point => g.2.1) (p,θ,Y,X) by fun_prop).preimage_mem_nhds
      (show windowᶜ ∈ nhds θ from isClosed_Icc.isOpen_compl.mem_nhds hθ)
  filter_upwards [hh] with g hg
  apply vanish
  have ha : SectorGate.cut (τ g.1) g.2.1 = 0 := by
    by_contra ha
    obtain ⟨ha,hb⟩ := SectorGate.cut_support ha
    exact hg ⟨by linarith,by linarith⟩
  simp [f,ha]


/-- The two directional derivatives are taken on fixed axes. -/
def value (j : ℕ) (d : Bool) := Primitive.Dv (profile j d) e

theorem e_line (p : Param) (θ Y X t : ℝ) :
    sym ((p,θ,Y,X) + t • e (p,θ,Y,X)) =
      SymbolFamily.Z (τ p) (l p) (u p) (v p) θ (X+t*e₁ p θ) (Y+t*e₂ p θ) := by
  simp [sym,e,smul_eq_mul]

theorem regular (hp : p ∈ compactBox) (ht : 0 < τ p)
    (hv : 0 < v p) (hk : 48*v p*2 ≤ 1/23040)
    (hθ : θ ∈ window) (hf : f j (p,θ,Y,X) ≠ 0) :
    1/100000 ≤ ‖Primitive.Dv sym e (p,θ,Y,X)‖ ∧
      (order j ≠ 0 → 1/100000 ≤ ‖sym (p,θ,Y,X)‖) := by
  have hψ : psi j X Y ≠ 0 := by intro h; exact hf (by simp [f,h])
  have hxy : X^2+Y^2 < 4 := lt_of_not_ge (fun h => hψ (psi_outer h))
  have hx : |X| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg Y],by nlinarith [sq_nonneg Y]⟩
  have hy : |Y| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg X],by nlinarith [sq_nonneg X]⟩
  have ha := arc hp ht hθ
  unfold μ at ha
  constructor
  · exact (by norm_num : (1:ℝ)/100000 ≤ 1/23040).trans
      (SymbolFamily.direction_lower ha hv hk hx hy (unit hp hθ)
        ((sym_smooth hp hθ X Y).differentiableAt (by simp)) (e_line p θ Y X))
  intro hj
  have h : j ≠ 0 := by intro hh; exact hj (by simp [order,hh])
  have hh : 1/4 < X^2+Y^2 := lt_of_not_ge (fun he => hψ (psi_inner h he))
  have hl : 1/2 ≤ length X Y := by
    unfold length
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  exact (by linarith : 1/100000 ≤ length X Y / 23040).trans
    (SymbolFamily.value_lower ha hv hk hx hy)

/-- Pointwise identity on the whole angular interval, including zeros of the symbol. -/
theorem resolve (hp : p ∈ compactBox) (ht : 0 < τ p)
    (hv : 0 < v p) (hk : 48*v p*2 ≤ 1/23040)
    (hθ : θ ∈ window) (j : ℕ) (X Y : ℝ) :
    let g := (p,θ,Y,X)
    sym g ^ order j * value j false g - sym g ^ (order j+1) * value j true g = f j g :=
  Primitive.resolve (order j) (f_smooth j).contDiffAt (sym_smooth hp hθ X Y)
    (e_smooth hp hθ X Y) (regular hp ht hv hk hθ)

/-- The powers in the identity are powers of the full complex deletion symbol. -/
theorem original (hp : p ∈ compactBox) (ht : 0 < τ p)
    (hv : 0 < v p) (hk : 48*v p*2 ≤ 1/23040)
    (hθ : θ ∈ window) {a b : ℝ} (hd : 1-a-b = D (l p) (μ p)) (he : b-a = E (l p) (μ p))
    (j : ℕ) (X Y : ℝ) :
    let g := (p,θ,Y,X)
    let w := GraphPhase.w (τ p) (l p) θ + k p*X
    let z := GraphPhase.z (τ p) (μ p) θ + k p*(Y/τ p)
    let m := pulled a b (τ p*θ) w z / (k p:ℂ)
    m ^ order j * value j false g - m ^ (order j+1) * value j true g =
      ↑(SectorGate.cut (τ p) θ * psi j X Y) := by
  have ha := arc hp ht hθ
  unfold μ at ha hd he
  have hz := SymbolFamily.Z_eq ha hd he hv X Y 0 0 0
  simp only [zero_mul,add_zero] at hz
  have h := resolve hp ht hv hk hθ j X Y
  dsimp only [sym] at h
  rw [hz] at h
  simp only [scaled,zero_mul,add_zero] at h
  exact h

end ProfilesFixed
