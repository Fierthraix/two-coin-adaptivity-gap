import GlobalMass
/-! Explicit phase for the first graph (7) on any arc in the positive quadrant.
    Its first derivative changes monotonicity at most once. -/
noncomputable section
namespace GraphPhase
open Real Set

variable {a b τ l μ X Y d x : ℝ}

def A (τ l x : ℝ) := cos (τ*x)^2 + l^2*sin (τ*x)^2
def B (τ μ x : ℝ) := sin (τ*x)^2 + μ^2*cos (τ*x)^2
def w (τ l x : ℝ) := arctan (l*sin (τ*x)/cos (τ*x))
def z (τ μ x : ℝ) := -arctan (μ*cos (τ*x)/sin (τ*x))
def phase (τ l μ X Y d x : ℝ) := 2*τ*d*x + X*w τ l x + Y*z τ μ x
def v (τ l μ X Y d x : ℝ) := 2*τ*d + τ*(X*l/A τ l x + Y*μ/B τ μ x)
def accel (τ l μ X Y x : ℝ) :=
  2*τ^2*sin (τ*x)*cos (τ*x)*
    (X*l*(1-l^2)/(A τ l x)^2 - Y*μ*(1-μ^2)/(B τ μ x)^2)

theorem w' (hc : 0 < cos (τ*x)) :
    HasDerivAt (w τ l) (τ*l/A τ l x) x := by
  have ht := (hasDerivAt_id' x).const_mul τ
  have h := ((ht.sin.const_mul l).div ht.cos hc.ne').arctan
  convert h using 1 <;> try rfl
  unfold A
  simp only [Pi.div_apply,mul_one]
  rw [show 1+(l*sin (τ*x)/cos (τ*x))^2 =
      (cos (τ*x)^2+l^2*sin (τ*x)^2)/cos (τ*x)^2 by field_simp]
  field_simp
  linear_combination -(τ*l) * sin_sq_add_cos_sq (τ*x)

theorem z' (hs : 0 < sin (τ*x)) :
    HasDerivAt (z τ μ) (τ*μ/B τ μ x) x := by
  have ht := (hasDerivAt_id' x).const_mul τ
  have h := ((ht.cos.const_mul μ).div ht.sin hs.ne').arctan.neg
  convert h using 1 <;> try rfl
  unfold B
  simp only [Pi.div_apply,mul_one]
  rw [show 1+(μ*cos (τ*x)/sin (τ*x))^2 =
      (sin (τ*x)^2+μ^2*cos (τ*x)^2)/sin (τ*x)^2 by field_simp]
  field_simp
  linear_combination -(τ*μ) * sin_sq_add_cos_sq (τ*x)

theorem phase' (hs : 0 < sin (τ*x)) (hc : 0 < cos (τ*x)) :
    HasDerivAt (phase τ l μ X Y d) (v τ l μ X Y d x) x := by
  have h := (((hasDerivAt_id' x).const_mul (2*τ*d)).add
    ((w' (l:=l) hc).const_mul X)).add ((z' (μ:=μ) hs).const_mul Y)
  convert h using 1 <;> try rfl
  unfold v
  ring

theorem Ap (l : ℝ) (hc : 0 < cos (τ*x)) : 0 < A τ l x := by unfold A; positivity
theorem Bp (μ : ℝ) (hs : 0 < sin (τ*x)) : 0 < B τ μ x := by unfold B; positivity

theorem v' (hs : 0 < sin (τ*x)) (hc : 0 < cos (τ*x)) :
    HasDerivAt (v τ l μ X Y d) (accel τ l μ X Y x) x := by
  have ht := (hasDerivAt_id' x).const_mul τ
  have hA := (ht.cos.pow 2).add ((ht.sin.pow 2).const_mul (l^2))
  have hB := (ht.sin.pow 2).add ((ht.cos.pow 2).const_mul (μ^2))
  have h₁ := (hasDerivAt_const x (X*l)).div hA (Ap l hc).ne'
  have h₂ := (hasDerivAt_const x (Y*μ)).div hB (Bp μ hs).ne'
  have h := ((h₁.add h₂).const_mul τ).const_add (2*τ*d)
  convert h using 1 <;> try rfl
  unfold accel A B
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

/-- Transfer monotonicity of the sign of a derivative to two monotone intervals. -/
def side (v : ℝ → ℝ) (a b : ℝ) := MonotoneOn v (Icc a b) ∨ AntitoneOn v (Icc a b)

theorem splitSign {g f v : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt v (f x) x)
    (hg : MonotoneOn g (Icc a b)) (hc : ContinuousOn g (Icc a b))
    (h : ∀ u w, Icc u w ⊆ Icc a b →
      ((∀ x ∈ Icc u w, g x ≤ 0) ∨ (∀ x ∈ Icc u w, 0 ≤ g x)) →
      ((∀ x ∈ Icc u w, f x ≤ 0) ∨ (∀ x ∈ Icc u w, 0 ≤ f x))) :
    ∃ y ∈ Icc a b, side v a y ∧ side v y b := by
  have h0 : ∃ y ∈ Icc a b,
      ((∀ x ∈ Icc a y, g x ≤ 0) ∨ (∀ x ∈ Icc a y, 0 ≤ g x)) ∧
      ((∀ x ∈ Icc y b, g x ≤ 0) ∨ (∀ x ∈ Icc y b, 0 ≤ g x)) := by
    by_cases ha : 0 ≤ g a
    · exact ⟨a,left_mem_Icc.mpr hab,Or.inr (fun x hx => by
        rw [Icc_self,mem_singleton_iff] at hx; exact hx.symm ▸ ha),
        Or.inr (fun x hx => ha.trans (hg (left_mem_Icc.mpr hab) hx hx.1))⟩
    by_cases hb : g b ≤ 0
    · exact ⟨b,right_mem_Icc.mpr hab,Or.inl (fun x hx =>
        (hg hx (right_mem_Icc.mpr hab) hx.2).trans hb),
        Or.inl (fun x hx => by rw [Icc_self,mem_singleton_iff] at hx; exact hx.symm ▸ hb)⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Icc (g a) (g b)
      from ⟨le_of_not_ge ha,le_of_not_ge hb⟩)
    exact ⟨y,hy,Or.inl (fun x hx =>
      (hg ⟨hx.1,hx.2.trans hy.2⟩ hy hx.2).trans he.le),
      Or.inr (fun x hx => he.ge.trans (hg hy ⟨hy.1.trans hx.1,hx.2⟩ hx.1))⟩
  have hh (u w : ℝ) (hs : Icc u w ⊆ Icc a b) (he : (∀ x ∈ Icc u w, g x ≤ 0) ∨
      (∀ x ∈ Icc u w, 0 ≤ g x)) : side v u w := by
    have hv : ContinuousOn v (Icc u w) := fun x hx =>
      (hd x (hs hx)).continuousAt.continuousWithinAt
    have hv' (x) (hx : x ∈ interior (Icc u w)) :=
      (hd x (hs (interior_subset hx))).hasDerivWithinAt (s:=interior (Icc u w))
    rcases h u w hs he with hh|hh
    · exact Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        hv hv' (fun x hx => hh x (interior_subset hx)))
    · exact Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
        hv hv' (fun x hx => hh x (interior_subset hx)))
  obtain ⟨y,hy,h₁,h₂⟩ := h0
  exact ⟨y,hy,hh _ _ (Icc_subset_Icc le_rfl hy.2) h₁,hh _ _ (Icc_subset_Icc hy.1 le_rfl) h₂⟩

def ratio (τ l μ x : ℝ) := (B τ μ x/A τ l x)^2

theorem increasing (ht : 0 < τ) (hl : l^2 ≤ 1) (hm : μ^2 ≤ 1)
    (hs : ∀ x ∈ Icc a b, 0 < sin (τ*x)) (hc : ∀ x ∈ Icc a b, 0 < cos (τ*x)) :
    MonotoneOn (ratio τ l μ) (Icc a b) := by
  have hder (x : ℝ) := ((hasDerivAt_id' x).const_mul τ).sin.pow 2
  have hsin : MonotoneOn (fun x => sin (τ*x)^2) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).hasDerivWithinAt)
    intro x hx
    have := hs x (interior_subset hx)
    have := hc x (interior_subset hx)
    positivity
  intro x hx y hy hxy
  have h := sub_nonneg.mpr (hsin hx hy hxy)
  change 0 ≤ sin (τ*y)^2 - sin (τ*x)^2 at h
  have he : A τ l y ≤ A τ l x := by
    unfold A
    linarith [sin_sq_add_cos_sq (τ*x),sin_sq_add_cos_sq (τ*y),mul_nonneg h (sub_nonneg.mpr hl)]
  have hf : B τ μ x ≤ B τ μ y := by
    unfold B
    linarith only [congrArg (fun r => μ^2*r) (sin_sq_add_cos_sq (τ*x)),
      congrArg (fun r => μ^2*r) (sin_sq_add_cos_sq (τ*y)),mul_nonneg h (sub_nonneg.mpr hm)]
  have h₁ := Ap l (hc x hx)
  have h₂ := Ap l (hc y hy)
  have h₃ := Bp μ (hs x hx)
  apply pow_le_pow_left₀ (div_nonneg h₃.le h₁.le)
  exact (div_le_div_of_nonneg_right hf h₁.le).trans
    (div_le_div_of_nonneg_left (h₃.le.trans hf) h₂ he)

theorem accel_eq (hs : 0 < sin (τ*x)) (hc : 0 < cos (τ*x)) (l μ X Y : ℝ) :
    accel τ l μ X Y x = (2*τ^2*sin (τ*x)*cos (τ*x)/(B τ μ x)^2) *
      (X*l*(1-l^2)*ratio τ l μ x - Y*μ*(1-μ^2)) := by
  have h₁ := Ap l hc
  have h₂ := Bp μ hs
  unfold accel ratio
  field_simp

theorem turn (hab : a ≤ b) (ht : 0 < τ) (hl : l^2 ≤ 1) (hm : μ^2 ≤ 1)
    (hs : ∀ x ∈ Icc a b, 0 < sin (τ*x)) (hc : ∀ x ∈ Icc a b, 0 < cos (τ*x)) (X Y d : ℝ) :
    ∃ y ∈ Icc a b, side (v τ l μ X Y d) a y ∧ side (v τ l μ X Y d) y b := by
  let p := X*l*(1-l^2)
  let q := Y*μ*(1-μ^2)
  let g := fun x => p*ratio τ l μ x-q
  have hg : ContinuousOn g (Icc a b) := by
    intro x hx
    have ht' := (hasDerivAt_id' x).const_mul τ
    have h₁ : ContinuousAt (B τ μ) x :=
      ((ht'.sin.pow 2).add ((ht'.cos.pow 2).const_mul (μ^2))).continuousAt
    have h₂ : ContinuousAt (A τ l) x :=
      ((ht'.cos.pow 2).add ((ht'.sin.pow 2).const_mul (l^2))).continuousAt
    have hr : ContinuousAt (ratio τ l μ) x := (h₁.div h₂ (Ap l (hc x hx)).ne').pow 2
    have hp : ContinuousAt (fun _ : ℝ => p) x := continuousAt_const
    have hq : ContinuousAt (fun _ : ℝ => q) x := continuousAt_const
    exact ((hp.mul hr).sub hq).continuousWithinAt
  have h0 := increasing ht hl hm hs hc
  have h1 (x) (hx : x ∈ Icc a b) : 0 ≤ 2*τ^2*sin (τ*x)*cos (τ*x)/(B τ μ x)^2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hs x hx).le) (hc x hx).le) (sq_nonneg _)
  have h2 (x) (hx : x ∈ Icc a b) (he : g x ≤ 0) : accel τ l μ X Y x ≤ 0 := by
    rw [accel_eq (hs x hx) (hc x hx)]
    exact mul_nonpos_of_nonneg_of_nonpos (h1 x hx) he
  have h3 (x) (hx : x ∈ Icc a b) (he : 0 ≤ g x) : 0 ≤ accel τ l μ X Y x := by
    rw [accel_eq (hs x hx) (hc x hx)]
    exact mul_nonneg (h1 x hx) he
  have hv (x) (hx : x ∈ Icc a b) : HasDerivAt (v τ l μ X Y d) (accel τ l μ X Y x) x :=
    v' (hs x hx) (hc x hx)
  rcases le_total 0 p with hp|hp
  · have hm' : MonotoneOn g (Icc a b) := fun _ hx _ hy h =>
      sub_le_sub (mul_le_mul_of_nonneg_left (h0 hx hy h) hp) le_rfl
    apply splitSign hab hv hm' hg
    intro u w hi he
    exact he.imp (fun e x hx => h2 x (hi hx) (e _ hx)) (fun e x hx => h3 x (hi hx) (e _ hx))
  · have hm' : AntitoneOn g (Icc a b) := fun _ hx _ hy h =>
      sub_le_sub (mul_le_mul_of_nonpos_left (h0 hx hy h) hp) le_rfl
    apply splitSign hab hv hm'.neg hg.neg
    intro u w hi he
    exact he.symm.imp (fun e x hx => h2 x (hi hx) (neg_nonneg.mp (e _ hx)))
      (fun e x hx => h3 x (hi hx) (neg_nonpos.mp (e _ hx)))

theorem partition (hab : a ≤ b) (ht : 0 < τ) (hl : l^2 ≤ 1) (hm : μ^2 ≤ 1)
    (hs : ∀ x ∈ Icc a b, 0 < sin (τ*x)) (hc : ∀ x ∈ Icc a b, 0 < cos (τ*x)) (X Y d : ℝ) :
    ∃ u : ℕ → ℝ, Monotone u ∧ u 0 = a ∧ u 2 = b ∧
      ∀ k < 2, side (v τ l μ X Y d) (u k) (u (k+1)) := by
  obtain ⟨y,hy,hs,ht⟩ := turn hab ht hl hm hs hc X Y d
  let u : ℕ → ℝ := fun i => if i = 0 then a else if i = 1 then y else b
  refine ⟨u,monotone_nat_of_le_succ ?_,rfl,rfl,?_⟩
  · intro k
    match k with
    | 0 => exact hy.1
    | 1 => exact hy.2
    | _+2 => exact le_rfl
  · intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact hs
    · exact ht

end GraphPhase
