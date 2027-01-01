import RareStrip

/-! Uniform source cost of a small-rate arc. The kernel hypothesis is
deterministic. The proof uses no assumption of independence on the policy. -/
noncomputable section
namespace RareStripCost
open Real Finset Oscillatory IntegerCounts Localization RareRoot
open CriticalGeometry (D E)

def A (x y S τ : ℝ) (q : Point) : ℝ :=
  max 1 (max (|Centered.X q|/S)
    (|Centered.Y q - E x y / D x y * Centered.X q|/(S*r x y*τ)))

def Q (a S τ : ℝ) := S*a*τ^3/10000

structure Profile (a x y S τ C : ℝ) (f : Point → ℂ) : Prop where
  all : ∀ q, ‖f q‖ ≤ C/(r x y*S^2)/√(1+Q a S τ)/(A x y S τ q)^7
  far : ∀ q, 10000*A x y S τ q*S*r x y < |Centered.X q + 2*D x y*Centered.d q| →
    ‖f q‖ ≤ C/(r x y*S^2)/(S*r x y*τ)/(A x y S τ q)^7

variable {N K F : ℕ} {a b x y S H τ C W : ℝ} {f : Point → ℂ} {G : Finset Cell}

theorem one (x y S τ : ℝ) (q : Point) : 1 ≤ A x y S τ q := le_max_left _ _

private theorem cube_root (hS : 0 < S) : (S^((1:ℝ)/3))^3 = S := by
  rw [← Real.rpow_mul_natCast hS.le]
  norm_num

private theorem comparison (hS : 1 ≤ S) (hH : S ≤ H) :
    S^((1:ℝ)/3) ≤ √H := by
  rw [Real.sqrt_eq_rpow]
  apply (Real.rpow_le_rpow_of_exponent_le hS (show (1:ℝ)/3 ≤ 1/2 by norm_num)).trans
  exact Real.rpow_le_rpow (zero_le_one.trans hS) hH (by norm_num)

/-- At the tangent, the cubic angular scale absorbs the transverse radius. -/
theorem gain_near (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H) (ht : 0 < τ) :
    (r x y*τ+1/√H)/√(1+Q a S τ) ≤ 101/S^((1:ℝ)/3) := by
  have hp := zero_lt_one.trans_le hS
  have hH₀ := hp.trans_le hH
  have ha := h.a0
  have hr := h.rpos
  have hq : 0 < Q a S τ := by unfold Q; positivity
  have hq₁ : 1 ≤ √(1+Q a S τ) := one_le_sqrt.mpr (by linarith)
  have hr₃ : (r x y)^3 ≤ 100*a := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (h.r_le.trans (sub_le_self _ (sq_nonneg _)))).trans h.rhi
  have h₁ : r x y*τ*S^((1:ℝ)/3) ≤ 100*√(1+Q a S τ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,mul_pow,cube_root hp,mul_pow,pow_succ (√_),sq_sqrt (by positivity)]
    have hq₂ := le_mul_of_one_le_right (show 0 ≤ 1+Q a S τ by positivity) hq₁
    have hg := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr₃ (pow_nonneg ht.le 3)) hp.le
    unfold Q at *
    linarith only [hg,hq₂]
  have h₂ : 1/√H*S^((1:ℝ)/3) ≤ √(1+Q a S τ) := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one_of_le₀ (comparison hS hH) (sqrt_nonneg _)).trans hq₁
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁,h₂]

private theorem small_enough (h : Rates a b x y) (hS : 1 ≤ S) (ha : 1 ≤ a^5*S^2) :
    S^((1:ℝ)/3) ≤ S*a*√a := by
  have hp := zero_lt_one.trans_le hS
  have ha₀ := h.a0
  have h₁ : 1 ≤ S^4*a^9 := by
    have hh := one_le_pow₀ ha (n:=2)
    rw [mul_pow,←pow_mul,←pow_mul] at hh
    rw [mul_comm]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha₀.le (by linarith only [h.a1]) (by decide))
      (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt ha₀.le]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [←pow_mul,mul_comm 2 3,pow_mul,cube_root hp]
  exact (le_mul_of_one_le_right (sq_nonneg _) h₁).trans_eq (by ring)

private theorem angular (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (ht : 0 < τ) (hs : Scale a τ S) : 1 ≤ √a*τ*√H := by
  have hp := h.a0
  have hh := zero_le_one.trans (hS.trans hH)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt hh,one_pow]
  exact (le_trans (by norm_num : (1:ℝ) ≤ 10^40) hs).trans
    (mul_le_mul_of_nonneg_left hH (by positivity))

/-- Away from the tangent an extra factor S*r*τ compensates for the
larger region. The power condition handles the sampling noise. -/
theorem gain_far (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (ht : 0 < τ) (hs : Scale a τ S) (ha : 1 ≤ a^5*S^2) :
    (r x y*τ+1/√H)/(r x y*(S*r x y*τ)) ≤ 2/S^((1:ℝ)/3) := by
  have hp := zero_lt_one.trans_le hS
  have hh := hp.trans_le hH
  have ha₀ := h.a0
  have hr := h.rpos
  have hs₁ := small_enough h hS ha
  have hs₂ : S^((1:ℝ)/3) ≤ S*r x y := hs₁.trans
    ((mul_le_of_le_one_right (by positivity)
      (Real.sqrt_le_one.mpr (by linarith only [h.a1]))).trans
      (mul_le_mul_of_nonneg_left h.rlo hp.le))
  have h₁ := mul_le_mul_of_nonneg_left hs₂ (mul_nonneg hr.le ht.le)
  have h₂ : 1/√H*S^((1:ℝ)/3) ≤ r x y*(S*r x y*τ) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    apply hs₁.trans
    apply (le_mul_of_one_le_right (by positivity) (angular h hS hH ht hs)).trans
    rw [show S*a*√a*(√a*τ*√H) = S*a*(√a)^2*τ*√H by ring, sq_sqrt ha₀.le,
      show S*a*a*τ*√H = a*(S*a*τ)*√H by ring]
    gcongr <;> exact h.rlo
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁,h₂]


private theorem tail {B L : ℝ} {d g : Cell → ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hd : ∀ i, 1 ≤ d i)
    (t : Tape.Tree) (hb : ∀ T ⊆ G, ∀ W : ℝ, 1 ≤ W → (∀ i ∈ T, d i ≤ W) →
      (∑ i ∈ T, fraction t N i) ≤ B*W^2)
    (hg : ∀ i ∈ G, g i ≤ L/(d i)^7) :
    (∑ i ∈ G, fraction t N i * g i) ≤ 8*B*L := by
  let rad := fun i => d i - 1
  have hh (T : Finset Cell) (W : ℝ) (hT : T ⊆ G) (hw : 1 ≤ W)
      (hs : ∀ i ∈ T, rad i ≤ W) : (∑ i ∈ T, fraction t N i) ≤ 4*B*W^2 := by
    have he (i) (hi : i ∈ T) : d i ≤ 2*W := by
      have h := hs i hi
      unfold rad at h
      linarith only [h,hw]
    exact (hb T hT (2*W) (by linarith only [hw]) he).trans_eq (by ring)
  have hs := LocalMass.shellSum G (fraction t N) rad (4*B)
    (fun _ _ => fractionNonneg _ _ _) (fun i _ => sub_nonneg.mpr (hd i)) (by positivity) hh
  rw [show 8*B*L = 2*(4*B)*L by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right hs hL)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [show 1+rad i = d i by unfold rad; ring, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (fractionNonneg _ _ _)
  exact (hg i hi).trans (div_le_div_of_nonneg_left hL
    (pow_pos (zero_lt_one.trans_le (hd i)) _) (pow_le_pow_right₀ (hd i) (by decide)))

private theorem axes {q : Point} (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (ht : 0 < τ) (hw : 1 ≤ W) (hw' : A x y S τ q ≤ W) :
    |Centered.X q| ≤ W*H ∧
    |Centered.Y q - E x y / D x y * Centered.X q| ≤ W*H*r x y*τ := by
  have hp := zero_lt_one.trans_le hS
  have hr := h.rpos
  have hw₀ := zero_lt_one.trans_le hw
  obtain ⟨hx,hy⟩ := max_le_iff.mp (max_le_iff.mp hw').2
  exact ⟨((div_le_iff₀ hp).mp hx).trans (mul_le_mul_of_nonneg_left hH hw₀.le),
    ((div_le_iff₀ (by positivity)).mp hy).trans
      (by rw [←mul_assoc,←mul_assoc];gcongr)⟩

def nearC := 8 * RareStrip.massC * (10000:ℝ)^2 * 101
def farC := 8 * RareStrip.massC * 2
def costC := nearC + farC

theorem costC_pos : 0 < costC := by
  have := RareStrip.massC_pos
  unfold costC nearC farC
  positivity

theorem near (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (hr : √H ≤ H*r x y) (ht : 0 < τ) (hC : 0 < C) (hp : Profile a x y S τ C f)
    (hc : LocalMass.Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point)
    (hnear : ∀ i ∈ G, |Centered.X (embed i-z) + 2*D x y*Centered.d (embed i-z)| ≤
        10000*A x y S τ (embed i-z)*S*r x y) :
    (∑ i ∈ G, fraction tree N i * ‖f (embed i-z)‖) ≤
      nearC*C*(H/S)^2/S^((1:ℝ)/3) := by
  have hs₀ := zero_lt_one.trans_le hS
  have hH₀ := hs₀.trans_le hH
  have ha := h.a0
  have hr₀ := h.rpos
  have hq₀ : 0 < Q a S τ := by unfold Q; positivity
  have hm := RareStrip.massC_pos
  let B := RareStrip.massC*10000^2*H^2*r x y*(r x y*τ+1/√H)
  have hb (T : Finset Cell) (hT : T ⊆ G) (W : ℝ) (hw : 1 ≤ W)
      (hw' : ∀ i ∈ T, A x y S τ (embed i-z) ≤ W) :
      (∑ i ∈ T, fraction tree N i) ≤ B*W^2 := by
    have he : W ≤ 10000*W := by linarith only [hw]
    have h₁ := hw.trans he
    apply le_trans (RareStrip.tangent_at z h (hS.trans hH) hr ht h₁
      (G:=T) (K:=K) (F:=F) (fun k i j hi => hc k i j (hT hi)) tree ?_ ?_)
    · exact le_of_eq (by unfold B; ring)
    · intro i hi
      exact (axes h hS hH ht hw (hw' i hi)).2.trans (by gcongr)
    · intro i hi
      exact (hnear i (hT hi)).trans (by gcongr; exact hw' i hi)
  apply (tail (L:=C/(r x y*S^2)/√(1+Q a S τ)) (d:=fun i => A x y S τ (embed i-z))
    (by unfold B; positivity) (by positivity) (fun _ => one _ _ _ _ _) tree hb
    (fun i _ => hp.all (embed i-z))).trans
  have he := mul_le_mul_of_nonneg_left (gain_near h hS hH ht)
    (by positivity : 0 ≤ 8*RareStrip.massC*10000^2*C*(H/S)^2)
  apply le_trans _ (he.trans_eq (by unfold nearC; ring))
  exact le_of_eq (by unfold B; field_simp)


theorem far (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (ht : 0 < τ) (hs : Scale a τ S) (ha : 1 ≤ a^5*S^2)
    (hC : 0 < C) (hp : Profile a x y S τ C f)
    (hc : LocalMass.Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point)
    (hfar : ∀ i ∈ G, 10000*A x y S τ (embed i-z)*S*r x y <
       |Centered.X (embed i-z) + 2*D x y*Centered.d (embed i-z)|) :
    (∑ i ∈ G, fraction tree N i * ‖f (embed i-z)‖) ≤
      farC*C*(H/S)^2/S^((1:ℝ)/3) := by
  have hs₀ := zero_lt_one.trans_le hS
  have hH₀ := hs₀.trans_le hH
  have hr₀ := h.rpos
  have hm := RareStrip.massC_pos
  let B := RareStrip.massC*H^2*(r x y*τ+1/√H)
  have hb (T : Finset Cell) (hT : T ⊆ G) (W : ℝ) (hw : 1 ≤ W)
      (hw' : ∀ i ∈ T, A x y S τ (embed i-z) ≤ W) :
      (∑ i ∈ T, fraction tree N i) ≤ B*W^2 := by
    apply le_trans (RareStrip.box_at z h (hS.trans hH) ht hw
      (G:=T) (K:=K) (F:=F) (fun k i j hi => hc k i j (hT hi)) tree
      (fun i hi => (axes h hS hH ht hw (hw' i hi)).2)
      (fun i hi => (axes h hS hH ht hw (hw' i hi)).1))
    exact le_of_eq (by unfold B; ring)
  apply (tail (L:=C/(r x y*S^2)/(S*r x y*τ)) (d:=fun i => A x y S τ (embed i-z))
    (by unfold B; positivity) (by positivity) (fun _ => one _ _ _ _ _) tree hb
    (fun i hi => hp.far (embed i-z) (hfar i hi))).trans
  have he := mul_le_mul_of_nonneg_left (gain_far h hS hH ht hs ha)
    (by positivity : 0 ≤ 8*RareStrip.massC*C*(H/S)^2)
  apply le_trans _ (he.trans_eq (by unfold farC; ring))
  exact le_of_eq (by unfold B; field_simp)

/-- Combine the tangent and off-tangent estimates at any integer source. -/
theorem bound (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (hr : √H ≤ H*r x y) (ht : 0 < τ) (hs : Scale a τ S) (ha : 1 ≤ a^5*S^2)
    (hC : 0 < C) (hp : Profile a x y S τ C f)
    (hc : LocalMass.Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point) :
    (∑ i ∈ G, fraction tree N i * ‖f (embed i-z)‖) ≤
      costC*C*(H/S)^2/S^((1:ℝ)/3) := by
  let close (i : Cell) := |Centered.X (embed i-z) + 2*D x y*Centered.d (embed i-z)| ≤
    10000*A x y S τ (embed i-z)*S*r x y
  rw [← sum_filter_add_sum_filter_not G close,costC,add_mul,add_mul,add_div]
  exact add_le_add
    (near h hS hH hr ht hC hp (K:=K) (F:=F)
      (fun k i j hi => hc k i j (mem_filter.mp hi).1) tree z
      (fun _ hi => (mem_filter.mp hi).2))
    (far h hS hH ht hs ha hC hp (K:=K) (F:=F)
      (fun k i j hi => hc k i j (mem_filter.mp hi).1) tree z
      (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2))

/-- The power condition already implies that the radial width exceeds
the noise scale, even when r is replaced by its lower bound a. -/
theorem noise (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (ha : 1 ≤ a^5*S^2) : √H ≤ H*r x y := by
  have ha₀ := h.a0
  have hp := zero_lt_one.trans_le hS
  have hh := hp.trans_le hH
  have he : 1 ≤ a^2*S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,←pow_mul]
    exact ha.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha₀.le (by linarith only [h.a1]) (by decide))
      (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left h.rlo hh.le)
  rw [sqrt_le_iff,mul_pow]
  exact ⟨by positivity,(le_mul_of_one_le_right hh.le
    (he.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _)))).trans_eq (by ring)⟩

theorem of_scale (h : Rates a b x y) (hS : 1 ≤ S) (hH : S ≤ H)
    (ht : 0 < τ) (hs : Scale a τ S) (ha : 1 ≤ a^5*S^2)
    (hC : 0 < C) (hp : Profile a x y S τ C f)
    (hc : LocalMass.Cube N K F 2 H a b G) (tree : Tape.Tree) (z : Point) :
    (∑ i ∈ G, fraction tree N i * ‖f (embed i-z)‖) ≤
      costC*C*(H/S)^2/S^((1:ℝ)/3) :=
  bound h hS hH (noise h hS hH ha) ht hs ha hC hp hc tree z

end RareStripCost

