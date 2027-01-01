import LocalMass

noncomputable section
namespace ShearMass
open Real Finset LocalMass Oscillatory

/-- Split an interval into bins of a prescribed size, retaining a linear cost. -/
theorem bins {ι : Type*} {F : Finset ι} {x w : ι → ℝ} {W δ A C : ℝ}
    (hd : 0 < δ) (hw : δ ≤ W) (hc : 0 ≤ C)
    (hx : ∀ i ∈ F, |x i-A| ≤ W)
    (hs : ∀ G ⊆ F, ∀ B : ℝ, (∀ i ∈ G, |x i-B| ≤ δ) → ∑ i ∈ G, w i ≤ C*δ) :
    ∑ i ∈ F, w i ≤ 3*C*W := by
  classical
  let f i := ⌊(x i-A+W)/δ⌋₊
  let M := ⌊2*W/δ⌋₊ + 1
  have hm (i) (hi : i ∈ F) : f i ∈ range M := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith [abs_le.mp (hx i hi)]) hd.le
  have one (j : ℕ) :
      (∑ i ∈ F with f i = j, w i) ≤ C * δ := by
    apply hs _ (filter_subset _ _) (A-W+j*δ)
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    have hu := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg
      (by linarith [abs_le.mp (hx i hi)] : 0 ≤ x i-A+W) hd.le))
    have hl := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x i-A+W)/δ))
    rw [← hj,abs_le]
    unfold f
    exact ⟨by linarith,by linarith⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply (sum_le_sum (fun j _ => one j)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have h : (M:ℝ)*δ ≤ 3*W := by
    have hp := hd.trans_le hw
    unfold M
    push_cast
    linarith [(le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ 2*W/δ by positivity))]
  linarith [mul_le_mul_of_nonneg_left h hc]

variable {N K F : ℕ} {H δ W Z p q s c : ℝ} {u v : ℝ} {G : Finset Cell}

def I (p : ℝ) (x : Cell) : ℝ := x.2.1 - x.1*p
def J (N : ℕ) (q : ℝ) (x : Cell) : ℝ := x.2.2 - ((N-x.1:ℕ):ℝ)*q

structure Assumptions (H δ p q s : ℝ) : Prop where
  large : 2 ≤ δ
  noise : √H ≤ δ
  hH : 0 ≤ H
  hp : p ∈ Set.Icc 0 1
  hq : q ∈ Set.Icc 0 1
  hs : |s| = 1

theorem square (h : Assumptions H δ p q s)
    (hc : Cube N K F 2 H p q G) (t : Tape.Tree)
    (h₁ : ∀ x ∈ G, |I p x-u| ≤ δ)
    (h₂ : ∀ x ∈ G, |I p x + s*J N q x-v| ≤ δ) :
    (∑ x ∈ G, fraction t N x) ≤ 3888*δ^2 := by
  have hd : 0 < δ := by linarith [h.large]
  have h₃ (k i j : ℕ) (hx : (k,i,j) ∈ G) :
      driftStrip K 2 H p δ u k i ∧ driftStrip F 2 H q (2*δ) ((v-u)/s) (N-k) j := by
    obtain ⟨_,⟨h1,h2,h3,h4,h5⟩,⟨j1,j2,j3,j4,j5⟩⟩ := hc k i j hx
    refine ⟨⟨h1,h2,h3,h4,h5,h₁ (k,i,j) hx⟩,⟨j1,j2,j3,j4,j5,?_⟩⟩
    change |J N q (k,i,j)-(v-u)/s| ≤ _
    have hn : s ≠ 0 := abs_pos.mp (by rw [h.hs]; norm_num)
    rw [←one_mul |J N q (k,i,j)-(v-u)/s|,←h.hs,←abs_mul,mul_sub,mul_div_cancel₀ _ hn]
    exact abs_le.mpr ⟨by linarith [abs_le.mp (h₁ (k,i,j) hx),abs_le.mp (h₂ (k,i,j) hx)],
      by linarith [abs_le.mp (h₁ (k,i,j) hx),abs_le.mp (h₂ (k,i,j) hx)]⟩
  apply (sumLocalStrips N K F 2 H p q δ (2*δ) u ((v-u)/s) (by norm_num) h.hH
    h.hp.1 h.hq.1 hd.le (by positivity) G h₃ t).trans
  have hp := (sqrt_le_sqrt (mul_le_of_le_one_left h.hH h.hp.2)).trans h.noise
  have hq := (sqrt_le_sqrt (mul_le_of_le_one_left h.hH h.hq.2)).trans h.noise
  apply (mul_le_mul (by linarith [h.large] : 324*(δ+2+√(p*H)) ≤ 972*δ)
    (by linarith [h.large] : 2*δ+2+√(q*H) ≤ 4*δ) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)


theorem rectangle (h : Assumptions H δ p q s)
    (hc : Cube N K F 2 H p q G) (t : Tape.Tree) (hw : δ ≤ W)
    (h₁ : ∀ x ∈ G, |I p x-u| ≤ W)
    (h₂ : ∀ x ∈ G, |I p x + s*J N q x-v| ≤ δ) :
    (∑ x ∈ G, fraction t N x) ≤ 11664*W*δ := by
  have hd : 0 < δ := by linarith [h.large]
  rw [show 11664*W*δ = 3*(3888*δ)*W by ring]
  apply bins hd hw (by positivity) h₁
  intro B hb A ha
  exact (square h (fun k i j hx => hc k i j (hb hx)) t ha (fun x hx => h₂ x (hb hx))).trans
    (le_of_eq (by ring))

/-- The shear c may grow, provided its effect across one noise bin fits W. -/
theorem sheared (h : Assumptions H δ p q s)
    (hc : Cube N K F 2 H p q G) (t : Tape.Tree)
    (hw : δ ≤ W) (hz : δ ≤ Z) (hcw : |c| *δ ≤ 5*W)
    (h₁ : ∀ x ∈ G, |4*I p x-(2+2*c)*(I p x+s*J N q x)-u| ≤ W)
    (h₂ : ∀ x ∈ G, |I p x+s*J N q x-v| ≤ 2*Z) :
    (∑ x ∈ G, fraction t N x) ≤ 279936*W*Z := by
  have hd : 0 < δ := by linarith [h.large]
  have hw' := hd.trans_le hw
  rw [show 279936*W*Z = 3*(11664*(4*W))*(2*Z) by ring]
  apply bins hd (by linarith : δ ≤ 2*Z) (by positivity) h₂
  intro B hb A ha
  apply rectangle (u:=(u+(2+2*c)*A)/4) h (fun k i j hx => hc k i j (hb hx)) t
    (by linarith : δ ≤ 4*W) _ ha
  intro x hx
  have he : |c * (I p x+s*J N q x-A)| ≤ 5*W := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ha x hx) (abs_nonneg _)).trans hcw
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (h₁ _ (hb hx)),abs_le.mp (ha x hx),
    abs_le.mp he,hw,hd]


def driftX (p q s : ℝ) := (1+s)/2-p-s*q
def driftY (p q s : ℝ) := (1-s)/2-p+s*q

theorem correctX (p q s u v : ℝ) (x : Cell) (hx : x.1 ≤ N)
    (he : driftX p q s = c*driftY p q s) :
    wide s x-u-c*(narrow s x-v) =
      4*I p x - (2+2*c)*(I p x+s*J N q x)-((2+2*c)*s*N*q+u-c*v) := by
  unfold wide narrow I J
  rw [Nat.cast_sub hx]
  unfold driftX driftY at he
  linear_combination (-2*(x.1:ℝ))*he

theorem correctY (p q s v : ℝ) (x : Cell) (hx : x.1 ≤ N) (K : ℕ) :
    I p x+s*J N q x-(v/2-s*N*q+K*driftY p q s) =
      (narrow s x-v)/2 - ((K:ℝ)-x.1)*driftY p q s := by
  unfold narrow I J driftY
  rw [Nat.cast_sub hx]
  ring

theorem local_box (h : Assumptions H δ p q s)
    (hc : Cube N K F 2 H p q G) (t : Tape.Tree)
    (hw : δ ≤ W) (hz : δ ≤ Z) (hcw : |c| * δ ≤ 5*W)
    (he : driftX p q s = c*driftY p q s) (hd : H*|driftY p q s| ≤ Z)
    (h₁ : ∀ x ∈ G, |wide s x-u-c*(narrow s x-v)| ≤ W)
    (h₂ : ∀ x ∈ G, |narrow s x-v| ≤ Z) :
    (∑ x ∈ G, fraction t N x) ≤ 279936*W*Z := by
  apply sheared (u:=(2+2*c)*s*N*q+u-c*v) (v:=v/2-s*N*q+K*driftY p q s)
    h hc t hw hz hcw
  · intro x hx
    rw [← correctX p q s u v x (hc _ _ _ hx).1 he]
    exact h₁ x hx
  intro x hx
  obtain ⟨hk,ha,_⟩ := hc x.1 x.2.1 x.2.2 hx
  have hK : |(K:ℝ)-x.1| ≤ H := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ha.1 : (x.1:ℝ) ≤ K))]
    exact ha.2.2.2.1
  have hs : |((K:ℝ)-x.1)*driftY p q s| ≤ Z := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hK (abs_nonneg _)).trans hd
  rw [correctY p q s v x hk K]
  exact abs_le.mpr ⟨by linarith [abs_le.mp (h₂ x hx),abs_le.mp hs],
    by linarith [abs_le.mp (h₂ x hx),abs_le.mp hs]⟩

end ShearMass
