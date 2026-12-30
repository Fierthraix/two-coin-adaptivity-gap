import Oscillatory

noncomputable section
namespace LocalMass
open Tape Oscillatory Finset
open scoped Real

/-! Critical policy mass in §4.6. The slack radius R can exceed H to absorb
fixed constants in the cube, rate separation and sampling bounds. The sign s
allows the two dual coordinates to be exchanged without altering the tree. -/

def X (x : Cell) : ℝ := 2*x.2.1 - 2*(x.2.2:ℝ) - 2*x.1
def Y (x : Cell) : ℝ := 2*x.2.1 + 2*(x.2.2:ℝ)
def wide (s : ℝ) (x : Cell) : ℝ := 2*x.2.1 - 2*s*x.2.2 - (1+s)*x.1
def narrow (s : ℝ) (x : Cell) : ℝ := 2*x.2.1 + 2*s*x.2.2 - (1-s)*x.1

/-- The positional and empirical rate hypotheses common to all translated strips. -/
def admissible (K : ℕ) (D T p : ℝ) (k i : ℕ) : Prop :=
  k ≤ K ∧ 1 ≤ k ∧ T ≤ (k:ℝ) ∧ (K:ℝ)-k ≤ T ∧ T*|(i:ℝ)/k-p| ≤ D

def Cube (n K L : ℕ) (D T p q : ℝ) (E : Finset Cell) : Prop :=
  ∀ k i j, (k,i,j) ∈ E → k ≤ n ∧
    admissible K D T p k i ∧ admissible L D T q (n-k) j

/-- At s = 1 the slow drift is p-q. At s = -1 it is p+q-1. -/
structure Geometry (D T p q R τ s : ℝ) : Prop where
  one : 1 ≤ D
  time : 0 ≤ T
  p0 : 0 ≤ p
  p1 : p ≤ 1
  q0 : 0 ≤ q
  q1 : q ≤ 1
  pos : 0 < τ
  small : τ ≤ 1
  scale : D ≤ R*τ
  noise : √T ≤ R*τ
  span : T * |1-2*p| ≤ R
  slow : T * |p-s*q-(1-s)/2| ≤ R*τ
  sign : |s| = 1

variable {n K L : ℕ} {D T p q R H τ s A : ℝ} {E : Finset Cell}

theorem Geometry.ofCube (hD : 1 ≤ D) (hT : 0 ≤ T) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hd : D ≤ R*τ) (ht : √T ≤ R*τ) (ht' : T ≤ R) (hslow : |p-q| ≤ τ) :
    Geometry D T p q R τ 1 := by
  refine ⟨hD,hT,hp,hp',hq,hq',hτ,hτ',hd,ht,?_,?_,abs_one⟩
  · exact (mul_le_of_le_one_right hT (abs_le.mpr ⟨by linarith,by linarith⟩)).trans ht'
  · simp only [one_mul,sub_self,zero_div,sub_zero]
    exact mul_le_mul ht' hslow (abs_nonneg _) (hT.trans ht')

theorem Geometry.radius (h : Geometry D T p q R τ s) : 0 < R := by
  have hr : 0 < R*τ := by linarith only [h.one,h.scale]
  exact pos_of_mul_pos_left hr h.pos.le

private def anchor (K : ℕ) (p u v : ℝ) := (u+v)/4 + (K:ℝ)*(1-2*p)/2
private def center (n K : ℕ) (p q s v : ℝ) :=
  v/2 - s*n*q - (K:ℝ)*(p-s*q-(1-s)/2)

private theorem centered (h : Geometry D T p q R τ s) (ha : 1 ≤ A)
    {k i j : ℕ} (hk : k ≤ n) (hk' : admissible K D T p k i) {u v : ℝ}
    (hx : |wide s (k,i,j)-u| ≤ A*R) (hy : |narrow s (k,i,j)-v| ≤ A*R*τ) :
    |(i:ℝ)-k*p-anchor K p u v| ≤ A*R ∧
    |(i:ℝ)-k*p+s*((j:ℝ)-((n-k:ℕ):ℝ)*q)-center n K p q s v| ≤ 3*(A*R*τ)/2 := by
  have hr := h.radius
  have ha' : 0 < A := by linarith only [ha]
  have h1 : R ≤ A*R := le_mul_of_one_le_left hr.le ha
  have h2 : R*τ ≤ A*R*τ := mul_le_mul_of_nonneg_right h1 h.pos.le
  have h3 : A*R*τ ≤ A*R := mul_le_of_le_one_right (by positivity) h.small
  have hb : |(K:ℝ)-k| ≤ T := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk'.1 : (k:ℝ) ≤ K))]
    exact hk'.2.2.2.1
  have hd (b : ℝ) : |((K:ℝ)-k)*b| ≤ T*|b| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h4 := (hd _).trans (h.span.trans h1)
  have h5 := (hd _).trans (h.slow.trans h2)
  simp only [wide,narrow,abs_le] at hx hy h4 h5
  simp only [anchor,center,Nat.cast_sub hk,abs_le]
  exact ⟨⟨by linarith only [hx,hy,h3,h4],by linarith only [hx,hy,h3,h4]⟩,
    ⟨by linarith only [hy,h5],by linarith only [hy,h5]⟩⟩

private def bucket (p a B τ : ℝ) (x : Cell) : ℕ :=
  ⌊((x.2.1:ℝ)-x.1*p-a+B)/(B*τ)⌋₊

private def mid (a B τ : ℝ) (r : ℕ) := a-B+((r:ℝ)+1/2)*(B*τ)

private theorem locate {B a : ℝ} (hb : 0 < B) (ht : 0 < τ) {k i j : ℕ}
    (h : |(i:ℝ)-k*p-a| ≤ B) :
    bucket p a B τ (k,i,j) ∈ range (⌊2/τ⌋₊+1) ∧
    |(i:ℝ)-k*p-mid a B τ (bucket p a B τ (k,i,j))| ≤ (B*τ)/2 := by
  let z := (i:ℝ)-k*p-a+B
  have hz : 0 ≤ z := by unfold z; linarith only [abs_le.mp h]
  have hu : z/(B*τ) ≤ 2/τ := by
    field_simp
    unfold z; linarith only [abs_le.mp h]
  have hl := (le_div_iff₀ (by positivity : 0 < B*τ)).mp (Nat.floor_le
    (show 0 ≤ z/(B*τ) by positivity))
  have hh := (div_lt_iff₀ (by positivity : 0 < B*τ)).mp (Nat.lt_floor_add_one (z/(B*τ)))
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hu)),?_⟩
  change |(i:ℝ)-k*p-mid a B τ ⌊z/(B*τ)⌋₊| ≤ _
  unfold mid z at *
  rw [abs_le]
  constructor <;> linarith only [hl,hh]

private theorem secondStrip {a b A C Z : ℝ} (hs : |s| = 1)
    (ha : |a-A| ≤ Z/2) (hb : |a+s*b-C| ≤ 3*Z/2) :
    |b-(C-A)/s| ≤ 2*Z := by
  have ne : s ≠ 0 := by intro h; rw [h,abs_zero] at hs; norm_num at hs
  rw [← one_mul |b-(C-A)/s|, ← hs, ← abs_mul, mul_sub, mul_div_cancel₀ _ ne]
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

private theorem oneBox (h : Geometry D T p q R τ s) (ha : 1 ≤ A) (t : Tape.Tree)
    (a b : ℝ)
    (hs : ∀ k i j, (k,i,j) ∈ E →
      driftStrip K D T p (A*R*τ/2) a k i ∧
      driftStrip L D T q (2*(A*R*τ)) b (n-k) j) :
    (∑ x ∈ E, fraction t n x) ≤ 3240*(A*R*τ)^2 := by
  have hR := h.radius
  have hτ := h.pos
  have hA : 0 < A := by linarith only [ha]
  have hB : R*τ ≤ A*R*τ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hR.le ha) hτ.le
  have hD := h.scale.trans hB
  have h₁ := (Real.sqrt_le_sqrt (mul_le_of_le_one_left h.time h.p1)).trans (h.noise.trans hB)
  have h₂ := (Real.sqrt_le_sqrt (mul_le_of_le_one_left h.time h.q1)).trans (h.noise.trans hB)
  refine (sumLocalStrips n K L D T p q _ _ a b h.one h.time h.p0 h.q0
    (by positivity) (by positivity) E hs t).trans ?_
  have hD' : 0 < D := by linarith only [h.one]
  refine (mul_le_mul (show 324*(A*R*τ/2+D+√(p*T)) ≤ 810*(A*R*τ) by linarith only [hD,h₁])
    (show 2*(A*R*τ)+D+√(q*T) ≤ 4*(A*R*τ) by linarith only [hD,h₂])
    (by positivity) (by positivity)).trans ?_
  right; ring

/-- The local anisotropic box estimate, for either ordering of the axes.
The centers u and v are arbitrary. No bound on the number of cells is needed. -/
theorem box (h : Geometry D T p q R τ s) (hc : Cube n K L D T p q E)
    (ha : 1 ≤ A) {u v : ℝ}
    (hs : ∀ x ∈ E, |wide s x-u| ≤ A*R ∧ |narrow s x-v| ≤ A*R*τ)
    (t : Tape.Tree) :
    (∑ x ∈ E, fraction t n x) ≤ 9720*A^2*R^2*τ := by
  let a := anchor K p u v
  let c := center n K p q s v
  let g := bucket p a (A*R) τ
  let J := ⌊2/τ⌋₊+1
  have hR := h.radius
  have hτ := h.pos
  have hA : 0 < A := by linarith only [ha]
  have hB : 0 < A*R := by positivity
  have bound (k i j : ℕ) (hx : (k,i,j) ∈ E) :=
    centered h ha (hc k i j hx).1 (hc k i j hx).2.1 (hs _ hx).1 (hs _ hx).2
  have hg : ∀ x ∈ E, g x ∈ range J := by
    rintro ⟨k,i,j⟩ hx
    exact (locate (j:=j) hB hτ (bound k i j hx).1).1
  have hsub (r : ℕ) :
      (∑ x ∈ E with g x = r, fraction t n x) ≤ 3240*(A*R*τ)^2 := by
    let b := mid a (A*R) τ r
    apply oneBox (n:=n) (K:=K) (L:=L) h ha t b ((c-b)/s)
    intro k i j hx
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    obtain ⟨_,⟨h1,h2,h3,h4,h5⟩,⟨j1,j2,j3,j4,j5⟩⟩ := hc k i j hm
    obtain ⟨ha',hc'⟩ := bound k i j hm
    have hx' : |(i:ℝ)-k*p-b| ≤ A*R*τ/2 := by
      unfold b
      rw [← hr]
      exact (locate (j:=j) hB hτ ha').2
    exact ⟨⟨h1,h2,h3,h4,h5,hx'⟩,⟨j1,j2,j3,j4,j5,secondStrip h.sign hx' hc'⟩⟩
  rw [← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (fun r _ => hsub r)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hj : (J:ℝ)*τ ≤ 3 := by
    unfold J
    rw [Nat.cast_add,Nat.cast_one]
    have hu := (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity : 0 ≤ 2/τ))
    linarith only [hu,h.small]
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ A^2*R^2*τ by positivity)]

private theorem series (M : ℕ) :
    ∑ j ∈ range M, 1/((j:ℝ)+1)^3 ≤ 2 := by
  let f (j : ℕ) := 2/((j:ℝ)+1)
  have step (j : ℕ) : 1/((j:ℝ)+1)^3 ≤ f j-f (j+1) := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  apply (sum_le_sum (fun j _ => step j) (s:=range M)).trans
  rw [sum_range_sub']
  exact (sub_le_self (f 0) (by unfold f; positivity)).trans (by norm_num [f])

/-- Integer shells turn a quadratic bound in boxes into a uniform tail bound. -/
theorem shellSum {ι : Type*} (F : Finset ι) (w r : ι → ℝ) (C : ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (hr : ∀ x ∈ F, 0 ≤ r x) (hC : 0 ≤ C)
    (h : ∀ (B : Finset ι) (A : ℝ), B ⊆ F → 1 ≤ A → (∀ x ∈ B, r x ≤ A) →
      ∑ x ∈ B, w x ≤ C*A^2) :
    (∑ x ∈ F, w x/(1+r x)^5) ≤ 2*C := by
  let g := fun i => ⌊r i⌋₊
  let M := F.sup g + 1
  have hg (x) (hx : x ∈ F) : g x ∈ range M :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=g) hx))
  have hs (j : ℕ) :
      (∑ x ∈ F with g x = j, w x/(1+r x)^5) ≤ C*(1/((j:ℝ)+1)^3) := by
    let B := F.filter (fun x => g x = j)
    have hu (x) (hx : x ∈ B) : r x ≤ (j:ℝ)+1 := by
      rw [← (mem_filter.mp hx).2]
      exact (Nat.lt_floor_add_one _).le
    have hl (x) (hx : x ∈ B) : w x/(1+r x)^5 ≤ w x/((j:ℝ)+1)^5 := by
      obtain ⟨hx',hj⟩ := mem_filter.mp hx
      refine div_le_div_of_nonneg_left (hw x hx') (by positivity) ?_
      apply pow_le_pow_left₀ (by positivity)
      rw [← hj,add_comm]
      exact add_le_add le_rfl (Nat.floor_le (hr x hx'))
    refine (sum_le_sum (s:=B) hl).trans ?_
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (h B (j+1) (filter_subset _ _)
      (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hu) (by positivity)).trans ?_
    right; field_simp
  rw [← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (fun j _ => hs j)).trans ?_
  rw [← mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (series M) hC

/-- The local spatial factor of (10) in §4.6, with the optional exchange of axes.
The constant is uniform in both source coordinates. -/
theorem tail (h : Geometry D T p q R τ s) (hc : Cube n K L D T p q E)
    (hH : 0 < H) (hr : H ≤ R) (u v : ℝ) (t : Tape.Tree) :
    (∑ x ∈ E, fraction t n x /
      (1+|wide s x-u|/H+|narrow s x-v|/(H*τ))^5) ≤ 19440*R^2*τ := by
  let r (x : Cell) := |wide s x-u|/H+|narrow s x-v|/(H*τ)
  have ht := h.pos
  simp only [add_assoc]
  refine (shellSum E (fraction t n) r (9720*R^2*τ)
    (fun x _ => fractionNonneg _ _ _) (fun x _ => by unfold r; positivity)
    (by positivity) ?_).trans (le_of_eq (by ring))
  intro B A hB ha hrad
  have ha' : 0 < A := by linarith only [ha]
  have hex : Cube n K L D T p q B := fun k i j hx => hc k i j (hB hx)
  refine (box h hex ha (u:=u) (v:=v) ?_ t).trans (le_of_eq (by ring))
  intro x hx
  have he := hrad x hx
  unfold r at he
  have h₁ := (le_add_of_nonneg_right (a:=|wide s x-u|/H)
    (by positivity : 0 ≤ |narrow s x-v|/(H*τ))).trans he
  have h₂ := (le_add_of_nonneg_left (a:=|narrow s x-v|/(H*τ))
    (by positivity : 0 ≤ |wide s x-u|/H)).trans he
  rw [div_le_iff₀ hH] at h₁
  rw [div_le_iff₀ (by positivity), ← mul_assoc] at h₂
  have he' := mul_le_mul_of_nonneg_left hr ha'.le
  exact ⟨h₁.trans he',h₂.trans (mul_le_mul_of_nonneg_right he' ht.le)⟩

/-- Exact form with X = 2i−2j−2k and Y = 2i+2j. -/
theorem critical (h : Geometry D T p q R τ 1) (hc : Cube n K L D T p q E)
    (hH : 0 < H) (hr : H ≤ R) (x₀ y₀ : ℝ) (t : Tape.Tree) :
    (∑ x ∈ E, fraction t n x /
      (1+|X x-x₀|/H+|Y x-y₀|/(H*τ))^5) ≤ 19440*R^2*τ := by
  have hu : wide 1 = X := by funext x; unfold wide X; ring
  have hv : narrow 1 = Y := by funext x; unfold narrow Y; ring
  rw [← hu,← hv]
  exact tail h hc hH hr x₀ y₀ t

/-- The end symmetry requiring the smaller drift in X instead. -/
theorem criticalSwap (h : Geometry D T p q R τ (-1)) (hc : Cube n K L D T p q E)
    (hH : 0 < H) (hr : H ≤ R) (x₀ y₀ : ℝ) (t : Tape.Tree) :
    (∑ x ∈ E, fraction t n x /
      (1+|Y x-y₀|/H+|X x-x₀|/(H*τ))^5) ≤ 19440*R^2*τ := by
  have hu : wide (-1) = Y := by funext x; unfold wide Y; ring
  have hv : narrow (-1) = X := by funext x; unfold narrow X; ring
  rw [← hu,← hv]
  exact tail h hc hH hr y₀ x₀ t

/-- No overscale is needed when the time and drift bounds hold with constant one. -/
theorem sumCritical (hc : Cube n K L D T p q E)
    (hD : 1 ≤ D) (hT : 0 ≤ T) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hd : D ≤ H*τ) (ht : √T ≤ H*τ) (ht' : T ≤ H) (hslow : |p-q| ≤ τ)
    (x₀ y₀ : ℝ) (t : Tape.Tree) :
    (∑ x ∈ E, fraction t n x /
      (1+|X x-x₀|/H+|Y x-y₀|/(H*τ))^5) ≤ 19440*H^2*τ := by
  have h := Geometry.ofCube hD hT hp hp' hq hq' hτ hτ' hd ht ht' hslow
  exact critical h hc h.radius le_rfl x₀ y₀ t


/-- Normalized local kernel estimate at scale P = √M. The coefficient w can
include source mass, radial factors and any uniform constant in (10). -/
theorem singleCost {P c w u v : ℝ} (h : Geometry D T p q (c*H) τ s)
    (hc : Cube n K L D T p q E) (hH : 0 < H) (hc' : 1 ≤ c)
    (hP : 0 < P) (hw : 0 ≤ w) (t : Tape.Tree) (f : Cell → ℝ)
    (hf : ∀ x ∈ E, f x ≤ w * (1/(1+|wide s x-u|/H+|narrow s x-v|/(H*τ))^5) /
      (H^2*τ*P)) :
    (∑ x ∈ E, fraction t n x * f x) ≤ 19440*c^2*w/P := by
  have ht := h.pos
  have hl := tail h hc hH (le_mul_of_one_le_left hH.le hc') u v t
  apply le_trans _ ((mul_le_mul_of_nonneg_left hl
    (show 0 ≤ w/(H^2*τ*P) by positivity)).trans (le_of_eq ?_))
  · rw [mul_sum]
    apply sum_le_sum
    intro x hx
    refine (mul_le_mul_of_nonneg_left (hf x hx) (fractionNonneg t n x)).trans ?_
    right; ring
  field_simp

/-- Local half of (11). A separate cube, rate pair and angular scale may be
used for each source, retaining just one common scale P = √M and slack c. -/
theorem localCost {ι : Type*} {P c C : ℝ} (hc : 1 ≤ c) (hP : 0 < P)
    (t : Tape.Tree) (n : ℕ) (E : ι → Finset Cell) (S : Finset ι)
    (w : ι → ℝ) (f : ι → Cell → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) (hs : ∑ j ∈ S, w j ≤ C)
    (hv : ∀ j ∈ S, ∃ (K L : ℕ) (D T p q H τ s u v : ℝ),
      Geometry D T p q (c*H) τ s ∧ Cube n K L D T p q (E j) ∧ 0 < H ∧
      ∀ x ∈ E j, f j x ≤ w j * (1/(1+|wide s x-u|/H+|narrow s x-v|/(H*τ))^5) /
        (H^2*τ*P)) :
    (∑ j ∈ S, ∑ x ∈ E j, fraction t n x * f j x) ≤ 19440*c^2*C/P := by
  have h (j : ι) (hj : j ∈ S) :
      (∑ x ∈ E j, fraction t n x * f j x) ≤ 19440*c^2*w j/P := by
    obtain ⟨K,L,D,T,p,q,H,τ,s,u,v,hg,hb,hH,hf⟩ := hv j hj
    exact singleCost hg hb hH hc hP (hw j hj) t (f j) hf
  refine (sum_le_sum h).trans ?_
  rw [← sum_div, ← mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hP.le

end LocalMass

