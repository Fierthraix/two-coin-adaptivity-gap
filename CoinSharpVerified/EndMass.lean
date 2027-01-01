import ShearMass
import Plane

/-! Localized end mass, on a box of length L and transverse radii L,W.
Recenter the terminal caps on each box. In the thin regime W ≤ √L,
condition on one exact integer plane and apply the fourth-moment estimate.
Reversing heads and tails on the second tape exchanges the two axes. -/
noncomputable section
namespace EndMass
open Finset Real Oscillatory LocalMass

variable {N K F : ℕ} {a b L W H d u v : ℝ} {G : Finset Cell}

def Box (G : Finset Cell) (L W d u v : ℝ) : Prop :=
  ∀ x ∈ G, |(x.1:ℝ)-d| ≤ L ∧ |X x-u| ≤ L ∧ |Y x-v| ≤ W

structure Params (H L W a b : ℝ) : Prop where
  lo : 16 ≤ L
  one : 1 ≤ W
  le : W ≤ L
  large : 128*L^2 ≤ H
  a0 : 1/20 ≤ a
  a1 : a ≤ 19/20
  b0 : 1/20 ≤ b
  b1 : b ≤ 19/20
  drift : L*|b-a| ≤ 16*W

theorem Params.size (h : Params H L W a b) : 2*L ≤ H := by
  nlinarith only [h.large,h.lo,sq_nonneg (L-1)]

theorem Params.pos (h : Params H L W a b) : 0 < L := by linarith only [h.lo]

theorem Params.huge (h : Params H L W a b) : 40 ≤ H := by
  nlinarith only [h.large,h.lo,sq_nonneg (L-1)]

private theorem recenter {k i R R' : ℕ} {p : ℝ} (hl : 2*L ≤ H)
    (h : admissible R 2 H p k i) (hs : k ≤ R') (ht : (R':ℝ)-k ≤ 2*L) :
    admissible R' 2 (2*L) p k i :=
  ⟨hs,h.2.1,hl.trans h.2.2.1,ht,
    (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans h.2.2.2.2⟩

theorem subcube (hc : Cube N K F 2 H a b G) (hl : 2*L ≤ H)
    (hb : Box G L W d u v) :
    ∃ K' F' : ℕ, Cube N K' F' 2 (2*L) a b G := by
  refine ⟨G.sup Prod.fst,G.sup (fun x => N-x.1),?_⟩
  intro k i j hx
  obtain ⟨hn,h1,h2⟩ := hc _ _ _ hx
  have ht := (abs_le.mp (hb _ hx).1)
  obtain ⟨x,hx',he⟩ := G.exists_mem_eq_sup ⟨_,hx⟩ Prod.fst
  obtain ⟨y,hy',hf⟩ := G.exists_mem_eq_sup ⟨_,hx⟩ (fun x => N-x.1)
  refine ⟨hn,recenter hl h1 (le_sup (f:=Prod.fst) hx) ?_,
    recenter hl h2 (le_sup (f:=fun x => N-x.1) hx) ?_⟩
  · rw [he]
    dsimp only at ht
    linarith only [ht,abs_le.mp (hb _ hx').1]
  · have hy := (hc y.1 y.2.1 y.2.2 hy').1
    rw [hf,Nat.cast_sub hy,Nat.cast_sub hn]
    dsimp only at ht
    linarith only [ht,abs_le.mp (hb _ hy').1]

theorem broad (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (hw : √L ≤ W) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x) ≤ 39813120*L*W := by
  obtain ⟨K',F',hc'⟩ := subcube hc h.size hb
  have hL := h.pos
  have hW : 0 < W := by linarith only [h.one]
  have he : 64*L*(W/L) = 64*W := by field_simp
  have hg : Geometry 2 (2*L) a b (64*L) (W/L) 1 := by
    refine ⟨by norm_num,by positivity,by linarith only [h.a0],by linarith only [h.a1],
      by linarith only [h.b0],by linarith only [h.b1],by positivity,
      (div_le_one hL).mpr h.le,?_,?_,?_,?_,abs_one⟩
    · linarith only [he,h.one]
    · rw [he]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith only [sq_nonneg W,
        (Real.sqrt_le_iff.mp hw).2]⟩
    · have ha : |1-2*a| ≤ 1 := abs_le.mpr
        ⟨by linarith only [h.a1], by linarith only [h.a0]⟩
      linarith only [mul_le_of_le_one_right hL.le ha,hL]
    · simp only [one_mul,sub_self,zero_div,sub_zero,he]
      rw [abs_sub_comm]
      linarith only [h.drift,hW]
  have he' := box hg hc' (A:=1) (u:=u) (v:=v) (by norm_num) (by
    intro x hx
    obtain ⟨_,hu,hv⟩ := hb x hx
    have h1 : wide 1 x = X x := by unfold wide X; ring
    have h2 : narrow 1 x = Y x := by unfold narrow Y; ring
    rw [h1,h2,one_mul,he]
    exact ⟨by linarith only [hu,hL],by linarith only [hv,hW]⟩) t
  apply he'.trans
  field_simp
  exact le_of_eq (by ring)

private theorem deviation {i k m : ℕ} {p : ℝ} (h : Params H L W a b)
    (hr : H*|(i:ℝ)/k-p| ≤ 2) (hp : √L*|p-a| ≤ 16)
    (h₀ : 1 ≤ k) (hm : k ≤ m+m) :
    |(i:ℝ)-k*a| ≤ 40/√L*m := by
  have hl := h.pos
  have hs : √L ≤ H := by
    have hs' : √L ≤ L := Real.sqrt_le_iff.mpr ⟨hl.le,by
      nlinarith only [h.lo,sq_nonneg (L-1)]⟩
    linarith only [hs',h.size,hl]
  have hk : 0 < (k:ℝ) := by exact_mod_cast h₀
  have hk' : (k:ℝ) ≤ (m:ℝ)+m := by exact_mod_cast hm
  have he : |(i:ℝ)/k-a| ≤ 20/√L := by
    rw [le_div_iff₀' (by positivity : 0 < √L)]
    have ha := mul_le_mul_of_nonneg_left
      (abs_sub_le ((i:ℝ)/k) p a) (Real.sqrt_nonneg L)
    linarith only [ha,mul_le_mul_of_nonneg_right hs (abs_nonneg ((i:ℝ)/k-p)),hr,hp]
  rw [show (i:ℝ)-k*a = ((i:ℝ)/k-a)*k by field_simp,abs_mul,abs_of_pos hk]
  exact (mul_le_mul he hk' hk.le (by positivity)).trans (le_of_eq (by ring))

theorem thin_plane (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (hw : W ≤ √L) {m : ℕ}
    (hs : ∀ x ∈ G, x.2.1+x.2.2=m) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x)^4 ≤ (17*L)^5 * Real.exp (Plane.penalty 12800) := by
  have hl := h.pos
  rcases G.eq_empty_or_nonempty with hG|hG
  · rw [hG,sum_empty,zero_pow (by decide : 4 ≠ 0)]
    positivity
  let R := ⌊8*L⌋₊
  have hr : (R:ℝ) ≤ 8*L := Nat.floor_le (by positivity)
  have hr' : 4*L ≤ (R:ℝ) := by
    unfold R
    linarith only [Nat.lt_floor_add_one (8*L),h.lo]
  have hR : 1 ≤ R := by exact_mod_cast (by linarith only [h.lo,hr'] : 1 ≤ (R:ℝ))
  obtain ⟨x,hx,hx'⟩ := G.exists_min_image Prod.fst hG
  obtain ⟨y,hy,hy'⟩ := G.exists_min_image (fun x => x.2.1) hG
  obtain ⟨z,hz,hz'⟩ := G.exists_min_image (fun x => x.2.2) hG
  let A := x.1
  let B := N-A-R
  have hc' (u : Cell) (hu : u ∈ G) := hc u.1 u.2.1 u.2.2 hu
  obtain ⟨hxN,ha,hb'⟩ := hc' x hx
  have h₁ : R^2 ≤ A := by
    have hs' : (R:ℝ)^2 ≤ H := by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2,h.large,sq_nonneg L]
    exact_mod_cast hs'.trans ha.2.2.1
  have h₂ : R^2+R ≤ N-A := by
    have hs' : (R:ℝ)^2+R ≤ H := by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2,h.large,
        hr,h.lo,sq_nonneg (L-1)]
    exact_mod_cast hs'.trans hb'.2.2.1
  have h₃ : R^2 ≤ B := by unfold B; omega
  have h₄ : R ≤ R^2 := by nlinarith only [hR]
  have h₅ : N=A+B+R := by unfold B A at *; omega
  have hδ : (R:ℝ)*(40/√L)^2 ≤ 12800 := by
    rw [div_pow,Real.sq_sqrt hl.le]
    field_simp
    linarith only [hr]
  have hq : √L * |b-a| ≤ 16 := by
    apply le_of_mul_le_mul_left _ (show 0 < √L by positivity)
    rw [← mul_assoc,← sq,Real.sq_sqrt hl.le]
    linarith only [h.drift,hw]
  have hplane (w : Cell) (hw' : w ∈ G) :
      Plane.InPlane N A B y.2.1 z.2.2 R m a (40/√L) w := by
    obtain ⟨hn,hp,hp'⟩ := hc' w hw'
    obtain ⟨hl₁,hu₁,hv₁⟩ := hb w hw'
    obtain ⟨hl₂,hu₂,hv₂⟩ := hb y hy
    obtain ⟨hl₃,hu₃,hv₃⟩ := hb z hz
    have hl₀ := (hb x hx).1
    simp only [X,Y,abs_le] at hl₁ hu₁ hv₁ hl₂ hu₂ hv₂ hl₃ hu₃ hv₃ hl₀
    have hka : A ≤ w.1 := hx' w hw'
    have hkd : w.1 ≤ A+R := by
      unfold A
      exact_mod_cast (by linarith only [hl₁,hl₀,hr',hl] : (w.1:ℝ) ≤ x.1+(R:ℝ))
    have hi : w.2.1 ≤ y.2.1+R := by
      exact_mod_cast (by linarith only [hl₁,hl₂,hu₁,hu₂,hv₁,hv₂,h.le,hr',hl] :
        (w.2.1:ℝ) ≤ y.2.1+(R:ℝ))
    have hj : w.2.2 ≤ z.2.2+R := by
      exact_mod_cast (by linarith only [hl₁,hl₃,hu₁,hu₃,hv₁,hv₃,h.le,hr',hl] :
        (w.2.2:ℝ) ≤ z.2.2+(R:ℝ))
    exact ⟨hka,by omega,hy' w hw',hi,hz' w hw',hj,hs w hw',
      deviation h hp.2.2.2.2 (by norm_num) hp.2.1 (by omega),
      deviation h hp'.2.2.2.2 hq hp'.2.1 (by omega)⟩
  apply (Plane.uniform h₅ h.a0 h.a1 (by positivity) hR h₁ h₃ hδ t G hplane).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [hr,h.lo]) 5) (by positivity)

def planeC := (17^5 * Real.exp (Plane.penalty 12800))^((1:ℝ)/4)

theorem planeC_pos : 0 < planeC := by unfold planeC; positivity

theorem thin (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (hw : W ≤ √L) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x) ≤ 6*planeC*L^((5:ℝ)/4)*W := by
  have hL := h.pos
  have hC := planeC_pos
  apply le_trans (ShearMass.bins (C:=2*planeC*L^((5:ℝ)/4)) (δ:=1/2)
    (by norm_num) (by linarith only [h.one] : 1/2 ≤ W) (by positivity)
    (x:=Y) (A:=v) (fun x hx => (hb x hx).2.2) ?_) (le_of_eq (by ring))
  intro T ht c hT
  rcases T.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]; positivity
  obtain ⟨x,hx⟩ := he
  have hs (z : Cell) (hz : z ∈ T) : z.2.1+z.2.2=x.2.1+x.2.2 := by
    have h₁ := hT x hx
    have h₂ := hT z hz
    simp only [Y,abs_le] at h₁ h₂
    have ha : z.2.1+z.2.2 < x.2.1+x.2.2+1 := by
      exact_mod_cast (by linarith only [h₁,h₂] :
        (z.2.1:ℝ)+z.2.2 < (x.2.1:ℝ)+x.2.2+1)
    have hb' : x.2.1+x.2.2 < z.2.1+z.2.2+1 := by
      exact_mod_cast (by linarith only [h₁,h₂] :
        (x.2.1:ℝ)+x.2.2 < (z.2.1:ℝ)+z.2.2+1)
    omega
  have h₃ := thin_plane h (K:=K) (F:=F) (fun k i j hj => hc k i j (ht hj))
    (d:=d) (u:=u) (v:=v) (fun x hx => hb x (ht hx)) hw hs t
  rw [show 2*planeC*L^((5:ℝ)/4)*(1/2) = planeC*L^((5:ℝ)/4) by ring]
  apply (pow_le_pow_iff_left₀ (sum_nonneg fun x _ => fractionNonneg t N x)
    (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow,planeC,← Real.rpow_mul_natCast (by positivity : 0 ≤ 17^5 *
    Real.exp (Plane.penalty 12800)),← Real.rpow_mul_natCast hL.le,
    show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,Real.rpow_one,
    show (5:ℝ)/4*↑(4:ℕ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  exact h₃.trans (le_of_eq (by ring))

def massC := 39813120 + 6*planeC

theorem massC_pos : 0 < massC := by
  have h := planeC_pos
  unfold massC; positivity

theorem box_mass (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x) ≤ massC*L^((5:ℝ)/4)*W := by
  have hw : 0 ≤ W := by linarith only [h.one]
  have hl := h.pos
  have h₁ := planeC_pos
  rcases le_total W (√L) with he|he
  · apply (thin h hc hb he t).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold massC; linarith) (by positivity)) hw
  · apply (broad h hc hb he t).trans
    have h₂ : L ≤ L^((5:ℝ)/4) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith only [h.lo] : 1 ≤ L) (by norm_num : (1:ℝ) ≤ 5/4)
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by unfold massC; linarith) h₂ hl.le massC_pos.le) hw

/-! Complementation on the second tape, including the transposition of
adaptive decision branches. -/
open Tape

def mirror : Tree → Tree
  | .leaf => .leaf
  | .first t u => .first (mirror t) (mirror u)
  | .second t u => .second (mirror u) (mirror t)

def flip (N : ℕ) (x : Cell) : Cell := (x.1,x.2.1,N-x.1-x.2.2)

theorem mirror_pay (x : Cell) (hx : x.2.2 ≤ N-x.1) (t : Tree) (k i l j : ℕ)
    (hj : j ≤ l) : total (cellPay N (flip N x)) (mirror t) k i l (l-j) =
      total (cellPay N x) t k i l j := by
  induction t generalizing k i l j with
  | leaf =>
    simp only [mirror,total,cellPay,flip,Prod.mk.injEq]
    have he : (k+l=N ∧ k=x.1 ∧ i=x.2.1 ∧ l-j=N-x.1-x.2.2) ↔
        (k+l=N ∧ (k,i,j)=x) := by
      rcases x with ⟨u,v,w⟩
      simp only [Prod.mk.injEq] at *
      omega
    simp only [he,Tape.inv,Nat.choose_symm hj]
  | first t u ht hu =>
    simp only [mirror,total,ht _ _ _ _ hj,hu _ _ _ _ hj]
  | second t u ht hu =>
    simp only [mirror,total]
    rw [add_comm (total _ (mirror u) _ _ _ _),
      ← show l+1-j = l-j+1 by omega,ht _ _ _ _ (by omega),
      ← show l+1-(j+1) = l-j by omega,hu _ _ _ _ (by omega)]

theorem mirror_fraction (x : Cell) (hx : x.2.2 ≤ N-x.1) (t : Tree) :
    fraction (mirror t) N (flip N x) = fraction t N x :=
  mirror_pay x hx t 0 0 0 0 le_rfl

theorem valid (h : Params H L W a (1-b)) (hc : Cube N K F 2 H a b G)
    {x : Cell} (hx : x ∈ G) : x.2.2 ≤ N-x.1 := by
  obtain ⟨_,_,_,hl,_,_,he⟩ := hc x.1 x.2.1 x.2.2 hx
  have hH : 0 < H := by linarith only [h.huge]
  have hm : 0 < ((N-x.1:ℕ):ℝ) := by exact_mod_cast hl
  have hs : |(x.2.2:ℝ)/((N-x.1:ℕ):ℝ)-b| ≤ 1/20 := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [he,h.huge]
  have hb : (x.2.2:ℝ)/((N-x.1:ℕ):ℝ) ≤ 1 := by linarith only [(abs_le.mp hs).2,h.b0]
  exact_mod_cast (div_le_one hm).mp hb

theorem flip_cube (h : Params H L W a (1-b)) (hc : Cube N K F 2 H a b G) :
    Cube N K F 2 H a (1-b) (G.image (flip N)) := by
  intro k i j hx
  obtain ⟨⟨k',i',j'⟩,hx',he⟩ := mem_image.mp hx
  simp only [flip,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨hn,h₁,h₂⟩ := hc _ _ _ hx'
  refine ⟨hn,h₁,h₂.1,h₂.2.1,h₂.2.2.1,h₂.2.2.2.1,?_⟩
  have hm : 0 < ((N-k':ℕ):ℝ) := by exact_mod_cast h₂.2.1
  rw [Nat.cast_sub (show j' ≤ N-k' from valid h hc hx'),sub_div,div_self hm.ne',
    show 1-(j':ℝ)/((N-k':ℕ):ℝ)-(1-b) = -((j':ℝ)/((N-k':ℕ):ℝ)-b) by ring,abs_neg]
  exact h₂.2.2.2.2

theorem box_mass_flip (h : Params H L W a (1-b)) (hc : Cube N K F 2 H a b G)
    (hb : ∀ x ∈ G, |(x.1:ℝ)-d| ≤ L ∧ |Y x-u| ≤ L ∧ |X x-v| ≤ W) (t : Tree) :
    (∑ x ∈ G, fraction t N x) ≤ massC*L^((5:ℝ)/4)*W := by
  have hf : Set.InjOn (flip N) ↑G := by
    intro x hx y hy he
    have hv := valid h hc hx
    have hv' := valid h hc hy
    rcases x with ⟨k,i,j⟩
    rcases y with ⟨k',i',j'⟩
    simp only [flip,Prod.mk.injEq] at *
    omega
  have hs : (∑ x ∈ G.image (flip N), fraction (mirror t) N x) =
      ∑ x ∈ G, fraction t N x := by
    rw [sum_image hf]
    exact sum_congr rfl fun x hx => mirror_fraction x (valid h hc hx) t
  rw [← hs]
  apply box_mass h (flip_cube h hc) (d:=d) (u:=u-2*N) (v:=v+2*N)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hk,h₁,h₂⟩ := hb y hy
  have hn := (hc y.1 y.2.1 y.2.2 hy).1
  have hv := valid h hc hy
  refine ⟨hk,?_,?_⟩
  · rw [show X (flip N y) - (u-2*N) = Y y-u by
      simp only [flip,X,Y,Nat.cast_sub hv,Nat.cast_sub hn]
      ring]
    exact h₁
  · rw [show Y (flip N y) - (v+2*N) = X y-v by
      simp only [flip,X,Y,Nat.cast_sub hv,Nat.cast_sub hn]
      ring]
    exact h₂

/-- Summation along a single coordinate. Binning internally keeps the
constants independent of the location of the source and the shell radius. -/
theorem tail {ι : Type*} (E : Finset ι) (w x : ι → ℝ) (a : ℝ) {L C : ℝ}
    (hw : ∀ i ∈ E, 0 ≤ w i) (hL : 0 < L) (hc : 0 ≤ C)
    (h : ∀ T ⊆ E, ∀ c : ℝ, (∀ i ∈ T, |x i-c| ≤ L) → ∑ i ∈ T, w i ≤ C) :
    (∑ i ∈ E, w i/(1+|x i-a|/L)^5) ≤ 6*C := by
  rw [show 6*C = 2*(3*C) by ring]
  apply shellSum E w (fun i => |x i-a|/L) _ hw (fun _ _ => by positivity) (by positivity)
  intro T A ht ha hs
  have h₁ : L ≤ A*L := le_mul_of_one_le_left hL.le ha
  apply le_trans (ShearMass.bins (C:=C/L) hL h₁ (by positivity) (x:=x)
    (A:=a) (fun i hi => (div_le_iff₀ hL).mp (hs i hi)) ?_)
  · rw [show 3*(C/L)*(A*L) = 3*C*A by field_simp]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [ha,sq_nonneg (A-1)]) (by positivity)
  · intro B hB c hh
    rw [div_mul_cancel₀ _ hL.ne']
    exact h B (hB.trans ht) c hh

theorem three_tails (E : Finset Cell) (w x y : Cell → ℝ) (d u v : ℝ)
    {L W C : ℝ} (hw : ∀ i ∈ E, 0 ≤ w i)
    (hL : 0 < L) (hW : 0 < W) (hc : 0 ≤ C)
    (h : ∀ T ⊆ E, ∀ d u v : ℝ,
      (∀ i ∈ T, |(i.1:ℝ)-d| ≤ L ∧ |x i-u| ≤ L ∧ |y i-v| ≤ W) →
      ∑ i ∈ T, w i ≤ C) :
    (∑ i ∈ E, w i/(1+|(i.1:ℝ)-d|/L)^5/(1+|x i-u|/L)^5/(1+|y i-v|/W)^5)
      ≤ 216*C := by
  rw [show 216*C = 6*(6*(6*C)) by ring]
  apply tail E (fun i => w i/(1+|(i.1:ℝ)-d|/L)^5/(1+|x i-u|/L)^5) y v
    (fun i hi => by have hi' := hw i hi; positivity) hW (by positivity)
  intro T ht c hh
  apply tail T (fun i => w i/(1+|(i.1:ℝ)-d|/L)^5) x u
    (fun i hi => by have hi' := hw i (ht hi); positivity) hL (by positivity)
  intro U hu b hh'
  apply tail U w (fun i => i.1) d (fun i hi => hw i (ht (hu hi))) hL hc
  intro V hv a hh''
  exact h V (hv.trans (hu.trans ht)) a b c fun i hi =>
    ⟨hh'' i hi,hh' i (hv hi),hh i (hu (hv hi))⟩

variable {r h C : ℝ}

/-- Conversion from frequency scale to physical length. -/
theorem of_scale (hh : 0 < h) (hh' : h ≤ 1/16) (hH : 128 ≤ H*h^2)
    (ha : 1/20 ≤ a) (ha' : a ≤ 19/20) (hb : 1/20 ≤ b) (hb' : b ≤ 19/20)
    (hr : h ≤ r) (hr' : r ≤ 1) (hd : |b-a| * r ≤ 16*h) :
    Params H (1/h) (1/r) a b := by
  have hr₀ := hh.trans_le hr
  refine ⟨(le_div_iff₀ hh).mpr (by linarith only [hh']),
    (le_div_iff₀ hr₀).mpr (by simpa using hr'),one_div_le_one_div_of_le hh hr,?_,
    ha,ha',hb,hb',?_⟩
  · rw [div_pow,one_pow,mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr hH
  · field_simp
    linarith only [hd]

theorem decay (t : Tree) (G : Finset Cell) (M x y : Cell → ℝ) (d u v : ℝ)
    (hh : 0 < h) (hr : 0 < r) (hc : 0 < C)
    (hM : ∀ i ∈ G, M i ≤ C*h*(16*h)*r / ((1+h*|(i.1:ℝ)-d|)^5 *
      (1+16*h*|x i-u|)^5 * (1+r*|y i-v|)^5))
    (hs : ∀ T ⊆ G, ∀ d u v : ℝ, (∀ i ∈ T,
        |(i.1:ℝ)-d| ≤ 1/h ∧ |x i-u| ≤ 1/h ∧ |y i-v| ≤ 1/r) →
      ∑ i ∈ T, fraction t N i ≤ massC*(1/h)^((5:ℝ)/4)*(1/r)) :
    (∑ i ∈ G, fraction t N i * M i) ≤ 3456*C*massC*h^((3:ℝ)/4) := by
  have hc₀ := massC_pos
  have he := three_tails G (fraction t N) x y d u v (fun i _ => fractionNonneg t N i)
    (by positivity) (by positivity) (by positivity) hs
  apply le_trans _ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ C*h*(16*h)*r)).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply (mul_le_mul_of_nonneg_left (hM i hi) (fractionNonneg t N i)).trans
    have hx : (1+h*|x i-u|)^5 ≤ (1+16*h*|x i-u|)^5 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [mul_nonneg hh.le (abs_nonneg (x i-u))]
    have hy : (1+h*|(i.1:ℝ)-d|)^5*(1+h*|x i-u|)^5*(1+r*|y i-v|)^5 ≤
        (1+h*|(i.1:ℝ)-d|)^5*(1+16*h*|x i-u|)^5*(1+r*|y i-v|)^5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hy) (fractionNonneg t N i))
    simp only [one_div,div_inv_eq_mul,← div_mul_eq_div_div,mul_div_assoc']
    rw [mul_comm |(i.1:ℝ)-d| h,mul_comm |x i-u| h,mul_comm |y i-v| r,
      mul_comm (fraction t N i) (C*h*(16*h)*r)]
  · have hsq : h^2*(1/h)^((5:ℝ)/4) = h^((3:ℝ)/4) := by
      rw [one_div,Real.inv_rpow hh.le,← Real.rpow_neg hh.le,
        ← Real.rpow_natCast h 2,← Real.rpow_add hh]
      norm_num
    rw [← hsq]
    field_simp
    exact le_of_eq (by ring)

end EndMass
