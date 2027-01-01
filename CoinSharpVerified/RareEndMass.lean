import RarePlane
import EndMass

/-! One physical rectangle for small first-tape rate. For 512W ≥ √L,
the strip theorem gives O(LW). Otherwise the drift bound forces the two
rates to differ by at most a/√L, so the eighth-moment estimate applies. -/
noncomputable section
namespace RareEndMass
open Finset Real Oscillatory LocalMass
open EndMass (Box subcube three_tails)
open Tape (Tree)

variable {N K F : ℕ} {a b L W H d u v : ℝ} {G : Finset Cell}

structure Params (H L W a b : ℝ) : Prop where
  lo : 16 ≤ L
  one : 1 ≤ W
  le : W ≤ L
  large : 128*L^2 ≤ a*H
  a0 : 0 < a
  ab : a ≤ b
  b1 : b ≤ 1/2
  drift : L*|b-a| ≤ 256*b*W

theorem Params.a1 (h : Params H L W a b) : a ≤ 1/2 := h.ab.trans h.b1

theorem Params.b0 (h : Params H L W a b) : 0 < b := h.a0.trans_le h.ab

theorem Params.size (h : Params H L W a b) : 2*L ≤ H := by
  have ha : 2*L ≤ a*H := by nlinarith only [h.large,h.lo,sq_nonneg (L-1)]
  have hH : 0 < H := pos_of_mul_pos_right (by linarith only [ha,h.lo] : 0 < a*H) h.a0.le
  exact ha.trans (mul_le_of_le_one_left hH.le (by linarith only [h.a1]))

theorem Params.pos (h : Params H L W a b) : 0 < L := by linarith only [h.lo]

theorem Params.thin (h : Params H L W a b) (hw : 512*W ≤ √L) :
    √L * |b-a| ≤ a := by
  have hl := h.pos
  have hh : √L * |b-a| ≤ b/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < √L by positivity)
    rw [← mul_assoc,← sq,Real.sq_sqrt hl.le]
    linarith only [h.drift,mul_le_mul_of_nonneg_left hw h.b0.le]
  have hr : |b-a| ≤ √L * |b-a| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hw,h.one])
  linarith only [hh,hr,le_abs_self (b-a)]

theorem broad (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (hw : √L ≤ 512*W) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x) ≤ 40768634880*L*W := by
  obtain ⟨K',F',hc'⟩ := subcube hc h.size hb
  have hL := h.pos
  have hW : 0 < W := by linarith only [h.one]
  have he : 2048*L*(W/L) = 2048*W := by field_simp
  have hg : Geometry 2 (2*L) a b (2048*L) (W/L) 1 := by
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
      linarith only [h.drift,hW,mul_le_mul_of_nonneg_right h.b1 hW.le]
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
    (hr : H*|(i:ℝ)/k-p| ≤ 2) (hp : √L*|p-a| ≤ a)
    (h₀ : 1 ≤ k) (hm : k ≤ m+m) :
    |(i:ℝ)-k*a| ≤ 8*a/√L*m := by
  have hl := h.pos
  have hₐ := h.a0
  have hs : √L ≤ a*H := by
    have hs' : √L ≤ L := Real.sqrt_le_iff.mpr ⟨hl.le,by
      nlinarith only [h.lo,sq_nonneg (L-1)]⟩
    nlinarith only [hs',h.large,h.lo,sq_nonneg (L-1)]
  have hk : 0 < (k:ℝ) := by exact_mod_cast h₀
  have hk' : (k:ℝ) ≤ (m:ℝ)+m := by exact_mod_cast hm
  have he : |(i:ℝ)/k-a| ≤ 4*a/√L := by
    rw [le_div_iff₀' (by positivity : 0 < √L)]
    have ha := mul_le_mul_of_nonneg_left
      (abs_sub_le ((i:ℝ)/k) p a) (Real.sqrt_nonneg L)
    linarith only [ha,mul_le_mul_of_nonneg_right hs (abs_nonneg ((i:ℝ)/k-p)),mul_le_mul_of_nonneg_left hr hₐ.le,hp,hₐ]
  rw [show (i:ℝ)-k*a = ((i:ℝ)/k-a)*k by field_simp,abs_mul,abs_of_pos hk]
  exact (mul_le_mul he hk' hk.le (by positivity)).trans (le_of_eq (by ring))

theorem thin_plane (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (hw : 512*W ≤ √L) {m : ℕ}
    (hs : ∀ x ∈ G, x.2.1+x.2.2=m) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x)^8 ≤ (17*L)^9 * Real.exp (RarePlane.penalty 512) := by
  have hl := h.pos
  rcases G.eq_empty_or_nonempty with hG|hG
  · rw [hG,sum_empty,zero_pow (by decide : 8 ≠ 0)]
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
  have hₐ := h.a0
  have h₁ : (R:ℝ)^2 ≤ a*A := by
    have hs' : (R:ℝ)^2 ≤ a*H := by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2,h.large,sq_nonneg L]
    exact hs'.trans (mul_le_mul_of_nonneg_left ha.2.2.1 hₐ.le)
  have h₂ : (R:ℝ)^2+R ≤ a*((N-A:ℕ):ℝ) := by
    have hs' : (R:ℝ)^2+R ≤ a*H := by
      nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2,h.large,
        hr,h.lo,sq_nonneg (L-1)]
    exact hs'.trans (mul_le_mul_of_nonneg_left hb'.2.2.1 hₐ.le)
  have ha' : a ≤ 1 := by linarith only [h.a1]
  have hr₁ : R^2 ≤ A := by
    exact_mod_cast h₁.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ha')
  have hr₂ : R^2+R ≤ N-A := by
    exact_mod_cast h₂.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ha')
  have h₃ : (R:ℝ)^2 ≤ a*B := by
    unfold B
    rw [Nat.cast_sub (show R ≤ N-A by omega)]
    linarith only [h₂,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) R) ha']
  have hr₃ : R^2 ≤ B := by unfold B; omega
  have h₄ : R ≤ R^2 := by nlinarith only [hR]
  have h₅ : N=A+B+R := by unfold B A at *; omega
  have hδ : (R:ℝ)*(8*a/√L)^2 ≤ 512*a := by
    rw [div_pow,Real.sq_sqrt hl.le]
    field_simp
    linarith only [hr,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) R) ha']
  have hq := h.thin hw
  have hδ' : 8*a/√L ≤ 2048*a := by
    have hl' : 1 ≤ √L := by linarith only [hw,h.one]
    exact (div_le_self (by positivity) hl').trans (by linarith only [hₐ])
  have hplane (w : Cell) (hw' : w ∈ G) :
      Plane.InPlane N A B y.2.1 z.2.2 R m a (8*a/√L) w := by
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
      deviation h hp.2.2.2.2 (by simpa using hₐ.le) hp.2.1 (by omega),
      deviation h hp'.2.2.2.2 hq hp'.2.1 (by omega)⟩
  apply (RarePlane.uniform h₅ h.a0 h.a1 (by positivity) hδ' hR h₁ h₃ hδ t G hplane).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [hr,h.lo]) 9) (by positivity)

def planeC := (17^9 * Real.exp (RarePlane.penalty 512))^((1:ℝ)/8)

theorem planeC_pos : 0 < planeC := by unfold planeC; positivity

theorem thin (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (hw : 512*W ≤ √L) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x) ≤ 6*planeC*L^((9:ℝ)/8)*W := by
  have hL := h.pos
  have hC := planeC_pos
  apply le_trans (ShearMass.bins (C:=2*planeC*L^((9:ℝ)/8)) (δ:=1/2)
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
  rw [show 2*planeC*L^((9:ℝ)/8)*(1/2) = planeC*L^((9:ℝ)/8) by ring]
  apply (pow_le_pow_iff_left₀ (sum_nonneg fun x _ => fractionNonneg t N x)
    (by positivity) (by decide : 8 ≠ 0)).mp
  rw [mul_pow,planeC,← Real.rpow_mul_natCast (by positivity : 0 ≤ 17^9 *
    Real.exp (RarePlane.penalty 512)),← Real.rpow_mul_natCast hL.le,
    show (1:ℝ)/8*↑(8:ℕ) = 1 by norm_num,Real.rpow_one,
    show (9:ℝ)/8*↑(8:ℕ) = ↑(9:ℕ) by norm_num,Real.rpow_natCast]
  exact h₃.trans (le_of_eq (by ring))

def massC := 40768634880 + 6*planeC

theorem massC_pos : 0 < massC := by
  have h := planeC_pos
  unfold massC; positivity

theorem box_mass (h : Params H L W a b) (hc : Cube N K F 2 H a b G)
    (hb : Box G L W d u v) (t : Tape.Tree) :
    (∑ x ∈ G, fraction t N x) ≤ massC*L^((9:ℝ)/8)*W := by
  have hw : 0 ≤ W := by linarith only [h.one]
  have hl := h.pos
  have h₁ := planeC_pos
  rcases le_total (512*W) (√L) with he|he
  · apply (thin h hc hb he t).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold massC; linarith) (by positivity)) hw
  · apply (broad h hc hb he t).trans
    have h₂ : L ≤ L^((9:ℝ)/8) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith only [h.lo] : 1 ≤ L) (by norm_num : (1:ℝ) ≤ 9/8)
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by unfold massC; linarith) h₂ hl.le massC_pos.le) hw

variable {r h C : ℝ}

/-- Conversion from frequency scale to physical length. -/
theorem of_scale (hh : 0 < h) (hh' : h ≤ 1/16) (hH : 128 ≤ a*H*h^2)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hr : h ≤ r) (hr' : r ≤ 1) (hd : |b-a| * r ≤ 256*b*h) :
    Params H (1/h) (1/r) a b := by
  have hr₀ := hh.trans_le hr
  refine ⟨(le_div_iff₀ hh).mpr (by linarith only [hh']),
    (le_div_iff₀ hr₀).mpr (by simpa using hr'),one_div_le_one_div_of_le hh hr,?_,
    ha,hab,hb,?_⟩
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
      ∑ i ∈ T, fraction t N i ≤ massC*(1/h)^((9:ℝ)/8)*(1/r)) :
    (∑ i ∈ G, fraction t N i * M i) ≤ 3456*C*massC*h^((7:ℝ)/8) := by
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
  · have hsq : h^2*(1/h)^((9:ℝ)/8) = h^((7:ℝ)/8) := by
      rw [one_div,Real.inv_rpow hh.le,← Real.rpow_neg hh.le,
        ← Real.rpow_natCast h 2,← Real.rpow_add hh]
      norm_num
    rw [← hsq]
    field_simp
    exact le_of_eq (by ring)

end RareEndMass
