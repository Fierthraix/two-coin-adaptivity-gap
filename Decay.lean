import TiltSum
import FourierPacket

/-! From the holomorphic quadrature pointwise bound to uniform fixed-split costs. -/
noncomputable section
namespace Decay
open GridDecode KernelCost AtomSum TiltSum Realize PacketAnalytic PacketAnalytic.Quadrature
open Finset

variable {N n k l i j z : ℕ} {p ε : ℝ}

theorem biasRange (h : Scale N n) (s : Shape p ε (1/N)) :
    (N:ℝ)/8 ≤ GridDecode.c p ∧ GridDecode.c p ≤ N := by
  have ht := (realScale h).1
  have hn : 0 < (N:ℝ) := by linarith
  have he : (N:ℝ)*(1/(N:ℝ)) = 1 := by field_simp
  have h1 := s.hl
  have h2 := s.hu
  unfold gap at h1 h2
  have hp : 0 < 1-2*p := lt_of_lt_of_le (by positivity) h1
  obtain ⟨ha,hb⟩ := s.bias
  unfold GridDecode.c
  constructor
  · rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h2 hn.le]
  · rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h1 hn.le]

theorem identities (p : ℝ) (z : ℕ) (hkl : k+l=n) (hi : i ≤ k) (hj : j ≤ l) :
    PacketAnalytic.diff p i (k-i) j (l-j) = deviation p k l i j ∧
    PacketAnalytic.tot p i (k-i) j (l-j) = (i:ℝ)+j+(-(p*n)) ∧
    PacketAnalytic.drift p z i (k-i) j (l-j) = (i:ℝ)-j+pivot p k z n ∧
    (i:ℝ)-j+pivot p k z n =
      (GridDecode.c p+2*p)*((k:ℝ)-z)+deviation p k l i j := by
  subst n
  simp only [PacketAnalytic.diff,PacketAnalytic.tot,PacketAnalytic.drift,
    ct, gap, deviation,pivot,GridDecode.c,Nat.cast_sub hi,Nat.cast_sub hj,Nat.cast_add]
  exact ⟨by ring,by ring,by ring,by ring⟩

def coeff (ε : ℝ) := 64*(97/ε)^6 * Real.exp 36

theorem factor (a b : ℝ) (r : ℕ) :
    (1/(1+(1/a)^r*|b|)^2) = ker (a^r) b := by
  rw [ker,div_pow,one_pow]
  ring

theorem term (h : Scale N n) (s : Shape p ε (1/N)) (he : 0 < ε)
    (hz : z ≤ n) (hkl : k+l = n) (hi : i ≤ k) (hj : j ≤ l) :
    (k.choose i:ℝ)*(l.choose j:ℝ)*|table n z p ε (1/N) i (k-i) j (l-j)| ≤
      (coeff ε * ker ((N:ℝ)^6) ((k:ℝ)-z)) *
        (pair N p k l (i,j) * window N (pivot p k z n) (-(p*n)) (i,j)) := by
  obtain ⟨ha,hb⟩ := s.bias
  have h1 := (realScale h).1
  have hn : 1 ≤ (N:ℝ) := by linarith
  have hv : (i+(k-i))+(j+(l-j))=n := by omega
  have hx := table_le s he hz hv
  obtain ⟨hd,ht,hD,hE⟩ := identities p z hkl hi hj
  rw [hd,ht,hD,show (1/(N:ℝ))^7 * |deviation p k l i j| =
    |deviation p k l i j|/(N:ℝ)^7 by rw [div_pow]; ring,
    show (1:ℝ)/(1+(1/(N:ℝ))^3 * |(i:ℝ)-j+pivot p k z n|)^4 =
      (1/(1+(1/(N:ℝ))^3 * |(i:ℝ)-j+pivot p k z n|)^2)^2 by rw [div_pow _ _ 2,one_pow,← pow_mul],
    factor,factor] at hx
  have ha' : 1/8 ≤ p := by linarith
  have hb' : p ≤ 7/8 := by linarith
  have hδ := recover hn ((biasRange h s).1.trans (show GridDecode.c p ≤ GridDecode.c p+2*p by linarith)) hE
  have H := algebra (nn (k:=k) (l:=l) ha' hb' ha' hb' (i,j))
    (by positivity : (0:ℝ) ≤ (97/ε)^6)
    (ker_nn ((N:ℝ)^5) ((i:ℝ)+j+(-(p*n)))) (ker_nn _ _)
    (tilts h hkl ha hb.le hi hj) hδ
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (k.choose i:ℝ)*(l.choose j:ℝ))).trans
  apply le_trans _ H
  simp only [joint,word,AtomSum.atom]
  exact le_of_eq (by ring)

def tailC (ε : ℝ) := coeff ε * 2097152

theorem tail (h : Scale N n) (s : Shape p ε (1/N)) (he : 0 < ε)
    (hz : n/4 ≤ z) (hz' : z+n/4 ≤ n) :
    Tail N n (tailC ε) z (table n z p ε (1/N)) := by
  intro k hk
  let l := n-k
  have hkl : k+l=n := Nat.add_sub_of_le hk
  have hzn : z ≤ n := by omega
  obtain ⟨hp,hp'⟩ := s.bias
  obtain ⟨a,b⟩ := tiltRange hp hp'.le (gainRange h)
  obtain ⟨c',d⟩ := tiltRange hp hp'.le (show |-gain N| ≤ 1/2 by rw [abs_neg]; exact gainRange h)
  let W := window N (pivot p k z n) (-(p*n))
  have B {p' q' : ℝ} := KernelCost.bound (p:=p') (q:=q') h hkl hz hz' hp hp'.le (biasRange h s).1
  have H : (∑ u ∈ box k l, pair N p k l u * W u) ≤ 2097152/(N:ℝ)^6 := by
    have hu := add_le_add (B a b c' d (-(p*n))) (B c' d a b (-(p*n)))
    simp only [pair, W, add_mul, sum_add_distrib]
    exact hu.trans (le_of_eq (by ring))
  have hc : 0 ≤ coeff ε * ker ((N:ℝ)^6) ((k:ℝ)-z) :=
    mul_nonneg (by unfold coeff; positivity) (ker_nn _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left H hc).trans (le_of_eq ?_))
  swap
  · unfold ker tailC; ring
  rw [cost_eq, mul_sum,box,sum_product]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact term h s he hzn hkl (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))

theorem hit (h : Scale N n) (s : Shape p ε (1/N)) (hz : z ≤ n) :
    Hit N n p z (table n z p ε (1/N)) := by
  intro u hv hn hx hy ht ha hb
  have hv' := hv
  unfold Steering.S.valid at hv'
  have h1 := (realScale h).1
  have hN : 0 < (N:ℝ) := by linarith
  have hi : (u.i+(u.k-u.i))+(u.j+(u.l-u.j))=n := by omega
  have hmass : u.k+u.l-(u.i+u.j) = (u.k-u.i)+(u.l-u.j) := by omega
  rw [Steering.mass,hmass,mul_comm]
  apply table_good s hz hi
  have he : (u.k:ℝ)+u.l = n := by exact_mod_cast hn
  have hd : PacketAnalytic.drift p z u.i (u.k-u.i) u.j (u.l-u.j) =
      Steering.D p (GridDecode.c p) z n u := by
    unfold PacketAnalytic.drift Steering.D ct GridDecode.c gap
    rw [Nat.cast_sub hv'.1,Nat.cast_sub hv'.2,← he]; ring
  have hu : tot p u.i (u.k-u.i) u.j (u.l-u.j) = Steering.X p u+Steering.Y p u := by
    unfold tot Steering.X Steering.Y
    rw [Nat.cast_sub hv'.1,Nat.cast_sub hv'.2]; ring
  have hh : diff p u.i (u.k-u.i) u.j (u.l-u.j) = Steering.X p u-Steering.Y p u := by
    unfold diff Steering.X Steering.Y
    rw [Nat.cast_sub hv'.1,Nat.cast_sub hv'.2]; ring
  rw [Good,hd,hu,hh]
  refine ⟨?_,?_,?_⟩
  · rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),mul_one,abs_le]
    have ht' : 1+(N:ℝ) ≤ (N:ℝ)^3 := by
      have hm := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ N) (by decide : 2 ≤ 3)
      nlinarith
    constructor <;> linarith [(biasRange h s).2]
  · rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
    unfold T at ht; linarith
  · rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
    unfold M at hx hy; linarith [abs_sub (Steering.X p u) (Steering.Y p u)]

def epsilon : ℝ := 1/1000000
def lowerConstant : ℝ := (1/20000000) / (4*(4*(2*tailC epsilon)))

theorem lowerConstant_pos : 0 < lowerConstant := by
  unfold lowerConstant tailC coeff epsilon
  positivity

/-- SharpLower, with a different discrete smoothing and decoder.
    No analytic input hypotheses remain. -/
theorem lower (n : ℕ) (hn : 1000^14 ≤ n) :
    Comparison.Witness n (lowerConstant * (n:ℝ)^(6/7:ℝ)) := by
  obtain ⟨N,h⟩ := scale_exists n hn
  have hε : 0 < epsilon := by unfold epsilon; norm_num
  apply fromPackets h (by unfold tailC coeff; positivity : 0 < tailC epsilon)
  intro a t hp hq _hl hr
  have h1 := (realScale h).1
  have hN : 0 < (N:ℝ) := by linarith
  have ha : Shape a epsilon (1/N) :=
    ⟨hε.le,le_rfl,by positivity,hp,hq,(div_le_iff₀ hN).mpr (by linarith)⟩
  exact ⟨table n t a epsilon (1/N), table_coherent ha _ _, hit h ha (by omega),
    tail h ha hε _hl hr⟩

end Decay
