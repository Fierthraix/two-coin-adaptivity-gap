import Decode

/-! Summing a separated family of coherent word packets. -/
noncomputable section
namespace Assembly
open Realize Score Steering Comparison Finset

variable {ι : Type}

theorem ray (S : Finset ι) (z : ι → ℝ)
    (sep : ∀ i j : ι, i ≠ j → 1 ≤ |z i - z j|)
    (x : ℝ) (hx : 0 ≤ x) (hm : ∀ i ∈ S, x ≤ z i) :
    (∑ i ∈ S, 1 / (1+z i)^2) ≤ 2/(1+x) := by
  classical
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨u,hu,hmin⟩ := exists_min_image S z hs
      have h := hm u hu
      have hy := hx.trans h
      have hh (i) (hi : i ∈ S.erase u) : z u + 1 ≤ z i := by
        have hl := hmin i (mem_erase.mp hi).2
        have ht := sep i u (mem_erase.mp hi).1
        rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ht
        linarith
      have hi := ih _ (erase_ssubset hu) (z u+1) (by linarith) hh
      rw [← add_sum_erase _ _ hu]
      apply le_trans (add_le_add_right hi _)
      apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
        (by positivity : 0 < 1+x) (by linarith : 1+x ≤ 1+z u))
      field_simp
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]; positivity

theorem separated [Fintype ι] (z : ι → ℝ) (R : ℝ) (hr : 0 < R) (k : ℝ)
    (sep : ∀ i j : ι, i ≠ j → R ≤ |z i - z j|) :
    (∑ i, 1 / (1+|k-z i|/R)^2) ≤ 4 := by
  let y := fun i => (k-z i)/R
  have hy (i j) (h : i ≠ j) : 1 ≤ |y i - y j| := by
    rw [show y i-y j = (z j-z i)/R by unfold y; ring,abs_div,abs_of_pos hr]
    exact (one_le_div hr).mpr (sep j i (Ne.symm h))
  have hn (i j) (h : i ≠ j) : 1 ≤ |-y i - -y j| := by
    rw [show -y i - -y j = y j - y i by ring]
    exact hy j i (Ne.symm h)
  have h1 := ray (univ.filter fun i => 0 ≤ y i) y hy 0 le_rfl
    (fun _ h => (mem_filter.mp h).2)
  have h2 := ray (univ.filter fun i => ¬0 ≤ y i) (fun i => -y i) hn 0 le_rfl
    (fun _ h => neg_nonneg.mpr (le_of_not_ge (mem_filter.mp h).2))
  rw [← sum_filter_add_sum_filter_not univ (fun i => 0 ≤ y i)]
  apply le_trans _ (show 2/((1:ℝ)+0) + 2/(1+0) ≤ 4 by norm_num)
  apply add_le_add
  · apply le_trans _ h1
    apply sum_le_sum
    intro i hi
    rw [show |k-z i|/R = |y i| by unfold y; rw [abs_div,abs_of_pos hr],
      abs_of_nonneg (mem_filter.mp hi).2]
  · apply le_trans _ h2
    apply sum_le_sum
    intro i hi
    rw [show |k-z i|/R = |y i| by unfold y; rw [abs_div,abs_of_pos hr],
      abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)]

variable [Fintype ι]

def signed (L : ι → Table) (s : ι → Bool) : Table := fun a b c d =>
  PacketSigns.combine (fun j => L j a b c d) s

theorem coherent {n : ℕ} (L : ι → Table) (h : ∀ i, Coherent n (L i)) (s : ι → Bool) :
    Coherent n (signed L s) := by
  constructor
  · intro a b c d u v
    simp only [signed,PacketSigns.combine,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [(h j).first a b c d u v]
    split <;> ring
  · intro a b c d u v
    simp only [signed,PacketSigns.combine,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [(h j).second a b c d u v]
    split <;> ring

theorem rollMany (f : ι → Line) (r i j : ℕ) :
    roll (fun a b => ∑ e, f e a b) r i j = ∑ e, roll (f e) r i j := by
  induction r generalizing i j with
  | zero => rfl
  | succ n ih => simp only [roll,ih,sum_add_distrib]

theorem dominated (L : ι → Table) (s : ι → Bool) (k l : ℕ) :
    cost (signed L s) k l ≤ ∑ j, cost (L j) k l := by
  unfold cost
  rw [← rollMany]
  apply roll_le
  intro a b _
  rw [← rollMany]
  apply roll_le
  intro c d _
  unfold signed PacketSigns.combine
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  split <;> simp

def peak [Nonempty ι] (L : ι → Table) : Table := fun a b c d =>
  univ.sup' univ_nonempty (fun i => useful (L i) a b c d)

theorem below [Nonempty ι] (L : ι → Table) (j : ι) (a b c d : ℕ) :
    useful (L j) a b c d ≤ peak L a b c d :=
  le_sup' (fun i => useful (L i) a b c d) (mem_univ j)

theorem peak_nn [Nonempty ι] (L : ι → Table) (a b c d : ℕ) :
    0 ≤ peak L a b c d := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  apply le_trans _ (below L j a b c d)
  unfold useful
  split <;> simp

theorem select [Nonempty ι] (L : ι → Table) {n : ℕ} (t : Policy n) :
    ∃ s, leaves (peak L) t 0 0 0 0 ≤ leaves (useful (signed L s)) t 0 0 0 0 := by
  classical
  have h (r : ℕ) (u : Policy r) (a b c d : ℕ) :
      (∑ _s : ι → Bool, leaves (peak L) u a b c d) ≤
        ∑ s : ι → Bool, leaves (useful (signed L s)) u a b c d := by
    induction u generalizing a b c d with
    | leaf =>
      obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => useful (L i) a b c d)
      simp only [leaves,peak,hj]
      unfold useful signed
      by_cases h : 0 < a ∧ 0 < c
      · simp only [ite_eq_left h]
        exact PacketSigns.total (fun i => L i a b c d) j
      · simp [h]
    | first u v ih it | second u v ih it =>
      simp only [leaves,sum_add_distrib]
      exact add_le_add (ih _ _ _ _) (it _ _ _ _)
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty (h n t 0 0 0 0)
  exact ⟨s,hs⟩

/-- Only the individual fixed-split profile and local peak values on a
    decoding grid are needed. No chosen aggregate or policy is assumed. -/
theorem packets {G : Type} [Fintype G] [Nonempty ι]
    {n pilot H : ℕ} (L : ι → Table) (h : ∀ i, Coherent n (L i))
    {A W T M δ R a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (groups : G → Decode.Group (peak L) n pilot H A W T M δ)
    (hA : 0 ≤ A) (hw : 0 < W) (ht : 0 < T) (hm : 3*W+T ≤ M) (hδ : 0 < δ)
    (hsize : 8*(n:ℝ) ≤ W^2) (hpn : pilot ≤ n)
    (sep : ∀ i j : G, i ≠ j → W < |((groups i).q-(groups j).q)*pilot|)
    (many : a*(n:ℝ)^(3/7:ℝ) ≤ (Fintype.card G:ℝ) * (A/8))
    (z : ι → ℝ) (hr : 0 < R) (dist : ∀ i j : ι, i ≠ j → R ≤ |z i - z j|)
    (tail : ∀ j k, k ≤ n → cost (L j) k (n-k) ≤
      b/(n:ℝ)^(3/7:ℝ) * (1/(1+|(k:ℝ) - z j|/R)^2)) :
    Witness n (a / (4*(4*b)) * (n:ℝ)^(6/7:ℝ)) := by
  have hg := Decode.pilotSum groups (peak_nn L) hA hw ht hm hδ hsize hpn sep
  obtain ⟨t,he⟩ := achieve (peak L) n start ⟨le_rfl,le_rfl⟩
  obtain ⟨s,hs⟩ := select L t
  rw [he] at hg
  apply packetBound (signed L s) (coherent L h s) t hn ha (by positivity : 0 < 4*b)
    (many.trans (hg.trans hs))
  intro k hk
  apply (dominated L s k (n-k)).trans
  apply (sum_le_sum (fun j _ => tail j k hk)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (separated z R hr k dist) (by positivity :
    0 ≤ b/(n:ℝ)^(3/7:ℝ))).trans (le_of_eq (by ring))

end Assembly
