import Comparison
import PacketSigns

/-! Bellman induction for the adaptive half of SharpLower.
    No probability library is needed. Scores are unnormalised sums over leaves. -/
noncomputable section
namespace Steering
open Score Realize Finset

structure S where
  k : ℕ
  l : ℕ
  i : ℕ
  j : ℕ

def S.valid (s : S) := s.i ≤ s.k ∧ s.j ≤ s.l

def S.next (s : S) (first : Bool) (h : ℕ) : S :=
  if first then ⟨s.k+1,s.l,s.i+h,s.j⟩ else ⟨s.k,s.l+1,s.i,s.j+h⟩

theorem validNext {s : S} (hs : s.valid) (b : Bool) (h : ℕ) (hh : h ≤ 1) :
    (s.next b h).valid := by
  cases b <;> simp [S.next, S.valid] at * <;> omega

def start : S := ⟨0,0,0,0⟩

def opt (F : Table) : ℕ → S → ℝ
  | 0, s => F s.i (s.k-s.i) s.j (s.l-s.j)
  | r+1, s => max (opt F r (s.next true 0) + opt F r (s.next true 1))
      (opt F r (s.next false 0) + opt F r (s.next false 1))

theorem opt_nn {F : Table} (hf : ∀ a b c d, 0 ≤ F a b c d) (r : ℕ) (s : S) :
    0 ≤ opt F r s := by
  induction r generalizing s with
  | zero => exact hf _ _ _ _
  | succ r ih => rw [opt]; exact le_max_of_le_left (add_nonneg (ih _) (ih _))

theorem achieve (F : Table) (r : ℕ) (s : S) (hs : s.valid) :
    ∃ t : Policy r, opt F r s = leaves F t s.i (s.k-s.i) s.j (s.l-s.j) := by
  induction r generalizing s with
  | zero => exact ⟨.leaf,rfl⟩
  | succ r ih =>
    have H (b : Bool) (h : ℕ) (hh : h ≤ 1) := ih _ (validNext hs b h hh)
    rw [opt]
    unfold S.valid at hs
    rcases le_total (opt F r (s.next false 0) + opt F r (s.next false 1))
        (opt F r (s.next true 0) + opt F r (s.next true 1)) with hl | hl
    · obtain ⟨u,hu⟩ := H true 0 (by decide)
      obtain ⟨v,hv⟩ := H true 1 le_rfl
      refine ⟨.first u v, ?_⟩
      rw [max_eq_left hl, hu, hv, leaves]
      simp [S.next, show s.k+1-s.i = s.k-s.i+1 by omega]
    · obtain ⟨u,hu⟩ := H false 0 (by decide)
      obtain ⟨v,hv⟩ := H false 1 le_rfl
      refine ⟨.second u v, ?_⟩
      rw [max_eq_right hl, hu, hv, leaves]
      simp [S.next, show s.l+1-s.j = s.l-s.j+1 by omega]

def mass (p : ℝ) (s : S) : ℝ :=
  p^(s.i+s.j) * (1-p)^(s.k+s.l-(s.i+s.j))

def X (p : ℝ) (s : S) : ℝ := s.i - p*s.k
def Y (p : ℝ) (s : S) : ℝ := s.j - p*s.l
def energy (p x y : ℝ) (s : S) := (X p s-x)^2 + (Y p s-y)^2

theorem mass_nn {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (s : S) : 0 ≤ mass p s := by
  have := sub_nonneg.mpr hq
  unfold mass
  positivity

theorem mass_next (p : ℝ) (s : S) (hs : s.valid) (b : Bool) :
    mass p (s.next b 0) = mass p s * (1-p) ∧ mass p (s.next b 1) = mass p s * p := by
  have e : s.k+s.l+1-(s.i+s.j) = s.k+s.l-(s.i+s.j)+1 := by
    unfold S.valid at hs
    omega
  cases b <;> simp [mass, S.next, Nat.add_right_comm s.k 1 s.l,
    Nat.add_right_comm s.i 1 s.j, Nat.add_assoc s.k s.l 1 |>.symm,
    Nat.add_assoc s.i s.j 1 |>.symm, e, pow_succ] <;> constructor <;> ring

theorem variance (p x y : ℝ) (s : S) (b : Bool) :
    (1-p)*energy p x y (s.next b 0) + p*energy p x y (s.next b 1) =
    energy p x y s + p*(1-p) := by
  cases b <;> simp [energy, X, Y, S.next] <;> ring

def credit (p x y A V : ℝ) (r : ℕ) (s : S) :=
  mass p s * A * (1 - (energy p x y s + r) / V)

theorem drift {p x y A V : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (ha : 0 ≤ A) (hv : 0 < V) (r : ℕ) (s : S) (hs : s.valid) (b : Bool) :
    credit p x y A V (r+1) s ≤
    credit p x y A V r (s.next b 0) + credit p x y A V r (s.next b 1) := by
  have u := variance p x y s b
  have h := mul_nonneg (mul_nonneg (mass_nn hp hq s) ha)
    (show 0 ≤ 1 - p*(1-p) by nlinarith [sq_nonneg (p-1/2)])
  obtain ⟨h0,h1⟩ := mass_next p s hs b
  unfold credit
  rw [h0,h1,Nat.cast_succ]
  field_simp
  linarith only [h, congrArg (fun t => mass p s * A * t) u]

/-- A branch preserving the reachable states suffices. The quadratic
    loss pays for all the remaining tosses, even for adaptive choices. -/
theorem backward (F : Table) (hf : ∀ a b c d, 0 ≤ F a b c d)
    {p A V : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ha : 0 ≤ A) (hv : 0 < V)
    (x y : ℝ) (m t : ℕ) (R : S → Prop)
    (step : ∀ s : S, s.valid → R s → s.k+s.l < m →
      ∃ b : Bool, ∀ h : ℕ, h ≤ 1 → R (s.next b h))
    (target : ∀ s : S, s.valid → R s → s.k+s.l = m →
      energy p x y s ≤ V → mass p s * A ≤ opt F t s)
    (r : ℕ) (s : S) (hs : s.valid) (hr : R s) (he : s.k+s.l+r = m) :
    credit p x y A V r s ≤ opt F (t+r) s := by
  induction r generalizing s with
  | zero =>
    rw [Nat.add_zero] at he ⊢
    unfold credit
    rw [Nat.cast_zero,add_zero]
    by_cases h : energy p x y s ≤ V
    · apply le_trans _ (target s hs hr he h)
      apply mul_le_of_le_one_right (mul_nonneg (mass_nn hp hq s) ha)
      have nn : 0 ≤ energy p x y s := by unfold energy; positivity
      exact sub_le_self _ (div_nonneg nn hv.le)
    · apply le_trans _ (opt_nn hf t s)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mass_nn hp hq s) ha)
        (sub_nonpos.mpr ((one_le_div hv).mpr (le_of_not_ge h)))
  | succ r ih =>
    obtain ⟨b,hb⟩ := step s hs hr (by omega)
    have hh (u : ℕ) (hu : u ≤ 1) := ih _ (validNext hs b u hu) (hb u hu)
      (by cases b <;> simp [S.next] <;> omega)
    apply (drift hp hq ha hv r s hs b).trans
    apply (add_le_add (hh 0 (by decide)) (hh 1 le_rfl)).trans
    rw [Nat.add_succ, opt]
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _

def D (p c z : ℝ) (n : ℕ) (s : S) :=
  c*((s.k:ℝ)-z)+s.i-s.j-p*(2*z-n)

def locked (p c z : ℝ) (n K L : ℕ) (s : S) :=
  K ≤ s.k ∧ L ≤ s.l ∧ (s.l=L ∨ -1 ≤ D p c z n s) ∧ (s.k=K ∨ D p c z n s ≤ 1+c)

theorem locked_step {p c z : ℝ} (hc : 0 ≤ c) {n K L : ℕ} (s : S)
    (h : locked p c z n K L s) :
    ∃ b, ∀ u : ℕ, u ≤ 1 → locked p c z n K L (s.next b u) := by
  obtain ⟨hk,hl,hlo,hhi⟩ := h
  by_cases h : D p c z n s < 0
  · refine ⟨true, ?_⟩
    intro u hu
    have hu' : (u:ℝ) ≤ 1 := by exact_mod_cast hu
    have hd : D p c z n (s.next true u) = D p c z n s + c + u := by
      simp [S.next,D]; ring
    refine ⟨Nat.le.step hk,hl,?_,Or.inr (by rw [hd]; linarith)⟩
    exact hlo.imp id (fun h' => by rw [hd]; linarith [(Nat.cast_nonneg (α:=ℝ) u)])
  · refine ⟨false, ?_⟩
    intro u hu
    have hu' : (u:ℝ) ≤ 1 := by exact_mod_cast hu
    have hd : D p c z n (s.next false u) = D p c z n s - u := by
      simp [S.next,D]; ring
    refine ⟨hk,Nat.le.step hl,Or.inr (by rw [hd]; linarith),?_⟩
    exact hhi.imp id (fun h' => by rw [hd]; linarith [(Nat.cast_nonneg (α:=ℝ) u)])

theorem components {p x y T : ℝ} {s : S} (ht : 0 ≤ T)
    (he : energy p x y s ≤ T^2) : |X p s-x| ≤ T ∧ |Y p s-y| ≤ T := by
  unfold energy at he
  constructor
  · exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (Y p s-y)]) ht
  · exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (X p s-x)]) ht

theorem halfCredit {p A V x y : ℝ} {r : ℕ} {s : S}
    (hp : 0 ≤ p) (hq : p ≤ 1) (ha : 0 ≤ A) (hv : 0 < V)
    (h : 2*(energy p x y s + r) ≤ V) :
    mass p s * (A/2) ≤ credit p x y A V r s := by
  unfold credit
  rw [← mul_div_assoc, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mass_nn hp hq s) ha)
  have h' := (div_le_iff₀ hv).mpr (show energy p x y s + r ≤ 1/2 * V by linarith)
  linarith

/-- Final feedback phase. The hypothesis on F is tested only in the
    rectangle where the packet integral is large. -/
theorem steer (F : Table) (hf : ∀ a b c d, 0 ≤ F a b c d)
    {p c z T M A : ℝ} {n r : ℕ} {s : S}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hc : 0 ≤ c) (ha : 0 ≤ A)
    (ht : 0 < T) (hs : s.valid) (hn : s.k+s.l+r = n) (hr : 2*(r:ℝ) ≤ T^2)
    (hL : (c+2*p)*(z-s.k) ≥ 2*M)
    (hR : (c+2*p)*((n:ℝ)-s.l-z) ≥ 2*M)
    (hx : |X p s|+T ≤ M) (hy : |Y p s|+T ≤ M)
    (hu : |X p s + Y p s| ≤ T)
    (hg : ∀ u : S, u.valid → u.k+u.l = n → s.k ≤ u.k → s.l ≤ u.l →
      |X p u| ≤ M → |Y p u| ≤ M → |X p u + Y p u| ≤ 3*T →
      -1 ≤ D p c z n u → D p c z n u ≤ 1+c → mass p u * A ≤ opt F 0 u) :
    mass p s * (A/2) ≤ opt F r s := by
  have target (u : S) (hv : u.valid) (h : locked p c z n s.k s.l u)
      (he : u.k+u.l = n) (hd : energy p (X p s) (Y p s) u ≤ T^2) :
      mass p u * A ≤ opt F 0 u := by
    obtain ⟨hk,hl,hlo,hhi⟩ := h
    obtain ⟨dx,dy⟩ := components ht.le hd
    rw [abs_le] at dx dy hu
    have xx : |X p u| ≤ M := by
      rw [abs_le]; constructor <;> linarith [le_abs_self (X p s),neg_le_abs (X p s)]
    have yy : |Y p u| ≤ M := by
      rw [abs_le]; constructor <;> linarith [le_abs_self (Y p s),neg_le_abs (Y p s)]
    have ht' : (u.k:ℝ)+u.l = n := by exact_mod_cast he
    have de : D p c z n u = (c+2*p)*(u.k-z)+X p u-Y p u := by
      unfold D X Y
      rw [← ht']
      ring
    apply hg u hv he hk hl xx yy (by rw [abs_le]; constructor <;> linarith)
    · rcases hlo with eq|good
      · rw [de,show (u.k:ℝ) = (n:ℝ)-s.l by rw [eq] at ht'; linarith]
        linarith [neg_le_abs (X p u), le_abs_self (Y p u)]
      · exact good
    · rcases hhi with eq|good
      · rw [de,eq]
        linarith [le_abs_self (X p u), neg_le_abs (Y p u)]
      · exact good
  have hv : 0 < T^2 := by positivity
  have ht' : 2*(energy p (X p s) (Y p s) s + r) ≤ T^2 := by simpa [energy] using hr
  have h := backward F hf hp hq ha hv (X p s) (Y p s) n 0
    (locked p c z n s.k s.l) (fun u _ hu _ => locked_step hc u hu)
    target r s hs ⟨le_rfl,le_rfl,Or.inl rfl,Or.inl rfl⟩ hn
  rw [zero_add] at h
  exact (halfCredit hp hq ha hv ht').trans h

end Steering
