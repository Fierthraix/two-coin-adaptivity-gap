import Steering

/-! A two-stage decoder from terminal second moments.
    The grid index is rounded toward the group bias. -/
noncomputable section
namespace Decode
open Steering Score Realize Finset

theorem tilt (p q : ℝ) (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (s : S) (hs : s.valid) (h : (q-p)*(X p s+Y p s) ≤ 0) :
    mass q s ≤ mass p s := by
  have pp := sub_pos.mpr hp'
  have qq := sub_pos.mpr hq'
  let i := s.i+s.j
  let j := s.k+s.l-(s.i+s.j)
  have he : X p s + Y p s = (i:ℝ) - p * (i + (j:ℝ)) := by
    have e : (i:ℝ) + j = (s.k:ℝ)+s.l := by
      exact_mod_cast (show i+j = s.k+s.l by unfold S.valid at hs; unfold i j; omega)
    rw [e]; simp only [X,Y,i,Nat.cast_add]; ring
  rw [he] at h
  change q^i * (1-q)^j ≤ p^i * (1-p)^j
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have a := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have b := Real.log_le_sub_one_of_pos (div_pos qq pp)
  rw [Real.log_div hq.ne' hp.ne'] at a
  rw [Real.log_div qq.ne' pp.ne'] at b
  have g : i*(q/p-1) + j*((1-q)/(1-p)-1) ≤ (0:ℝ) := by
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) j)]

def bias (q δ : ℝ) {H : ℕ} (h : Fin (2*H+1)) := q + ((h.val:ℝ)-H)*δ

theorem roundGrid {H : ℕ} {z e : ℝ} (he : 0 < e) (hz : |z| ≤ H*e) :
    ∃ h : Fin (2*H+1), let j := (h.val:ℝ)-H;
                        |z - j*e| ≤ e ∧ 0 ≤ j*(z-j*e) ∧ |j*e| ≤ |z| := by
  let u := ⌊|z|/e⌋₊
  have h0 : 0 ≤ (u:ℝ) := by positivity
  have h1 : (u:ℝ)*e ≤ |z| := (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  have h2 : |z| < ((u:ℝ)+1)*e := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  have hu : u ≤ H := by exact_mod_cast le_of_mul_le_mul_right (h1.trans hz) he
  by_cases h : 0 ≤ z
  · refine ⟨⟨H+u,by omega⟩, ?_⟩
    dsimp only
    simp only [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg h] at h1 h2 ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)*e)]
    exact ⟨by linarith,mul_nonneg h0 (sub_nonneg.mpr h1),h1⟩
  · refine ⟨⟨H-u,by omega⟩, ?_⟩
    dsimp only
    simp only [abs_of_neg (lt_of_not_ge h)] at h1 h2 ⊢
    rw [Nat.cast_sub hu, show (H:ℝ)-u-H = -u by ring, neg_mul,sub_neg_eq_add,
      abs_of_nonpos (by linarith : z+u*e ≤ 0), abs_neg, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)*e)]
    exact ⟨by linarith,mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),h1⟩

theorem chooseBias {H : ℕ} {q δ W T : ℝ} {s : S}
    (hδ : 0 < δ) (hc : 2*W ≤ H * (δ * (s.k + (s.l:ℝ))))
    (ht : δ * (s.k + (s.l:ℝ)) ≤ T) (hk : 0 < s.k)
    (hx : |X q s| ≤ W) (hy : |Y q s| ≤ W) :
    ∃ h : Fin (2*H+1), let p := bias q δ h;
                        |X p s + Y p s| ≤ T ∧ (q-p)*(X p s+Y p s) ≤ 0 ∧
                        |X p s| ≤ 3*W ∧ |Y p s| ≤ 3*W := by
  have hxy := (abs_add_le (X q s) (Y q s)).trans (add_le_add hx hy)
  obtain ⟨h,hh⟩ := roundGrid (H := H) (z:= X q s+Y q s)
    (by positivity : 0 < δ * (s.k + (s.l:ℝ))) (by linarith)
  refine ⟨h,?_⟩
  let u := (h.val:ℝ)-H
  let p := bias q δ h
  have ex : X p s = X q s - (u*δ)*s.k := by unfold X p bias u; ring
  have ey : Y p s = Y q s - (u*δ)*s.l := by unfold Y p bias u; ring
  have es : X p s+Y p s = X q s+Y q s-u*(δ*(s.k+(s.l:ℝ))) := by rw [ex,ey]; ring
  obtain ⟨hu,hw,he⟩ := hh
  have e : |u*δ| *s.k + |u*δ| *s.l ≤ 2*W := by
    rw [← mul_add,← abs_of_nonneg (show 0 ≤ (s.k:ℝ)+s.l by positivity),← abs_mul,mul_assoc]
    exact he.trans (by linarith)
  dsimp only
  change |X p s+Y p s| ≤ T ∧ (q-p)*(X p s+Y p s) ≤ 0 ∧ |X p s| ≤ 3*W ∧ |Y p s| ≤ 3*W
  rw [es]
  refine ⟨hu.trans ht,?_,?_,?_⟩
  · rw [show q-p = -(u*δ) by unfold p bias u; ring, neg_mul, mul_comm u, mul_assoc]
    exact neg_nonpos.mpr (mul_nonneg hδ.le hw)
  · rw [ex]; apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.k)]
    linarith [show 0 ≤ |u*δ| *s.l by positivity]
  · rw [ey]; apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.l)]
    linarith [show 0 ≤ |u*δ| *s.k by positivity]

/-- Sufficient deterministic geometry for one group of packets. -/
structure Group (F : Table) (n pilot H : ℕ) (A W T M δ : ℝ) where
  q : ℝ
  q0 : 0 < q
  q1 : q < 1
  K : ℕ
  L : ℕ
  left : pilot ≤ K
  live : 0 < K
  size : K+L ≤ n
  time : 2*((n-(K+L):ℕ):ℝ) ≤ T^2
  reach : 2*W ≤ H * (δ * (K + (L:ℝ)))
  mesh : δ * (K + (L:ℝ)) ≤ T
  c : Fin (2*H+1) → ℝ
  z : Fin (2*H+1) → ℝ
  packet : ∀ h, let p := bias q δ h;
    0 < p ∧ p < 1 ∧ 0 ≤ c h ∧
    2*M ≤ (c h+2*p)*(z h-K) ∧ 2*M ≤ (c h+2*p)*((n:ℝ)-L-z h) ∧
    ∀ u : S, u.valid → u.k+u.l = n → K ≤ u.k → L ≤ u.l →
      |X p u| ≤ M → |Y p u| ≤ M → |X p u + Y p u| ≤ 3*T →
      -1 ≤ D p (c h) (z h) n u → D p (c h) (z h) n u ≤ 1+c h →
      mass p u * A ≤ opt F 0 u

variable {F : Table} {n pilot H : ℕ} {A W T M δ : ℝ}

theorem groupEnd (g : Group F n pilot H A W T M δ)
    (hf : ∀ a b c d, 0 ≤ F a b c d) (ha : 0 ≤ A) (hw : 0 ≤ W)
    (ht : 0 < T) (hm : 3*W+T ≤ M) (hδ : 0 < δ)
    (s : S) (hs : s.valid) (hk : s.k = g.K) (hl : s.l = g.L)
    (he : energy g.q 0 0 s ≤ W^2) :
    mass g.q s * (A/2) ≤ opt F (n-(g.K+g.L)) s := by
  obtain ⟨hx,hy⟩ := components hw he
  simp only [sub_zero] at hx hy
  obtain ⟨h,hu,hdir,hx',hy'⟩ := chooseBias (H:=H) (T:=T) hδ
    (by rw [hk,hl]; exact g.reach) (by rw [hk,hl]; exact g.mesh)
    (by rw [hk]; exact g.live) hx hy
  obtain ⟨hp,hp',hc,hl',hr',good⟩ := g.packet h
  apply (mul_le_mul_of_nonneg_right (tilt _ _ hp hp' g.q0 g.q1 s hs hdir) (by positivity : 0 ≤ A/2)).trans
  apply steer (n:=n) F hf hp.le hp'.le hc ha ht hs (by rw [hk,hl]; exact Nat.add_sub_of_le g.size)
    g.time (by rw [hk]; exact hl') (by rw [hl]; exact hr') (by linarith) (by linarith) hu
  rw [hk,hl]
  exact good

theorem groupPilot (g : Group F n pilot H A W T M δ)
    (hf : ∀ a b c d, 0 ≤ F a b c d) (ha : 0 ≤ A) (hw : 0 < W)
    (ht : 0 < T) (hm : 3*W+T ≤ M) (hδ : 0 < δ)
    (hsize : 4*(n:ℝ) ≤ W^2)
    (s : S) (hs : s.valid) (hk : s.k = pilot) (hl : s.l = 0)
    (he : energy g.q 0 0 s ≤ (W/2)^2) :
    mass g.q s * (A/4) ≤ opt F (n-pilot) s := by
  let R : S → Prop := fun u => u.k ≤ g.K ∧ u.l ≤ g.L
  have step (u : S) (_ : u.valid) (hu : R u) (hz : u.k+u.l < g.K+g.L) :
      ∃ b, ∀ v : ℕ, v ≤ 1 → R (u.next b v) := by
    unfold R at hu
    by_cases h : u.k < g.K
    · exact ⟨true, fun _ _ => ⟨h,hu.2⟩⟩
    · exact ⟨false, fun _ _ => ⟨hu.1,show u.l+1 ≤ g.L by omega⟩⟩
  have target (u : S) (hv : u.valid) (hu : R u) (hz : u.k+u.l = g.K+g.L) :=
    groupEnd g hf ha hw.le ht hm hδ u hv
      (by unfold R at hu; omega) (by unfold R at hu; omega)
  have hg := g.size
  have hp := g.left
  have hv : 0 < W^2 := by positivity
  have h := backward F hf g.q0.le g.q1.le (by positivity : 0 ≤ A/2) hv
    0 0 (g.K+g.L) (n-(g.K+g.L)) R step target (g.K+g.L-pilot) s hs
    ⟨hk ▸ hp, by rw [hl]; exact Nat.zero_le _⟩ (by omega)
  rw [show n-(g.K+g.L)+(g.K+g.L-pilot) = n-pilot by omega] at h
  have hle : ((g.K+g.L-pilot : ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : g.K+g.L-pilot ≤ n)
  rw [show A/4 = A/2/2 by ring]
  exact (halfCredit g.q0.le g.q1.le (by positivity : 0 ≤ A/2) hv (by linarith)).trans h

variable {G : Type} [Fintype G]

/-- At the pilot boundary at most one quadratic lower estimate is positive.
    Before the boundary take the first coin for everyone. -/
theorem pilotSum (g : G → Group F n pilot H A W T M δ)
    (hf : ∀ a b c d, 0 ≤ F a b c d) (ha : 0 ≤ A) (hw : 0 < W)
    (ht : 0 < T) (hm : 3*W+T ≤ M) (hδ : 0 < δ)
    (hsize : 8*(n:ℝ) ≤ W^2) (hpn : pilot ≤ n)
    (sep : ∀ a b : G, a ≠ b → W < |((g a).q-(g b).q)*pilot|) :
    (Fintype.card G:ℝ) * (A/8) ≤ opt F n start := by
  classical
  let V := (W/2)^2
  have hv : 0 < V := by unfold V; positivity
  let f (a : G) := credit (g a).q 0 0 (A/4) V
  have nn : 0 ≤ A/4 := by positivity
  have edge (s : S) (hs : s.valid) (hk : s.k = pilot) (hl : s.l = 0) :
      ∑ a, f a 0 s ≤ opt F (n-pilot) s := by
    have weak (a : G) (hu : ¬energy (g a).q 0 0 s ≤ V) : f a 0 s ≤ 0 := by
      unfold f credit
      rw [Nat.cast_zero,add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mass_nn (g a).q0.le (g a).q1.le s) nn)
        (sub_nonpos.mpr ((one_le_div hv).mpr (le_of_not_ge hu)))
    by_cases h : ∃ a, energy (g a).q 0 0 s ≤ V
    · obtain ⟨a,ha'⟩ := h
      have uniq (b : G) (hba : b ≠ a) : f b 0 s ≤ 0 := by
        apply weak
        intro hb
        have e₁ := (components (by positivity : 0 ≤ W/2) ha').1
        have e₂ := (components (by positivity : 0 ≤ W/2) hb).1
        have e := sep b a hba
        simp only [X,hk,sub_zero,abs_le] at e₁ e₂
        exact (not_le_of_gt e) (abs_le.mpr ⟨by linarith,by linarith⟩)
      rw [← add_sum_erase _ _ (mem_univ a)]
      apply add_le_of_le_of_nonpos _ (sum_nonpos fun b h => uniq b (mem_erase.mp h).1)
      apply le_trans _ (groupPilot (g a) hf ha hw ht hm hδ
        (by linarith [Nat.cast_nonneg (α:=ℝ) n]) s hs hk hl ha')
      apply mul_le_of_le_one_right
        (mul_nonneg (mass_nn (g a).q0.le (g a).q1.le s) nn)
      have hne : 0 ≤ energy (g a).q 0 0 s := by unfold energy; positivity
      exact sub_le_self _ (by positivity)
    · exact (sum_nonpos fun a _ => weak a (fun u => h ⟨a,u⟩)).trans
        (opt_nn hf (n-pilot) s)
  have go (r : ℕ) (s : S) (hs : s.valid) (hk : s.k+r = pilot) (hl : s.l = 0) :
      ∑ a, f a r s ≤ opt F (n-pilot+r) s := by
    induction r generalizing s with
    | zero => exact edge s hs hk hl
    | succ r ih =>
      have h (u : ℕ) (hu : u ≤ 1) := ih (s.next true u) (validNext hs true u hu)
        (by change s.k+1+r = pilot; omega) hl
      apply (sum_le_sum (s:=univ) (fun a _ =>
        drift (x:=0) (y:=0) (g a).q0.le (g a).q1.le nn hv r s hs true)).trans
      rw [sum_add_distrib, Nat.add_succ,opt]
      exact le_max_of_le_left (add_le_add (h 0 (by decide)) (h 1 le_rfl))
  have h := go pilot start ⟨le_rfl,le_rfl⟩ (Nat.zero_add _) rfl
  rw [Nat.sub_add_cancel hpn] at h
  apply le_trans _ h
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a _
  have hp : (pilot:ℝ) ≤ n := by exact_mod_cast hpn
  have hs : 2*(energy (g a).q 0 0 start + pilot) ≤ V := by
    simp [energy,X,Y,start,V]; linarith
  have hh := halfCredit (g a).q0.le (g a).q1.le nn hv hs
  rw [show A/8=A/4/2 by ring]
  simpa only [show mass (g a).q start = 1 by simp [mass,start],one_mul] using hh

end Decode
