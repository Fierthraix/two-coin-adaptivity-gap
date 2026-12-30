import Assembly

/-! Explicit integral target grid for the adaptive lower construction.
    N^14 ≤ n ≤ 2 N^14, N ≥ 1000. -/
noncomputable section
namespace GridDecode
open Steering Decode Assembly Score Realize Comparison

structure Scale (N n : ℕ) : Prop where
  big : 1000 ≤ N
  lo : N^14 ≤ n
  hi : n ≤ 2*N^14

variable {N n : ℕ}

def groups (N : ℕ) := N^6 / 1000000 + 1
def half (N : ℕ) := 32*N^2
abbrev G (N : ℕ) := Fin (groups N)
abbrev H (N : ℕ) := Fin (2*half N+1)
abbrev Id (N : ℕ) := G N × H N
instance (N : ℕ) : Nonempty (G N) := ⟨⟨0,by unfold groups; omega⟩⟩
def pilot (n : ℕ) := n / 4
def W (N : ℕ) := 4*(N:ℝ)^7
def T (N : ℕ) := (N:ℝ)^5
def M (N : ℕ) := 16*(N:ℝ)^7
def δ (N : ℕ) := 1/(2*(N:ℝ)^9)
def q (g : G N) := (1:ℝ)/2-3/(4*N)+64*g.val/(N:ℝ)^7
def prob (j : Id N) := bias (q j.1) (δ N) j.2
def c (p : ℝ) := 2*p/(1-2*p)
def base (n : ℕ) (g : G N) := n/3 + 1 + g.val*(2*half N+1)*N^6
def target (n : ℕ) (j : Id N) := base n j.1 + j.2.val*N^6
def K (n : ℕ) (g : G N) := base n g - 256*N^6
def L (n : ℕ) (g : G N) := n - (base n g + (2*half N+256)*N^6)

theorem realScale (h : Scale N n) :
    1000 ≤ (N:ℝ) ∧ (N:ℝ)^14 ≤ n ∧ (n:ℝ) ≤ 2*(N:ℝ)^14 :=
  ⟨by exact_mod_cast h.big, by exact_mod_cast h.lo, by exact_mod_cast h.hi⟩

theorem sizes (h : Scale N n) (g : G N) :
    pilot n ≤ K n g ∧ 0 < K n g ∧ n/4 ≤ L n g ∧ K n g+L n g ≤ n ∧
    n ≤ 2*(K n g + L n g) ∧
    2*(n-(K n g+L n g)) ≤ (N^5)^2 ∧
    (∀ j : H N, K n g + 256*N^6 ≤ target n (g,j) ∧
      target n (g,j)+L n g+256*N^6 ≤ n) := by
  have h1 := h.big
  have h2 := h.lo
  have h3 : 1000000 * g.val ≤ N^6 := by
    have u := g.isLt
    unfold groups at u
    omega
  have h4 : 1000000 ≤ N^2 := by nlinarith
  have hi : 1000 ≤ N^6 := by exact le_trans h1 (Nat.le_self_pow (by decide) _)
  have hv : 1000000 ≤ N^4 := by
    exact h4.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hb : (2*half N + 1) ≤ 65*N^2 := by unfold half; omega
  have hc : 2*half N+512 ≤ 65*N^2 := by unfold half; omega
  have hd : 1000000 * (g.val*(2*half N+1)*N^6) ≤ 65*N^14 := by
    calc
      _ = (1000000*g.val)*(2*half N+1)*N^6 := by ring
      _ ≤ N^6*(65*N^2)*N^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 hb)
      _ = _ := by ring
  have he : 2*((2*half N+512)*N^6) ≤ (N^5)^2 := by
    calc
      _ ≤ 2*((65*N^2)*N^6) := by gcongr
      _ = 130*N^8 := by ring
      _ ≤ N^2*N^8 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hf : 1000000*(N^5)^2 ≤ N^14 :=
    calc
      _ ≤ N^4*(N^5)^2 := Nat.mul_le_mul_right _ hv
      _ = _ := by ring
  rw [Nat.add_mul,Nat.mul_assoc] at he
  simp only [K,L,target,base,pilot,Nat.add_mul,Nat.mul_assoc]
  simp only [Nat.mul_assoc, Nat.add_mul] at hd
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro j
  have hu := Nat.mul_le_mul_right (N^6) (show j.val ≤ 2*half N by exact Nat.le_of_lt_succ j.isLt)
  rw [Nat.mul_assoc] at hu
  constructor <;> omega

theorem biases (h : Scale N n) (j : Id N) :
    0 < q j.1 ∧ q j.1 < 1 ∧
    1/(N:ℝ) ≤ 1-2*prob j ∧ 1-2*prob j ≤ 2*(1/(N:ℝ)) ∧
    1/4 ≤ prob j ∧ prob j < 1/2 ∧ (N:ℝ)/8 ≤ c (prob j) ∧ c (prob j) ≤ N := by
  obtain ⟨hb,_,_⟩ := realScale h
  have hn : (0:ℝ) < N := by linarith
  have hq : 1000000 * (j.1.val:ℝ) ≤ (N:ℝ)^6 := by
    have u := j.1.isLt
    unfold groups at u
    exact_mod_cast (by omega : 1000000 * j.1.val ≤ N^6)
  have hu : 64*j.1.val/(N:ℝ)^7 ≤ 1/(8*N) := by
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) j.1.val]
  have hl : 0 ≤ 64*j.1.val/(N:ℝ)^7 := by positivity
  have h1 : 0 < q j.1 := by
    have h1 : 3/((4:ℝ)*N) < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    unfold q; linarith
  have h2 : q j.1 < 1 := by
    have he : 1/((8:ℝ)*N) ≤ 3/(4*N) := by field_simp; norm_num
    unfold q; linarith
  have x : (j.2.val:ℝ) ≤ 2*half N := by exact_mod_cast Nat.le_of_lt_succ j.2.isLt
  have hx : (half N:ℝ) = 32*(N:ℝ)^2 := by simp [half]
  have hh : (half N:ℝ)*δ N ≤ 1/(8*N) := by
    rw [hx]; unfold δ; field_simp
    nlinarith [sq_nonneg ((N:ℝ)-1000),show (1000:ℝ)^6 ≤ (N:ℝ)^6 from
      pow_le_pow_left₀ (by norm_num) hb 6]
  have eh := mul_le_mul_of_nonneg_right x (show 0 ≤ δ N by unfold δ; positivity)
  have el := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.2.val)
    (show 0 ≤ δ N by unfold δ; positivity)
  have hd : 1/(N:ℝ) ≤ 1-2*prob j ∧ 1-2*prob j ≤ 2*(1/(N:ℝ)) := by
    unfold prob bias q
    rw [show 3/((4:ℝ)*N)=6*(1/(8*N)) by ring,show 1/(N:ℝ)=8*(1/(8*N)) by ring]
    constructor <;> linarith
  obtain ⟨h3,h4⟩ := hd
  have h5 : 1/4 ≤ prob j := by
    have ho : 1/(N:ℝ) ≤ 1/4 := (div_le_iff₀ hn).mpr (by linarith)
    linarith
  have hp : 0 < 1-2*prob j := lt_of_lt_of_le (by positivity) h3
  have ht : (N:ℝ)*(1/(N:ℝ)) = 1 := by field_simp
  refine ⟨h1,h2,h3,h4,h5,by linarith,?_,?_⟩
  · apply (le_div_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left h4 hn.le]
  · apply (div_le_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left h3 hn.le]

theorem separation (h : Scale N n) (i j : G N) (hij : i ≠ j) :
    W N < |(q i-q j)*pilot n| := by
  obtain ⟨hb,hu,_⟩ := realScale h
  have hn : 0 < (N:ℝ) := by linarith
  have hv : 8 * (pilot n:ℝ) ≥ n := by
    have hg : 1000 ≤ n := h.big.trans ((Nat.le_self_pow (by decide : 14 ≠ 0) N).trans h.lo)
    exact_mod_cast (show 8*pilot n ≥ n by unfold pilot; omega)
  have hm : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (Fin.ext e)) with hh|hh
    · have hh' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hh
      linarith [neg_le_abs ((i.val:ℝ)-j.val)]
    · have hh' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hh
      linarith [le_abs_self ((i.val:ℝ)-j.val)]
  rw [show q i-q j = 64*((i.val:ℝ)-j.val)/(N:ℝ)^7 by unfold q; ring,
    abs_mul,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 64),
    abs_of_pos (by positivity : 0 < (N:ℝ)^7),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  unfold W
  field_simp
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (pilot n)),
    show 0 < (N:ℝ)^14 by positivity]

theorem spacing (n : ℕ) (i j : Id N) (hij : i ≠ j) :
    (N:ℝ)^6 ≤ |(target n i:ℝ) - target n j| := by
  let r (u : Id N) := u.1.val * (2*half N+1) + u.2.val
  have hv (u : Id N) : target n u = n/3+1 + r u*N^6 := by
    simp only [target,base,r,Nat.add_mul,Nat.add_assoc]
  have he : r i ≠ r j := by
    intro e
    have eq (u : Id N) : r u % (2*half N+1) = u.2.val := by
      rw [show r u = u.2.val + (2*half N+1)*u.1.val by unfold r; ring,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.2.isLt]
    have h₂ := congrArg (fun k => k % (2*half N+1)) e
    change r i % (2*half N+1) = r j % (2*half N+1) at h₂
    rw [eq,eq] at h₂
    unfold r at e
    rw [h₂] at e
    exact hij (Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega)
      (Nat.add_right_cancel e))) (Fin.ext h₂))
  rcases lt_or_gt_of_ne he with ht|ht
  · have u : target n i + N^6 ≤ target n j := by
      rw [hv,hv]; have t := Nat.mul_le_mul_right (N^6) (show r i+1 ≤ r j from ht)
      rw [Nat.add_mul,one_mul] at t; omega
    have v : (target n i:ℝ) + (N:ℝ)^6 ≤ target n j := by exact_mod_cast u
    linarith [neg_le_abs ((target n i:ℝ)-target n j)]
  · have u : target n j + N^6 ≤ target n i := by
      rw [hv,hv]; have t := Nat.mul_le_mul_right (N^6) (show r j+1 ≤ r i from ht)
      rw [Nat.add_mul,one_mul] at t; omega
    have v : (target n j:ℝ) + (N:ℝ)^6 ≤ target n i := by exact_mod_cast u
    linarith [le_abs_self ((target n i:ℝ)-target n j)]

theorem prefixHeads (h : Scale N n) {p : ℝ} (hp : 1/4 ≤ p)
    (g : G N) (u : S) (hk : K n g ≤ u.k) (hl : L n g ≤ u.l)
    (hx : |X p u| ≤ M N) (hy : |Y p u| ≤ M N) : 0 < u.i ∧ 0 < u.j := by
  have ht : 16*(N:ℝ)^7 < (n/4:ℕ)/ (4:ℝ) := by
    have h1 : 1000 ≤ N^7 := h.big.trans (Nat.le_self_pow (by decide) N)
    have h2 : 1000 * N^7 ≤ n := (Nat.mul_le_mul_right _ h1).trans
      ((show N^7*N^7=N^14 by ring).le.trans h.lo)
    have he : 64*(N:ℝ)^7 < (n/4:ℕ) := by exact_mod_cast (by omega : 64*N^7 < n/4)
    linarith
  obtain ⟨h1,_,h2,_⟩ := sizes h g
  have h3 : ((n/4:ℕ):ℝ) ≤ u.k := by exact_mod_cast h1.trans hk
  have h4 : ((n/4:ℕ):ℝ) ≤ u.l := by exact_mod_cast h2.trans hl
  have ha := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) u.k)
  have hb := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) u.l)
  unfold X M at hx
  unfold Y M at hy
  rw [abs_le] at hx hy
  constructor
  · exact_mod_cast (by linarith : 0 < (u.i:ℝ))
  · exact_mod_cast (by linarith : 0 < (u.j:ℝ))

/-- This is a one-packet lower estimate in a terminal window.
    No probability of arrival or assumption about any policy occurs. -/
def Hit (N n : ℕ) (p : ℝ) (z : ℕ) (F : Table) : Prop :=
  ∀ u : S, u.valid → u.k+u.l = n →
    |X p u| ≤ M N → |Y p u| ≤ M N → |X p u+Y p u| ≤ 3*T N →
    -1 ≤ D p (c p) z n u → D p (c p) z n u ≤ 1+c p →
    mass p u * (9/10) ≤ |F u.i (u.k-u.i) u.j (u.l-u.j)|

def makeGroup (h : Scale N n) (f : Id N → Table)
    (hit : ∀ j, Hit N n (prob j) (target n j) (f j)) (g : G N) :
    Group (peak f) n (pilot n) (half N) (9/10) (W N) (T N) (M N) (δ N) := by
  obtain ⟨h1,h2,_,h4,h5,h6,h7⟩ := sizes h g
  have hs := biases h (g,⟨0,by omega⟩)
  obtain ⟨hb,hn,hn'⟩ := realScale h
  have hn0 : 0 < (N:ℝ) := by linarith
  refine ⟨q g,hs.1,hs.2.1,K n g,L n g,h1,h2,h4,?_,?_,?_,
    (fun j => c (prob (g,j))), (fun j => (target n (g,j):ℝ)),?_⟩
  · unfold T
    exact_mod_cast h6
  · have e : (n:ℝ) ≤ 2*((K n g:ℝ)+L n g) := by exact_mod_cast h5
    simp only [W,half,δ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    linarith
  · have e : (K n g:ℝ)+L n g ≤ n := by exact_mod_cast h4
    unfold δ T
    field_simp
    linarith
  · intro j
    let p := prob (g,j)
    let z : ℝ := target n (g,j)
    obtain ⟨_,_,_,_,hp,hp',hc,_⟩ := biases h (g,j)
    obtain ⟨hl,hr⟩ := h7 j
    have hh : 0 ≤ c p := by unfold p; linarith
    have drift (x : ℝ) (he : 256*(N:ℝ)^6 ≤ x) : 2*M N ≤ (c p + 2*p)*x := by
      unfold M p
      have ht := mul_le_mul (show (N:ℝ)/8 ≤ c (prob (g,j)) + 2*prob (g,j) by linarith)
        he (by positivity) (by linarith)
      linarith
    refine ⟨by change 0 < prob (g,j); linarith,by change prob (g,j) < 1; linarith,hh,?_,?_,?_⟩
    · apply drift
      have : (K n g:ℝ)+256*(N:ℝ)^6 ≤ target n (g,j) := by exact_mod_cast hl
      linarith
    · apply drift
      have : (target n (g,j):ℝ)+L n g+256*(N:ℝ)^6 ≤ n := by exact_mod_cast hr
      linarith
    · intro u hv he hk hu hx hy ht hd hd'
      obtain ⟨hi,hj⟩ := prefixHeads h hp g u hk hu hx hy
      apply le_trans _ (below f (g,j) u.i (u.k-u.i) u.j (u.l-u.j))
      rw [useful,ite_eq_left (And.intro hi hj)]
      exact hit (g,j) u hv he hx hy ht hd hd'

theorem order (h : Scale N n) : (n:ℝ)^(3/7:ℝ) ≤ 2*(N:ℝ)^6 := by
  obtain ⟨hb,hl,hu⟩ := realScale h
  have hn : 0 < (n:ℝ) := by
    have hp : 0 < (N:ℝ) := by linarith
    exact lt_of_lt_of_le (by positivity) hl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7 ≠ (0:ℕ))).mp
  rw [show ((n:ℝ)^(3/7:ℝ))^7 = (n:ℝ)^3 by simpa using Dyadic.root_seven hn 3]
  linarith [pow_le_pow_left₀ hn.le hu 3,show 0 ≤ (N:ℝ)^42 by positivity]

def Tail (N n : ℕ) (B : ℝ) (z : ℕ) (F : Table) : Prop :=
  ∀ k ≤ n, cost F k (n-k) ≤ B/(N:ℝ)^6 * (1/(1+|(k:ℝ)-z|/(N:ℝ)^6)^2)

/-- Reduction to one coherent packet for each bias and position.
    All grid geometry, adaptive arrival, sign choice, fixed summation,
    marginal corrections and finite-law construction are proved. -/
theorem fromPackets (h : Scale N n) {B : ℝ} (hb : 0 < B)
    (hp : ∀ (p : ℝ) (z : ℕ), 1/(N:ℝ) ≤ 1-2*p → 1-2*p ≤ 2*(1/(N:ℝ)) →
      n/4 ≤ z → z+n/4 ≤ n → ∃ f, Coherent n f ∧ Hit N n p z f ∧ Tail N n B z f) :
    Witness n ((1/20000000) / (4*(4*(2*B))) * (n:ℝ)^(6/7:ℝ)) := by
  have hg (j : Id N) : ∃ f, Coherent n f ∧ Hit N n (prob j) (target n j) f ∧
      Tail N n B (target n j) f := by
    obtain ⟨ha,_,hc,_,_,_,ht⟩ := sizes h j.1
    obtain ⟨hl,hr⟩ := ht j.2
    obtain ⟨_,_,hu,hv,_⟩ := biases h j
    change target n j + L n j.1 + 256*N^6 ≤ n at hr
    unfold pilot at ha
    apply hp _ _ hu hv
    · exact ha.trans (le_trans (Nat.le_add_right _ _) hl)
    · omega
  choose f hf hit tail using hg
  obtain ⟨h1,h2,h3⟩ := realScale h
  have hN : (0:ℝ) < N := by linarith
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by have := h.big; omega : 0 < N) _) h.lo
  have hsum : (1/20000000:ℝ)*(n:ℝ)^(3/7:ℝ) ≤
      (Fintype.card (G N):ℝ) * ((9:ℝ)/10/8) := by
    rw [Fintype.card_fin]
    have hu : (N:ℝ)^6 ≤ 1000000*(groups N:ℝ) :=
      by exact_mod_cast (by unfold groups; omega : N^6 ≤ 1000000*groups N)
    linarith [order h, Nat.cast_nonneg (α:=ℝ) (groups N)]
  apply packets f hf hn (by norm_num : (0:ℝ) < 1/20000000) (by positivity : 0 < 2*B)
    (makeGroup h f hit) (by norm_num) (by unfold W; positivity) (by unfold T; positivity)
    _ (by unfold δ; positivity) _ (by unfold pilot; omega) (separation h) hsum
    (fun j => (target n j:ℝ)) (by positivity : 0 < (N:ℝ)^6) (spacing n)
  · intro j k hk
    apply (tail j k hk).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (order h) hb.le]
  · unfold W T M
    linarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ N) (by decide : 5 ≤ 7),
      show 0 ≤ (N:ℝ)^7 by positivity]
  · unfold W; linarith

theorem scale_exists (n : ℕ) (h : 1000^14 ≤ n) : ∃ N, Scale N n := by
  have ex : ∃ m : ℕ, n < m^14 :=
    ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  have hb : 1000 < Nat.find ex := by
    by_contra! e
    exact (not_le_of_gt (Nat.find_spec ex)) ((Nat.pow_le_pow_left e 14).trans h)
  let N := Nat.find ex - 1
  have h1 : 1000 ≤ N := by omega
  have h2 : N^14 ≤ n := le_of_not_gt (Nat.find_min ex (show N < Nat.find ex by omega))
  have h3 : n < (N+1)^14 := by rw [show N+1 = Nat.find ex by omega]; exact Nat.find_spec ex
  refine ⟨N,h1,h2,?_⟩
  have he := Nat.pow_le_pow_left (show 1000*(N+1) ≤ 1001*N by omega) 14
  rw [Nat.mul_pow, Nat.mul_pow] at he
  omega

end GridDecode
