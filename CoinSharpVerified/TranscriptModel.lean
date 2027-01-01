import SharpGap

/-!
# Literal ordered observations in the two-coin experiment

A transcript records (coin, outcome) at each step. False denotes the first
coin for choices and a tail for outcomes. The conditional probability is a
product over time. Both hypotheses mix this same product by sampling one
pair of biases for the entire experiment.

The order of coordinates matters. In particular the total variation sums
below are over full transcripts or pairs of ordered words. No head-count
quotient or dynamic-programming formula enters these definitions.
-/
noncomputable section
namespace TranscriptModel
open Realize Score Finset

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Transcript (n : ℕ) := Fin n → Bool × Bool

variable {n k l D : ℕ}

def cons {α : Type} (b : α) (u : Fin n → α) : Fin (n+1) → α :=
  Fin.cons (α:=fun _ => α) b u

def tail {α : Type} (u : Fin (n+1) → α) : Fin n → α := fun i => u i.succ

@[simp] theorem cons_zero {α : Type} (b : α) (u : Fin n → α) : cons b u 0 = b :=
  Fin.cons_zero _ _

@[simp] theorem cons_succ {α : Type} (b : α) (u : Fin n → α) (i : Fin n) :
    cons b u i.succ = u i := Fin.cons_succ _ _ _

@[simp] theorem tail_cons {α : Type} (b : α) (u : Fin n → α) :
    tail (cons b u) = u := funext fun _ => cons_succ _ _ _

theorem eta {α : Type} (u : Fin (n+1) → α) : cons (u 0) (tail u) = u :=
  Fin.cons_self_tail (α:=fun _ => α) u

theorem sum_word (F : Word (n+1) → ℝ) :
    ∑ w, F w = ∑ w : Word n, F (cons false w) + ∑ w : Word n, F (cons true w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F,
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

/-- Deterministic decisions indexed by an ordered outcome string. -/
abbrev Decisions (n : ℕ) := Word n → Fin n → Bool

/-- Only outcomes strictly before a toss may determine its coin. -/
def Causal (d : Decisions n) : Prop :=
  ∀ i u v, (∀ j < i, u j = v j) → d u i = d v i

def decisions : {n : ℕ} → Policy n → Decisions n
  | _, .leaf, _ => Fin.elim0
  | _, .first t h, w =>
    cons false (decisions (if w 0 then h else t) (tail w))
  | _, .second t h, w =>
    cons true (decisions (if w 0 then h else t) (tail w))

def record (d : Decisions n) (w : Word n) : Transcript n := fun i => (d w i,w i)
def results (z : Transcript n) : Word n := fun i => (z i).2

theorem record_injective (d : Decisions n) : Function.Injective (record d) :=
  Function.LeftInverse.injective (show Function.LeftInverse results (record d) from fun _ => rfl)

private theorem step_causal (coin : Bool) {t h : Decisions n} (ht : Causal t) (hh : Causal h) :
    Causal (fun w : Word (n+1) => cons coin ((if w 0 then h else t) (tail w))) := by
  intro i u v
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    intro he
    have he₀ := he 0 (Fin.succ_pos _)
    have he' (j : Fin n) (hj : j < i) : tail u j = tail v j :=
      he j.succ (Fin.succ_lt_succ_iff.mpr hj)
    simp only [cons_succ,he₀]
    split
    · exact hh i _ _ he'
    · exact ht i _ _ he'

theorem causal (t : Policy n) : Causal (decisions t) := by
  induction t with
  | leaf => exact fun i => Fin.elim0 i
  | first t h it ih =>
    simp only [decisions,apply_ite decisions]
    exact step_causal false it ih
  | second t h it ih =>
    simp only [decisions,apply_ite decisions]
    exact step_causal true it ih

/-- Every causal choice rule is represented by a policy of the same depth. -/
theorem realize (d : Decisions n) (hd : Causal d) : ∃ t : Policy n, decisions t = d := by
  induction n with
  | zero => exact ⟨.leaf,by funext w i; exact Fin.elim0 i⟩
  | succ n ih =>
    let next (b : Bool) : Decisions n := fun w i => d (cons b w) i.succ
    have hn (b : Bool) : Causal (next b) := by
      intro i u v huv
      apply hd i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa only [cons_succ] using huv j (Fin.succ_lt_succ_iff.mp hj)
    obtain ⟨t,ht⟩ := ih _ (hn false)
    obtain ⟨h,hh⟩ := ih _ (hn true)
    let c := d (fun _ => false) 0
    have hc (w) : c = d w 0 := hd 0 _ _ (by intro j hj; exact (Fin.not_lt_zero j hj).elim)
    have e (w : Word (n+1)) :
        cons c (decisions (if w 0 then h else t) (tail w)) = d w := by
      funext i
      cases i using Fin.cases with
      | zero => rw [cons_zero,hc]
      | succ i =>
        rw [cons_succ]
        split
        next he => rw [hh]; exact congrArg (fun z => d z i.succ) (by rw [← he,eta])
        next he =>
          rw [ht]
          exact congrArg (fun z => d z i.succ) (by rw [← Bool.eq_false_iff.mpr he,eta])
    cases he : c with
    | false => exact ⟨.first t h,funext fun w => by rw [he] at e; exact e w⟩
    | true => exact ⟨.second t h,funext fun w => by rw [he] at e; exact e w⟩


def toss (p : ℝ) (b : Bool) := if b then p else 1-p

/-- Observation probability at fixed biases, for a compatible transcript. -/
def path (z : Transcript n) (p q : ℝ) :=
  ∏ i, toss (if (z i).1 then q else p) (z i).2

def block (w : Word k × Word l) (p q : ℝ) :=
  (∏ i, toss p (w.1 i)) * ∏ j, toss q (w.2 j)

/-- Integrate the whole likelihood once against the joint mixing law. -/
def mix (x : Row D) (g : Grid D) (f : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, g i j * f (x i) (x j)

def adaptivePMF (x : Row D) (g : Grid D) (d : Decisions n) (z : Transcript n) :=
  if record d (results z) = z then mix x g (path z) else 0

def fixedPMF (x : Row D) (g : Grid D) (w : Word k × Word l) := mix x g (block w)

def TV {α : Type} [Fintype α] (f g : α → ℝ) := (∑ i, |f i-g i|) / 2

def adaptive (P : Pair D) (d : Decisions n) :=
  TV (adaptivePMF P.x P.μ d) (adaptivePMF P.x P.ν d)

/-- Exactly k first-coin tosses followed by l second-coin tosses. -/
def fixed (P : Pair D) (k l : ℕ) :=
  TV (fixedPMF P.x P.μ (k:=k) (l:=l)) (fixedPMF P.x P.ν)

theorem on_path (x : Row D) (g : Grid D) (d : Decisions n) (w : Word n) :
    adaptivePMF x g d (record d w) = mix x g (path (record d w)) := ite_eq_left rfl

theorem sum_transcripts (x : Row D) (μ ν : Grid D) (d : Decisions n)
    (φ : ℝ → ℝ → ℝ) (hφ : φ 0 0 = 0) :
    (∑ z, φ (adaptivePMF x μ d z) (adaptivePMF x ν d z)) =
    ∑ w, φ (mix x μ (path (record d w))) (mix x ν (path (record d w))) := by
  have he : ∀ z ∈ (univ : Finset (Transcript n)), z ∉ univ.image (record d) →
      φ (adaptivePMF x μ d z) (adaptivePMF x ν d z) = 0 := by
    intro z _ hz
    have hn : record d (results z) ≠ z := fun hh =>
      hz (mem_image.mpr ⟨_,mem_univ _,hh⟩)
    simp only [adaptivePMF,ite_eq_right hn,hφ]
  rw [← sum_subset (subset_univ _) he,sum_image (record_injective d).injOn]
  simp only [on_path]

private theorem path_first (t h : Policy n) (b : Bool) (w : Word n) :
    path (record (decisions (.first t h)) (cons b w)) =
      fun p q => toss p b * path (record (decisions (if b then h else t)) w) p q := by
  funext p q
  rw [path,Fin.prod_univ_succ]
  simp only [record,decisions,cons_zero,cons_succ,tail_cons,Bool.false_eq_true,ite_false,path]
  rfl

private theorem path_second (t h : Policy n) (b : Bool) (w : Word n) :
    path (record (decisions (.second t h)) (cons b w)) =
      fun p q => toss q b * path (record (decisions (if b then h else t)) w) p q := by
  funext p q
  rw [path,Fin.prod_univ_succ]
  simp only [record,decisions,cons_zero,cons_succ,tail_cons,ite_true,path]
  rfl

private theorem block_first (h : Bool) (w : Word k) (v : Word l) :
    block (cons h w,v) = fun p q => toss p h * block (w,v) p q := by
  funext p q
  rw [block,Fin.prod_univ_succ]
  simp only [cons_zero,cons_succ,block,mul_assoc]

private theorem block_second (h : Bool) (w : Word k) (v : Word l) :
    block (w,cons h v) = fun p q => toss q h * block (w,v) p q := by
  funext p q
  simp only [block,Fin.prod_univ_succ,cons_zero,cons_succ]
  ring


/-! Accumulating a prefix. At no point is the mixing distribution redrawn. -/
private def withPrefix (x : Row D) (g : Grid D) (a b c d : ℕ) (f : ℝ → ℝ → ℝ) :=
  mix x g (fun p q => word p a b * word q c d * f p q)

private theorem consume_first (x : Row D) (g : Grid D) (a b c d : ℕ)
    (head : Bool) (f : ℝ → ℝ → ℝ) :
    withPrefix x g a b c d (fun p q => toss p head * f p q) =
      if head then withPrefix x g (a+1) b c d f else withPrefix x g a (b+1) c d f := by
  cases head <;> simp only [toss,withPrefix,Bool.false_eq_true,ite_false,ite_true] <;>
    apply congrArg (mix x g) <;> funext p q <;> simp only [word,pow_succ] <;> ring

private theorem consume_second (x : Row D) (g : Grid D) (a b c d : ℕ)
    (head : Bool) (f : ℝ → ℝ → ℝ) :
    withPrefix x g a b c d (fun p q => toss q head * f p q) =
      if head then withPrefix x g a b (c+1) d f else withPrefix x g a b c (d+1) f := by
  cases head <;> simp only [toss,withPrefix,Bool.false_eq_true,ite_false,ite_true] <;>
    apply congrArg (mix x g) <;> funext p q <;> simp only [word,pow_succ] <;> ring

private theorem finish (x : Row D) (g : Grid D) (a b c d : ℕ) :
    withPrefix x g a b c d (fun _ _ => 1) = law x g a b c d := by
  simp only [withPrefix,mix,law,mul_one,mul_assoc]

private theorem start (x : Row D) (g : Grid D) (f : ℝ → ℝ → ℝ) :
    withPrefix x g 0 0 0 0 f = mix x g f := by
  simp only [withPrefix,word,pow_zero,mul_one,one_mul]

private def table (x : Row D) (μ ν : Grid D) (φ : ℝ → ℝ → ℝ) : Table :=
  fun a b c d => φ (law x μ a b c d) (law x ν a b c d)

private theorem leaves_sum (x : Row D) (μ ν : Grid D) (φ : ℝ → ℝ → ℝ)
    (t : Policy n) (a b c d : ℕ) :
    (∑ w, φ (withPrefix x μ a b c d (path (record (decisions t) w)))
      (withPrefix x ν a b c d (path (record (decisions t) w)))) =
      leaves (table x μ ν φ) t a b c d := by
  induction t generalizing a b c d with
  | leaf =>
    have he (z : Transcript 0) : path z = fun _ _ => 1 := by
      funext p q; exact Fin.prod_univ_zero _
    rw [Fintype.sum_unique,he,finish,finish]
    rfl
  | first t h it ih =>
    rw [sum_word]
    simp only [path_first,consume_first,Bool.false_eq_true,ite_false,ite_true,it,ih,leaves]
  | second t h it ih =>
    rw [sum_word]
    simp only [path_second,consume_second,Bool.false_eq_true,ite_false,ite_true,it,ih,leaves]

private theorem split_sum (x : Row D) (μ ν : Grid D) (φ : ℝ → ℝ → ℝ)
    (k l a b c d : ℕ) :
    (∑ w : Word k, ∑ v : Word l, φ (withPrefix x μ a b c d (block (w,v)))
      (withPrefix x ν a b c d (block (w,v)))) =
      Gap.split (table x μ ν φ) k l a b c d := by
  induction k generalizing a b with
  | zero =>
    rw [Fintype.sum_unique]
    induction l generalizing c d with
    | zero =>
      have he (w v : Word 0) : block (w,v) = fun _ _ => 1 := by
        funext p q; simp only [block,Fin.prod_univ_zero,mul_one]
      rw [Fintype.sum_unique,he,finish,finish]
      rfl
    | succ l ih =>
      rw [sum_word]
      simp only [block_second,consume_second,Bool.false_eq_true,ite_false,ite_true,ih,Gap.split2]
  | succ k ih =>
    rw [sum_word]
    simp only [block_first,consume_first,Bool.false_eq_true,ite_false,ite_true,ih,Gap.split1]

theorem adaptive_eq (P : Pair D) (t : Policy n) :
    adaptive P (decisions t) = Comparison.adaptive P t := by
  have he := leaves_sum P.x P.μ P.ν (fun u v => |u-v| / 2) t 0 0 0 0
  simp only [start] at he
  rw [adaptive,TV,sum_div]
  exact (sum_transcripts P.x P.μ P.ν (decisions t) (fun u v => |u-v| / 2) (by simp)).trans he

theorem fixed_eq (P : Pair D) (n k : ℕ) :
    fixed P k (n-k) = Comparison.fixed n P k := by
  have he := split_sum P.x P.μ P.ν (fun u v => |u-v| / 2) k (n-k) 0 0 0 0
  simp only [start] at he
  rw [fixed,TV,sum_div,Fintype.sum_prod_type]
  exact he.trans (Gap.splitTV P _ _)


/-! Nonnegativity and normalization on the full finite observation spaces. -/

def IsMass {α : Type} [Fintype α] (f : α → ℝ) : Prop :=
  (∀ z, 0 ≤ f z) ∧ ∑ z, f z = 1

private theorem toss_nonneg (P : Pair D) (i : Idx D) (b : Bool) : 0 ≤ toss (P.x i) b := by
  obtain ⟨h₁,h₂⟩ := P.bounds i
  unfold toss
  split <;> linarith

private theorem path_nonneg (P : Pair D) (i j : Idx D) (z : Transcript n) :
    0 ≤ path z (P.x i) (P.x j) := by
  apply prod_nonneg
  intro m _
  split <;> exact toss_nonneg P _ _

private theorem block_nonneg (P : Pair D) (i j : Idx D) (z : Word k × Word l) :
    0 ≤ block z (P.x i) (P.x j) :=
  mul_nonneg (prod_nonneg fun _ _ => toss_nonneg P i _)
    (prod_nonneg fun _ _ => toss_nonneg P j _)

private theorem leaves_law (x : Row D) (g : Grid D) (t : Policy n) (a b c d : ℕ) :
    leaves (law x g) t a b c d = law x g a b c d := by
  induction t generalizing a b c d with
  | leaf => rfl
  | first t h it ih | second t h it ih =>
    simp only [leaves,it,ih,law,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [word,pow_succ]
    ring

theorem adaptive_mass (P : Pair D) {g : Grid D} (hg : ∀ i j, 0 ≤ g i j)
    (hg₁ : ∑ i, ∑ j, g i j = 1) {d : Decisions n} (hd : Causal d) :
    IsMass (adaptivePMF P.x g d) := by
  constructor
  · intro z
    unfold adaptivePMF
    split
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (hg i j) (path_nonneg P i j z)
    · exact le_rfl
  obtain ⟨t,rfl⟩ := realize d hd
  have he := leaves_sum P.x g g (fun u _ => u) t 0 0 0 0
  simp only [start] at he
  apply (sum_transcripts P.x g g (decisions t) (fun u _ => u) rfl).trans
  apply he.trans
  change leaves (law P.x g) t 0 0 0 0 = 1
  rw [leaves_law]
  simpa only [law,word,pow_zero,mul_one] using hg₁

theorem fixed_mass (P : Pair D) {g : Grid D} (hg : ∀ i j, 0 ≤ g i j)
    (hg₁ : ∑ i, ∑ j, g i j = 1) (k l : ℕ) :
    IsMass (fixedPMF P.x g (k:=k) (l:=l)) := by
  constructor
  · intro z
    unfold fixedPMF mix
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hg i j) (block_nonneg P i j z)
  have he := split_sum P.x g g (fun u _ => u) k l 0 0 0 0
  simp only [start] at he
  rw [Fintype.sum_prod_type]
  apply he.trans
  obtain ⟨t,ht⟩ := Gap.realizeSplit (law P.x g) k l
  change Gap.split (law P.x g) k l 0 0 0 0 = 1
  rw [← ht,leaves_law]
  simpa only [law,word,pow_zero,mul_one] using hg₁

theorem adaptive_laws (P : Pair D) {d : Decisions n} (hd : Causal d) :
    IsMass (adaptivePMF P.x P.μ d) ∧ IsMass (adaptivePMF P.x P.ν d) :=
  ⟨adaptive_mass P P.posμ P.sumμ hd,adaptive_mass P P.posν P.sumν hd⟩

theorem fixed_laws (P : Pair D) (k l : ℕ) :
    IsMass (fixedPMF P.x P.μ (k:=k) (l:=l)) ∧ IsMass (fixedPMF P.x P.ν (k:=k) (l:=l)) :=
  ⟨fixed_mass P P.posμ P.sumμ k l,fixed_mass P P.posν P.sumν k l⟩

/-- The outcome string alone gives the same distance, since it determines
the entire transcript under the common deterministic decision rule. -/
theorem outcomes_tv (P : Pair D) (d : Decisions n) :
    adaptive P d = TV (fun w => mix P.x P.μ (path (record d w)))
      (fun w => mix P.x P.ν (path (record d w))) := by
  exact congrArg (· / 2) (sum_transcripts P.x P.μ P.ν d (fun u v => |u-v|) (by simp))


/-! Exact comparison and a supremum formulated entirely with the finite
observation laws. The support parameter D does not depend on the budget. -/

def eligible (n : ℕ) (P : Pair D) := ∃ k ≤ n, 0 < fixed P k (n-k)

theorem eligible_iff (n : ℕ) (P : Pair D) : eligible n P ↔ Comparison.eligible n P := by
  simp only [eligible,Comparison.eligible,fixed_eq]

theorem sharpPolicies : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    (∃ (P : Pair n) (d : Decisions n), Causal d ∧ eligible n P ∧
      ∀ k ≤ n, b*(n:ℝ)^((6:ℝ)/7)*fixed P k (n-k) ≤ adaptive P d) ∧
    (∀ D (P : Pair D), eligible n P → ∀ d : Decisions n, Causal d → ∃ k ≤ n,
      adaptive P d ≤ B*(n:ℝ)^((6:ℝ)/7)*fixed P k (n-k)) := by
  obtain ⟨b,B,hb,hB,h⟩ := Gap.sharpPolicies
  refine ⟨b,B,hb,hB,?_⟩
  intro n hn
  obtain ⟨⟨P,t,hP,ht⟩,hu⟩ := h n hn
  constructor
  · refine ⟨P,decisions t,causal t,(eligible_iff n P).mpr hP,?_⟩
    intro k hk
    rw [adaptive_eq,fixed_eq]
    exact ht k hk
  · intro D Q hQ d hd
    obtain ⟨u,rfl⟩ := realize d hd
    obtain ⟨k,hk,he⟩ := hu D Q ((eligible_iff n Q).mp hQ) u
    exact ⟨k,hk,by rw [adaptive_eq,fixed_eq]; exact he⟩

def fixedMax (n : ℕ) (P : Pair D) :=
  sSup {z : ℝ | ∃ k ≤ n, z = fixed P k (n-k)}

def adaptiveMax (n : ℕ) (P : Pair D) :=
  sSup {z : ℝ | ∃ d : Decisions n, Causal d ∧ z = adaptive P d}

theorem fixedMax_eq (n : ℕ) (P : Pair D) : fixedMax n P = Gap.best n P := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨k,hk,e⟩ := Gap.winner n P
    exact ⟨k,hk,e.trans (fixed_eq P n k).symm⟩
  · rintro z ⟨k,hk,rfl⟩
    rw [fixed_eq]
    exact Gap.bound P hk

theorem adaptiveMax_eq (n : ℕ) (P : Pair D) :
    adaptiveMax n P = Steering.opt (tv P) n Steering.start := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨t,ht⟩ := Steering.achieve (tv P) n Steering.start ⟨le_rfl,le_rfl⟩
    exact ⟨decisions t,causal t,by rw [adaptive_eq]; exact ht⟩
  · rintro z ⟨d,hd,rfl⟩
    obtain ⟨t,rfl⟩ := realize d hd
    rw [adaptive_eq]
    exact Gap.leOpt (tv P) t Steering.start ⟨le_rfl,le_rfl⟩

theorem eligible_pos (n : ℕ) (P : Pair D) : eligible n P ↔ 0 < fixedMax n P := by
  rw [eligible_iff,fixedMax_eq]
  refine ⟨Gap.pos,fun h => ?_⟩
  obtain ⟨k,hk,e⟩ := Gap.winner n P
  exact ⟨k,hk,h.trans_eq e⟩

def C (n : ℕ) :=
  sSup {z : ℝ | ∃ (D : ℕ) (P : Pair D), 0 < fixedMax n P ∧
    z = adaptiveMax n P / fixedMax n P}

theorem C_eq (n : ℕ) : C n = Gap.C n := by
  unfold C Gap.C Gap.ratios
  simp only [← eligible_pos,eligible_iff]
  simp only [adaptiveMax_eq,fixedMax_eq]

theorem sharp : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    b * (n:ℝ)^((6:ℝ)/7) ≤ C n ∧ C n ≤ B * (n:ℝ)^((6:ℝ)/7) := by
  simpa only [C_eq] using Gap.sharp

/-- Equivalence with the maximum discrepancy of observation events. -/
theorem testing {α : Type} [Fintype α] {f g : α → ℝ} (hf : IsMass f) (hg : IsMass g) :
    IsGreatest {d : ℝ | ∃ E : Finset α, d = |∑ i ∈ E, f i - ∑ i ∈ E, g i|} (TV f g) := by
  classical
  let z (i : α) := f i - g i
  have hsum : ∑ i, z i = 0 := by rw [show z = fun i => f i-g i from rfl,sum_sub_distrib,hf.2,hg.2,sub_self]
  have hz (E : Finset α) : ∑ i ∈ Eᶜ, z i = -(∑ i ∈ E, z i) := by
    linarith only [sum_add_sum_compl E z,hsum]
  have ht (E : Finset α) :
      TV f g = ((∑ i ∈ E, |z i|) + (∑ i ∈ Eᶜ, |z i|))/2 := by
    rw [sum_add_sum_compl]
    rfl
  constructor
  · let E := univ.filter fun i => 0 ≤ z i
    have he (i) (hi : i ∈ E) : 0 ≤ z i := (mem_filter.mp hi).2
    have hn (i) (hi : i ∈ Eᶜ) : z i ≤ 0 := le_of_not_ge
      (fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine ⟨E,?_⟩
    rw [ht E,← sum_sub_distrib]
    change _ = |∑ i ∈ E, z i|
    rw [abs_of_nonneg (sum_nonneg he),
      sum_congr rfl (fun i hi => abs_of_nonneg (he i hi)),
      sum_congr rfl (fun i hi => abs_of_nonpos (hn i hi)),sum_neg_distrib,hz]
    ring
  · rintro d ⟨E,rfl⟩
    rw [← sum_sub_distrib,ht E]
    have hl := abs_sum_le_sum_abs z Eᶜ
    rw [hz E,abs_neg] at hl
    change |∑ i ∈ E, z i| ≤ _
    linarith only [hl,abs_sum_le_sum_abs z E]


/-! Arbitrary finite input lists. Repeated bias values are permitted. An
atom occurring in just one hypothesis has weight zero in the other. -/
def marginal {ι : Type} [Fintype ι] (p w : ι → ℝ) (x : ℝ) :=
  ∑ i, if p i = x then w i else 0

structure Input (ι : Type) [Fintype ι] where
  p : ι → ℝ
  q : ι → ℝ
  μ : ι → ℝ
  ν : ι → ℝ
  p_bounds : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4
  q_bounds : ∀ i, 1/4 ≤ q i ∧ q i ≤ 3/4
  μ_nonneg : ∀ i, 0 ≤ μ i
  ν_nonneg : ∀ i, 0 ≤ ν i
  μ_sum : ∑ i, μ i = 1
  ν_sum : ∑ i, ν i = 1
  first : ∀ x, marginal p μ x = marginal p ν x
  second : ∀ y, marginal q μ y = marginal q ν y

namespace Input
variable {ι : Type} [Fintype ι] (P : Input ι)

private theorem enumeration : ∃ (D : ℕ) (x : Row D), Function.Injective x ∧
    (∀ i, 1/4 ≤ x i ∧ x i ≤ 3/4) ∧ ∀ s, (∃ i, P.p s = x i) ∧ (∃ j, P.q s = x j) := by
  let F := univ.image P.p ∪ univ.image P.q
  have hp (s) : P.p s ∈ F := mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ _)))
  have hq (s) : P.q s ∈ F := mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ _)))
  have hne : Nonempty ι := by
    by_contra hn
    let _ := not_nonempty_iff.mp hn
    simpa using P.μ_sum
  obtain ⟨s⟩ := hne
  have hpos : 0 < F.card := card_pos.mpr ⟨_,hp s⟩
  let e : Idx (F.card-1) ≃ (↥F) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (↥F) = F.card-1+1 by
      rw [Fintype.card_coe];omega)).symm
  refine ⟨F.card-1,fun i => (e i).val,Subtype.val_injective.comp e.injective,?_,?_⟩
  · intro i
    dsimp only
    have hz : (e i).val ∈ F := (e i).property
    rcases mem_union.mp hz with hi|hi
    · obtain ⟨s,_,he⟩ := mem_image.mp hi
      rw [← he]; exact P.p_bounds s
    · obtain ⟨s,_,he⟩ := mem_image.mp hi
      rw [← he]; exact P.q_bounds s
  · intro i
    exact ⟨⟨e.symm ⟨P.p i,hp i⟩,by simp⟩,⟨e.symm ⟨P.q i,hq i⟩,by simp⟩⟩

private def push (x : Row D) (w : ι → ℝ) : Grid D := fun i j =>
  ∑ s, if P.p s = x i ∧ P.q s = x j then w s else 0

private theorem pushed {x : Row D} (hx : Function.Injective x)
    (hh : ∀ s, (∃ i, P.p s = x i) ∧ (∃ j, P.q s = x j)) (w : ι → ℝ) :
    (∀ i, ∑ j, P.push x w i j = marginal P.p w (x i)) ∧
    (∀ j, ∑ i, P.push x w i j = marginal P.q w (x j)) ∧
    ∀ f, mix x (P.push x w) f = ∑ s, w s*f (P.p s) (P.q s) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold marginal push
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    obtain ⟨j,hj⟩ := (hh s).2
    simp [hj,hx.eq_iff,ite_and]
  · intro j
    unfold marginal push
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    obtain ⟨i,hi⟩ := (hh s).1
    simp [hi,hx.eq_iff,ite_and]
  · intro f
    unfold mix push
    simp only [sum_mul]
    rw [show (∑ i, ∑ j, ∑ s, (if P.p s = x i ∧ P.q s = x j then w s else 0)*f (x i) (x j)) =
        ∑ s, ∑ i, ∑ j, (if P.p s = x i ∧ P.q s = x j then w s else 0)*f (x i) (x j) by
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun s i => ∑ j,
        (if P.p s = x i ∧ P.q s = x j then w s else 0)*f (x i) (x j))]
      exact sum_congr rfl fun _ _ => sum_comm]
    apply sum_congr rfl
    intro s _
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hh s
    simp [hi,hj,hx.eq_iff,ite_and,ite_mul]

/-- A common grid exactly preserves all tests of a bias pair, including
every path likelihood at every budget. It merges repeated coordinates. -/
theorem represent : ∃ (D : ℕ) (R : Pair D), ∀ f : ℝ → ℝ → ℝ,
    mix R.x R.μ f = ∑ s, P.μ s*f (P.p s) (P.q s) ∧
    mix R.x R.ν f = ∑ s, P.ν s*f (P.p s) (P.q s) := by
  obtain ⟨D,x,hx,hb,hh⟩ := P.enumeration
  obtain ⟨h₁,h₂,h₃⟩ := P.pushed hx hh P.μ
  obtain ⟨g₁,g₂,g₃⟩ := P.pushed hx hh P.ν
  have pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i j) : 0 ≤ P.push x w i j :=
    sum_nonneg fun s _ => by split <;> first | exact hw s | exact le_rfl
  let R : Pair D :=
    { x := x
      bounds := hb
      μ := P.push x P.μ
      ν := P.push x P.ν
      posμ := pos P.μ P.μ_nonneg
      posν := pos P.ν P.ν_nonneg
      sumμ := by simpa only [mix,mul_one,P.μ_sum] using h₃ (fun _ _ => 1)
      sumν := by simpa only [mix,mul_one,P.ν_sum] using g₃ (fun _ _ => 1)
      rows := fun i => by rw [h₁,g₁,P.first]
      cols := fun j => by rw [h₂,g₂,P.second] }
  exact ⟨D,R,fun f => ⟨h₃ f,g₃ f⟩⟩

def ad (d : Decisions n) (w : ι → ℝ) (z : Transcript n) :=
  if record d (results z) = z then ∑ i, w i*path z (P.p i) (P.q i) else 0

def fx (w : ι → ℝ) (z : Word k × Word l) := ∑ i, w i*block z (P.p i) (P.q i)

theorem observations : ∃ (D : ℕ) (R : Pair D),
    (∀ n (d : Decisions n), P.ad d P.μ = adaptivePMF R.x R.μ d ∧
      P.ad d P.ν = adaptivePMF R.x R.ν d) ∧
    (∀ k l, P.fx P.μ (k:=k) (l:=l) = fixedPMF R.x R.μ ∧
      P.fx P.ν (k:=k) (l:=l) = fixedPMF R.x R.ν) := by
  obtain ⟨D,R,hR⟩ := P.represent
  refine ⟨D,R,?_,?_⟩
  · intro n d
    constructor <;> funext z <;> simp only [ad,adaptivePMF,(hR (path z)).1,(hR (path z)).2]
  · intro k l
    exact ⟨funext fun z => (hR (block z)).1.symm,funext fun z => (hR (block z)).2.symm⟩

def ofPair (R : Pair D) : Input (Idx D × Idx D) where
  p s := R.x s.1
  q s := R.x s.2
  μ s := R.μ s.1 s.2
  ν s := R.ν s.1 s.2
  p_bounds s := R.bounds s.1
  q_bounds s := R.bounds s.2
  μ_nonneg s := R.posμ s.1 s.2
  ν_nonneg s := R.posν s.1 s.2
  μ_sum := by rw [Fintype.sum_prod_type]; exact R.sumμ
  ν_sum := by rw [Fintype.sum_prod_type]; exact R.sumν
  first := by
    intro z
    rw [marginal,marginal,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    by_cases hi : R.x i = z <;> simp [hi,R.rows]
  second := by
    intro z
    rw [marginal,marginal,Fintype.sum_prod_type,Fintype.sum_prod_type]
    rw [sum_comm, sum_comm (f:=fun i j => if R.x j = z then R.ν i j else 0)]
    apply sum_congr rfl
    intro j _
    by_cases hj : R.x j = z <;> simp [hj,R.cols]

def adaptiveTV (d : Decisions n) := TV (P.ad d P.μ) (P.ad d P.ν)

def fixedTV (k l : ℕ) := TV (P.fx P.μ (k:=k) (l:=l)) (P.fx P.ν)

def useful (n : ℕ) := ∃ k ≤ n, 0 < P.fixedTV k (n-k)

theorem ofPair_ad (R : Pair D) (d : Decisions n) :
    (ofPair R).adaptiveTV d = adaptive R d := by
  simp only [adaptiveTV,adaptive,TV,ad,ofPair,Fintype.sum_prod_type,adaptivePMF,mix]

theorem ofPair_fx (R : Pair D) (k l : ℕ) :
    (ofPair R).fixedTV k l = fixed R k l := by
  simp only [fixedTV,fixed,TV,fx,ofPair,Fintype.sum_prod_type,fixedPMF,mix]

theorem isMass {d : Decisions n} (hd : Causal d) (k l : ℕ) :
    IsMass (P.ad d P.μ) ∧ IsMass (P.ad d P.ν) ∧
    IsMass (P.fx P.μ (k:=k) (l:=l)) ∧ IsMass (P.fx P.ν (k:=k) (l:=l)) := by
  obtain ⟨D,R,ha,hf⟩ := P.observations
  rw [(ha n d).1,(ha n d).2,(hf k l).1,(hf k l).2]
  exact ⟨(adaptive_laws R hd).1,(adaptive_laws R hd).2,fixed_laws R k l⟩

/-- A statement exclusively in terms of joint input atoms, causal rules,
ordered observations and finite half-sums. -/
theorem sharpPolicies : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    (∃ (P : Input (Fin (n+1) × Fin (n+1))) (d : Decisions n), Causal d ∧ P.useful n ∧
      ∀ k ≤ n, b*(n:ℝ)^((6:ℝ)/7)*P.fixedTV k (n-k) ≤ P.adaptiveTV d) ∧
    (∀ {ι : Type} [Fintype ι] (P : Input ι), P.useful n → ∀ d : Decisions n, Causal d →
      ∃ k ≤ n, P.adaptiveTV d ≤ B*(n:ℝ)^((6:ℝ)/7)*P.fixedTV k (n-k)) := by
  obtain ⟨b,B,hb,hB,h⟩ := TranscriptModel.sharpPolicies
  refine ⟨b,B,hb,hB,?_⟩
  intro n hn
  obtain ⟨⟨R,d,hd,he,ht⟩,hu⟩ := h n hn
  constructor
  · refine ⟨ofPair R,d,hd,?_,?_⟩
    · simpa only [useful,eligible,ofPair_fx] using he
    · simpa only [ofPair_fx,ofPair_ad] using ht
  · intro ι inst P hp u hc
    obtain ⟨D,R,ha,hf⟩ := P.observations
    have hf' (k l) : P.fixedTV k l = fixed R k l := by
      rw [fixedTV,(hf k l).1,(hf k l).2]
      rfl
    have hR : eligible n R := by simpa only [useful,eligible,hf'] using hp
    obtain ⟨k,hk,e⟩ := hu D R hR u hc
    exact ⟨k,hk,by rw [adaptiveTV,(ha n u).1,(ha n u).2,hf']; exact e⟩

def fixedMax (n : ℕ) := sSup {z | ∃ k ≤ n, z = P.fixedTV k (n-k)}

def adaptiveMax (n : ℕ) :=
  sSup {z | ∃ d : Decisions n, Causal d ∧ z = P.adaptiveTV d}

/-- The support type varies over all finite index types. A common list
of input atoms is allowed to have different nonzero support in the two laws. -/
def C (n : ℕ) :=
  sSup {z : ℝ | ∃ (ι : Type) (_ : Fintype ι) (P : Input ι), 0 < P.fixedMax n ∧
    z = P.adaptiveMax n / P.fixedMax n}

theorem C_eq (n : ℕ) : C n = Gap.C n := by
  rw [← TranscriptModel.C_eq]
  unfold C TranscriptModel.C
  congr 1
  ext z
  constructor
  · rintro ⟨ι,inst,P,hp,he⟩
    obtain ⟨D,R,ha,hf⟩ := P.observations
    have hf' (k l) : P.fixedTV k l = fixed R k l := by
      rw [fixedTV,(hf k l).1,(hf k l).2]
      rfl
    have ha' (d : Decisions n) : P.adaptiveTV d = adaptive R d := by
      rw [adaptiveTV,(ha n d).1,(ha n d).2]
      rfl
    exact ⟨D,R,by simpa only [fixedMax,TranscriptModel.fixedMax,hf'] using hp,
      by simpa only [fixedMax,TranscriptModel.fixedMax,adaptiveMax,
        TranscriptModel.adaptiveMax,hf',ha'] using he⟩
  · rintro ⟨D,R,hp,he⟩
    refine ⟨Idx D × Idx D,inferInstance,ofPair R,?_,?_⟩
    · simpa only [fixedMax,TranscriptModel.fixedMax,ofPair_fx] using hp
    · simpa only [fixedMax,TranscriptModel.fixedMax,adaptiveMax,
        TranscriptModel.adaptiveMax,ofPair_fx,ofPair_ad] using he

theorem sharp : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    b * (n:ℝ)^((6:ℝ)/7) ≤ C n ∧ C n ≤ B * (n:ℝ)^((6:ℝ)/7) := by
  simpa only [C_eq] using Gap.sharp

end Input

end TranscriptModel

