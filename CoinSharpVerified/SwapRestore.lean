import BandRestore
import MatchedRoot

/-!
Second-branch symmetry for the centered torus. The exchange of w,z
is followed by subtracting π/2 from both angles. Its physical dual
keeps the first count and complements the second. Translations by
integer multiples of π preserve the centered characters.
-/
noncomputable section
namespace SwapRestore
open Reconstruction RadialIntegral Localization MeasureTheory Finset Real

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {m n j J : ℕ} {t l μ H a b : ℝ}

/-- Pullbacks preserving volume and intertwining centered characters. -/
structure Transport (φ : Torus → Torus) (P : Point → Point) : Prop where
  mp : MeasurePreserving φ volume volume
  chars : ∀ s q, character centered (φ s) (P q) = character centered s q

def exchange : Torus → Torus :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) (Equiv.swap 1 2)).symm

def swap (s : Torus) : Torus := exchange s + Centered.angle 0 (-(π/2)) (-(π/2))

def dual (q : Point) : Point := (q.1,q.2.1,-q.2.2-q.1)

theorem dual_X (q : Point) : Centered.X (dual q) = Centered.Y q := by
  simp [Centered.X,Centered.Y,dual]
  ring

theorem dual_Y (q : Point) : Centered.Y (dual q) = Centered.X q := by
  simp [Centered.X,Centered.Y,dual]
  ring

theorem dual_d (q : Point) : Centered.d (dual q) = Centered.d q := rfl

theorem exchange_angle (T w z : ℝ) :
    exchange (Centered.angle T w z) = Centered.angle T z w := by
  funext i
  fin_cases i <;> rfl

theorem add_angle (T w z U x y : ℝ) :
    Centered.angle T w z + Centered.angle U x y = Centered.angle (T+U) (w+x) (z+y) := by
  funext i
  fin_cases i <;> simp [Centered.angle,turns,add_div]

theorem swap_angle (T w z : ℝ) :
    swap (Centered.angle T w z) = Centered.angle T (z-π/2) (w-π/2) := by
  rw [swap,exchange_angle,add_angle,add_zero,sub_eq_add_neg,sub_eq_add_neg]

theorem angle_onto (s : Torus) : ∃ T w z, Centered.angle T w z = s :=
  ⟨radians s 0,radians s 1,radians s 2,radian_radians s⟩

theorem expi_period (x : ℝ) (k : ℤ) :
    Rotation.expi (x+(k:ℝ)*(2*π)) = Rotation.expi x := by
  rw [← Rotation.expi_add]
  have h : Rotation.expi ((k:ℝ)*(2*π)) = 1 := by
    unfold Rotation.expi
    rw [← Complex.exp_int_mul_two_pi_mul_I k]
    congr 1
    push_cast
    ring
  rw [h,mul_one]

theorem swap_character (s : Torus) (q : Point) :
    character centered (swap s) (dual q) = character centered s q := by
  obtain ⟨T,w,z,rfl⟩ := angle_onto s
  rw [swap_angle,Centered.character_eq,Centered.character_eq,dual_X,dual_Y,dual_d,
    Centered.parity,Centered.parity,Rotation.expi_add,Rotation.expi_add]
  have h := expi_period (((q.2.1:ℝ)+q.2.2)*π + (2*T*Centered.d q+Centered.X q*w+Centered.Y q*z))
    (-(q.2.1+q.2.2))
  refine Eq.trans ?_ h
  congr 1
  simp [dual,Centered.X,Centered.Y]
  ring

theorem swap_transport : Transport swap dual := by
  have hp : MeasurePreserving exchange volume volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
      (Equiv.swap 1 2)).symm
  exact ⟨(measurePreserving_add_right volume _).comp hp, swap_character⟩

theorem swap_symbol (a b : ℝ) (s : Torus) :
    symbol (character centered (swap s)) (weights a (1-b)) =
      symbol (character centered s) (weights a b) := by
  obtain ⟨T,w,z,rfl⟩ := angle_onto s
  rw [swap_angle,Centered.symbol_eq,Centered.symbol_eq,MatchedRoot.swapPulled]

/-- Shifts by integer multiples of π allow other representatives of
    either graph. They include the longitudinal half-turn as well. -/
def shift (i j k : ℤ) (s : Torus) := s + Centered.angle (i*π) (j*π) (k*π)

theorem shift_angle (i j k : ℤ) (T w z : ℝ) :
    shift i j k (Centered.angle T w z) =
      Centered.angle (T+i*π) (w+j*π) (z+k*π) := add_angle _ _ _ _ _ _

theorem shift_character (i j k : ℤ) (s : Torus) (q : Point) :
    character centered (shift i j k s) q = character centered s q := by
  obtain ⟨T,w,z,rfl⟩ := angle_onto s
  rw [shift_angle,Centered.character_eq,Centered.character_eq]
  congr 1
  refine Eq.trans ?_ (expi_period _ (i*q.1 + j*(q.2.1-q.2.2-q.1)+k*(q.2.1+q.2.2)))
  congr 1
  unfold Centered.X Centered.Y Centered.d
  push_cast
  ring

theorem shift_transport (i j k : ℤ) : Transport (shift i j k) id :=
  ⟨measurePreserving_add_right volume _,shift_character i j k⟩

theorem shift_symbol (i j k : ℤ) (a b : ℝ) (s : Torus) :
    symbol (character centered (shift i j k s)) (weights a b) =
      symbol (character centered s) (weights a b) := by
  rw [show character centered (shift i j k s) = character centered s from
    funext (shift_character i j k s)]

variable {φ ψ : Torus → Torus} {P Q : Point → Point}

theorem Transport.comp (h : Transport φ P) (g : Transport ψ Q) :
    Transport (φ ∘ ψ) (P ∘ Q) := by
  refine ⟨h.mp.comp g.mp,fun s q => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,h.chars,g.chars]

/-- Exact equality, including the parity phase at each displacement. -/
theorem Transport.kernel (h : Transport φ P) {M : Torus → ℂ} (hM : Integrable M)
    (q : Point) :
    Reconstruction.kernel centered (M ∘ φ) q = Reconstruction.kernel centered M (P q) := by
  let F : Torus → ℂ := fun s => M s * character centered s (P q)
  have hm : AEStronglyMeasurable F (Measure.map φ volume) := by
    rw [h.mp.map_eq]
    exact hM.aestronglyMeasurable.mul (continuous_character _ _).aestronglyMeasurable
  have hi := (integral_map h.mp.measurable.aemeasurable hm).symm
  rw [h.mp.map_eq] at hi
  simp only [F,h.chars] at hi
  exact hi

theorem Transport.mult_norm (h : Transport φ P) (hv : Annuli.Valid t l μ H j)
    (g : Bool) (q : Point) :
    ‖Reconstruction.kernel centered (mult t l μ H j g ∘ φ) q‖ =
      ((2*π)^3)⁻¹ * ‖Annuli.K t l μ H (Centered.X (P q))
        (Centered.Y (P q)) (Centered.d (P q)) j g‖ := by
  rw [h.kernel (mult_integrable hv g),RadialIntegral.mult_norm hv]

def swappedBand (t l μ H a b : ℝ) (J : ℕ) :=
  band t l μ H a (1-b) J ∘ swap

theorem swappedBand_angle (t l μ H a b : ℝ) (J : ℕ) (T w z : ℝ) :
    swappedBand t l μ H a b J (Centered.angle T w z) =
      band t l μ H a (1-b) J (Centered.angle T (z-π/2) (w-π/2)) := by
  rw [swappedBand,Function.comp_apply,swap_angle]

theorem swapped_integrable (h : Annuli.Valid t l μ H J) (a b : ℝ) :
    Integrable (swappedBand t l μ H a b J) :=
  swap_transport.mp.integrable_comp_of_integrable (band_integrable h a (1-b))

theorem swapped_norm (h : Annuli.Valid t l μ H j) (g : Bool) (q : Point) :
    ‖Reconstruction.kernel centered (mult t l μ H j g ∘ swap) q‖ =
      ((2*π)^3)⁻¹ *
        ‖Annuli.K t l μ H (Centered.Y q) (Centered.X q) (Centered.d q) j g‖ := by
  rw [swap_transport.mult_norm h,dual_X,dual_Y,dual_d]

variable {a' b' : ℝ}

theorem Transport.split (h : Transport φ P) (hv : Annuli.Valid t l μ H J)
    (a' b' : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (band t l μ H a' b' J ∘ φ) s f x =
      ∑ j ∈ range (J+1),
        (restore centered (term t l μ H a' b' j false ∘ φ) s f x -
         restore centered (term t l μ H a' b' j true ∘ φ) s f x) := by
  have hi (j : ℕ) (hj : j ∈ range (J+1)) (g : Bool) :=
    BandRestore.integrable_weighted (h.mp.integrable_comp_of_integrable
      (term_integrable (hv.sub (Nat.le_of_lt_succ (mem_range.mp hj))) g a' b')) s f x
  unfold restore band
  simp only [Function.comp_apply,sum_mul,sub_mul]
  rw [integral_finsetSum]
  · exact sum_congr rfl (fun j hj => integral_sub (hi j hj false) (hi j hj true))
  · exact fun j hj => (hi j hj false).sub (hi j hj true)

/-- Frozen deletion powers always stay in the original physical variables.
    Only the character paired with the transverse multiplier changes. -/
theorem Transport.convolve (h : Transport φ P) (hv : Annuli.Valid t l μ H j)
    (he : ∀ s, symbol (character centered (φ s)) (weights a' b') =
       symbol (character centered s) (weights a b))
    (hm : 0 < m) (hn : 5 ≤ n) (g : Bool) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (term t l μ H a' b' j g ∘ φ) (output s m n)
      (fun y => mask m n s y * f y) x =
      ∑ y ∈ output s m n,
        (H:ℂ)^Annuli.m j g *
          ↑(power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y) *
          Reconstruction.kernel centered (mult t l μ H j g) (P (x-y)) := by
  have hi := mult_integrable hv g
  have hu : restore centered (term t l μ H a' b' j g ∘ φ) (output s m n)
      (fun y => mask m n s y * f y) x =
      (H:ℂ)^Annuli.m j g * restore centered (mult t l μ H j g ∘ φ) (output s m n)
        (power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z)) x := by
    rw [← move_power centered _ s f (weights a b) hm ((BandRestore.order_le j g).trans hn)]
    unfold restore term
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    simp only [Function.comp_apply,he,mul_pow]
    ring
  rw [hu,convolution centered _ _ _ (h.mp.integrable_comp_of_integrable hi),mul_sum]
  apply sum_congr rfl
  intro y _
  rw [h.kernel hi]
  ring

theorem Transport.term_bound (h : Transport φ P) (hv : Annuli.Valid t l μ H j)
    (he : ∀ s, symbol (character centered (φ s)) (weights a' b') =
       symbol (character centered s) (weights a b))
    (hm : 0 < m) (hn : 5 ≤ n) (g : Bool) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (term t l μ H a' b' j g ∘ φ) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.X (P (x-y))) (Centered.Y (P (x-y)))
            (Centered.d (P (x-y))) j g‖ := by
  rw [h.convolve hv he hm hn]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y _
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hv.hH.le,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (BandRestore.mult_le hv g (P (x-y)))
    (mul_nonneg (pow_nonneg hv.hH.le _) (abs_nonneg _))

theorem Transport.bound (h : Transport φ P) (hv : Annuli.Valid t l μ H J)
    (he : ∀ s, symbol (character centered (φ s)) (weights a' b') =
       symbol (character centered s) (weights a b))
    (hm : 0 < m) (hn : 5 ≤ n) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (band t l μ H a' b' J ∘ φ) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n, ∑ j ∈ range (J+1), ∑ g : Bool,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.X (P (x-y))) (Centered.Y (P (x-y)))
            (Centered.d (P (x-y))) j g‖ := by
  rw [h.split hv,sum_comm (s := output s m n)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  have hvj := hv.sub (Nat.le_of_lt_succ (mem_range.mp hj))
  apply (norm_sub_le _ _).trans
  simp only [Fintype.sum_bool,sum_add_distrib]
  rw [add_comm]
  exact add_le_add (h.term_bound hvj he hm hn true s f x) (h.term_bound hvj he hm hn false s f x)

/-- Second-branch restoration with unmodified rates a,b and the two
    spatial frequencies exchanged. -/
theorem bound (h : Annuli.Valid t l μ H J) (hm : 0 < m) (hn : 5 ≤ n)
    (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (swappedBand t l μ H a b J) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n, ∑ j ∈ range (J+1), ∑ g : Bool,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.Y (x-y)) (Centered.X (x-y)) (Centered.d (x-y)) j g‖ := by
  simpa only [dual_X,dual_Y,dual_d,swappedBand] using
    swap_transport.bound h (swap_symbol a b) hm hn s f x

theorem translated (i u v : ℤ) (h : Annuli.Valid t l μ H J) (hm : 0 < m) (hn : 5 ≤ n)
    (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (band t l μ H a b J ∘ shift i u v) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n, ∑ j ∈ range (J+1), ∑ g : Bool,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.X (x-y)) (Centered.Y (x-y)) (Centered.d (x-y)) j g‖ :=
  (shift_transport i u v).bound h (shift_symbol i u v a b) hm hn s f x

theorem swapped_translated (i u v : ℤ) (h : Annuli.Valid t l μ H J) (hm : 0 < m)
    (hn : 5 ≤ n) (a b : ℝ) (s : Finset Point) (f : Arr) (x : Point) :
    ‖restore centered (swappedBand t l μ H a b J ∘ shift i u v) (output s m n)
      (fun y => mask m n s y * f y) x‖ ≤
      ∑ y ∈ output s m n, ∑ j ∈ range (J+1), ∑ g : Bool,
        H^Annuli.m j g *
          |power (weights a b) (Annuli.m j g) (fun z => mask m n s z * f z) y| *
          ‖Annuli.K t l μ H (Centered.Y (x-y)) (Centered.X (x-y)) (Centered.d (x-y)) j g‖ := by
  have he (s : Torus) : symbol (character centered ((swap ∘ shift i u v) s)) (weights a (1-b)) =
       symbol (character centered s) (weights a b) := by
    rw [Function.comp_apply,swap_symbol,shift_symbol]
  simpa only [Function.comp_apply,id_eq,dual_X,dual_Y,dual_d,swappedBand,Function.comp_assoc] using
    (swap_transport.comp (shift_transport i u v)).bound h he hm hn s f x

/-- Pointwise cutoff formula, with complemented rates expressed directly
    in terms of the first-branch geometry. -/
theorem telescope (h : Annuli.Valid t l μ H J)
    (hd : 1-a-b = CriticalGeometry.D μ l) (he : b-a = CriticalGeometry.E μ l)
    (s : Torus) :
    swappedBand t l μ H a b J s = ↑(SectorGate.cut t (theta t (swap s)) *
      SmoothPartition.disk (U t l H (swap s)/Annuli.r J) (V t μ H (swap s)/Annuli.r J)) := by
  have hd' : 1-a-(1-b) = CriticalGeometry.D l μ := by
    rw [show 1-a-(1-b) = b-a by ring,he,CriticalGeometry.E,CriticalGeometry.D,mul_comm (μ^2)]
  have he' : (1-b)-a = CriticalGeometry.E l μ := by
    rw [show 1-b-a = 1-a-b by ring,hd,CriticalGeometry.D,CriticalGeometry.E,mul_comm (μ^2)]
  exact RadialIntegral.telescope h hd' he' (swap s)

theorem swapped_le (h : Annuli.Valid t l μ H J)
    (hd : 1-a-b = CriticalGeometry.D μ l) (he : b-a = CriticalGeometry.E μ l)
    (s : Torus) :
    ‖swappedBand t l μ H a b J s‖ ≤ SectorGate.cut t (theta t (swap s)) := by
  have ha := (SectorGate.cut_bounds t (theta t (swap s))).1
  obtain ⟨hl,hr⟩ := SmoothPartition.disk_bounds (U t l H (swap s)/Annuli.r J)
    (V t μ H (swap s)/Annuli.r J)
  rw [telescope h hd he,Complex.norm_of_nonneg (mul_nonneg ha hl)]
  exact mul_le_of_le_one_right ha hr

/-- Integer half-turns preserve even the complex reconstruction value,
    for any integrable multiplier and any finite source array. -/
theorem restore_shift (i u v : ℤ) {M : Torus → ℂ} (hM : Integrable M)
    (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (M ∘ shift i u v) s f x = restore centered M s f x := by
  have h := shift_transport i u v
  rw [convolution _ _ _ _ (h.mp.integrable_comp_of_integrable hM),convolution _ _ _ _ hM]
  exact sum_congr rfl fun y _ => by rw [h.kernel hM,id_eq]

/-- A full half-turn orbit in the transverse torus. -/
def four (M : Torus → ℂ) (s : Torus) : ℂ :=
  ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, M (shift 0 u v s)

theorem four_integrable {M : Torus → ℂ} (hM : Integrable M) : Integrable (four M) := by
  unfold four
  apply integrable_finsetSum
  intro u _
  apply integrable_finsetSum
  intro v _
  exact (shift_transport 0 u v).mp.integrable_comp_of_integrable hM

theorem four_restore {M : Torus → ℂ} (hM : Integrable M) (s : Finset Point)
    (f : Arr) (x : Point) :
    restore centered (four M) s f x = 4 * restore centered M s f x := by
  have hi (u v : ℕ) :=
    BandRestore.integrable_weighted
      ((shift_transport 0 u v).mp.integrable_comp_of_integrable hM) s f x
  calc
    _ = ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2,
        restore centered (M ∘ shift 0 u v) s f x := by
      unfold restore four
      simp only [Finset.sum_mul,Function.comp_apply]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun u _ => integral_finsetSum _ fun v _ => hi u v
      · exact fun u _ => integrable_finsetSum _ fun v _ => hi u v
    _ = _ := by
      simp only [restore_shift _ _ _ hM,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      norm_num
      ring

end SwapRestore
