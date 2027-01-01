import SwapRestore

/-! Exact symmetries for the centered pullback. The four quarter-turns
and four transverse half-turns preserve the character. Reflection conjugates
the character, including its real parity factor. -/
noncomputable section
namespace Sectors
open Reconstruction RadialIntegral Localization MeasureTheory Finset Real SwapRestore
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- Translate T,w,z together by any integral number of quarter-turns. -/
def quarter (i : ℤ) (t : Torus) : Torus :=
  t + Centered.angle (i*(π/2)) (i*(π/2)) (i*(π/2))

theorem quarter_angle (i : ℤ) (T w z : ℝ) :
    quarter i (Centered.angle T w z) =
      Centered.angle (T+i*(π/2)) (w+i*(π/2)) (z+i*(π/2)) :=
  add_angle _ _ _ _ _ _

theorem quarter_character (i : ℤ) (s : Torus) (q : Point) :
    character centered (quarter i s) q = character centered s q := by
  obtain ⟨T,w,z,rfl⟩ := angle_onto s
  rw [quarter_angle,Centered.character_eq,Centered.character_eq]
  apply congrArg (Centered.parity q * ·)
  refine Eq.trans ?_ (expi_period _ (i*q.2.1))
  apply congrArg Rotation.expi
  unfold Centered.X Centered.Y Centered.d
  push_cast
  ring

theorem quarter_transport (i : ℤ) : Transport (quarter i) id :=
  ⟨measurePreserving_add_right volume _,quarter_character i⟩

theorem quarter_symbol (i : ℤ) (w : Dir → ℝ) (s : Torus) :
    symbol (character centered (quarter i s)) w = symbol (character centered s) w := by
  rw [show character centered (quarter i s) = character centered s from
    funext (quarter_character i s)]

theorem neg_angle (T w z : ℝ) :
    -(Centered.angle T w z) = Centered.angle (-T) (-w) (-z) := by
  funext i
  fin_cases i <;> simp [Centered.angle,turns,neg_div]

theorem neg_character (s : Torus) (q : Point) :
    character centered (-s) q = conj (character centered s q) := by
  obtain ⟨T,w,z,rfl⟩ := angle_onto s
  rw [neg_angle,Centered.character_eq,Centered.character_eq,Centered.parity_eq,
    map_mul,map_zpow₀,map_neg,map_one,
    show 2*(-T)*Centered.d q+Centered.X q*(-w)+Centered.Y q*(-z) =
      -(2*T*Centered.d q+Centered.X q*w+Centered.Y q*z) by ring]
  apply congrArg (((-1:ℂ)^(q.2.1+q.2.2)) * ·)
  rw [Rotation.trig,Rotation.trig,cos_neg,sin_neg,Complex.ofReal_neg,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

theorem neg_symbol (w : Dir → ℝ) (s : Torus) :
    symbol (character centered (-s)) w = conj (symbol (character centered s) w) := by
  simp only [symbol,map_sum,map_mul,Complex.conj_ofReal,neg_character]

theorem neg_symbol_norm (w : Dir → ℝ) (s : Torus) :
    ‖symbol (character centered (-s)) w‖ = ‖symbol (character centered s) w‖ := by
  rw [neg_symbol,Complex.norm_conj]

/-- All transverse representatives at each of the four centers. The two
orientations use the same shifted torus point and its additive inverse. -/
def extend (M : Torus → ℂ) (t : Torus) : ℂ :=
  ∑ i ∈ range 4, (four M (quarter (-(i:ℤ)) t) + four M (-(quarter (-(i:ℤ)) t)))

def IsReal (M : Torus → ℂ) : Prop := ∀ s, conj (M s) = M s

variable {M : Torus → ℂ}

/-- Realness is pointwise and does not require an even multiplier. -/
theorem IsReal.four (hr : IsReal M) : IsReal (SwapRestore.four M) := by
  intro t
  simp only [SwapRestore.four,map_sum,hr _]

theorem IsReal.extend (hr : IsReal M) : IsReal (Sectors.extend M) := by
  intro t
  simp only [Sectors.extend,map_sum,map_add,hr.four _]

theorem IsReal.comp (hr : IsReal M) (φ : Torus → Torus) : IsReal (M ∘ φ) :=
  fun t => hr (φ t)

theorem neg_mp : MeasurePreserving (fun t : Torus => -t) volume volume :=
  ⟨measurable_neg,Measure.map_neg_eq_self _⟩

theorem neg_transform (s : Finset Point) (f : Arr) (t : Torus) :
    transform (character centered (-t)) s f = conj (transform (character centered t) s f) := by
  simp only [transform,map_sum,map_mul,Complex.conj_ofReal,neg_character]

theorem restore_neg (hr : IsReal M) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (fun t => M (-t)) s f x = conj (restore centered M s f x) := by
  unfold restore
  rw [← integral_neg_eq_self (fun t : Torus => M (-t) *
    (character centered t x * transform (character centered t) s f)) volume,← integral_conj]
  simp only [neg_neg,neg_character,neg_transform,map_mul,hr _]

theorem restore_quarter (i : ℤ) (M : Torus → ℂ) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (M ∘ quarter i) s f x = restore centered M s f x := by
  have he := integral_add_right_eq_self (μ:=volume)
    (fun t : Torus => M t * (character centered t x * transform (character centered t) s f))
    (Centered.angle (i*(π/2)) (i*(π/2)) (i*(π/2)))
  have hc (t) : character centered (quarter i t) = character centered t :=
    funext (quarter_character i t)
  change (∫ t, M (quarter i t) * (character centered (quarter i t) x *
    transform (character centered (quarter i t)) s f)) = _ at he
  simp_rw [hc] at he
  exact he

theorem restore_neg_quarter (i : ℤ) (hr : IsReal M) (s : Finset Point)
    (f : Arr) (x : Point) :
    restore centered (fun t => M (-(quarter i t))) s f x =
      conj (restore centered M s f x) :=
  (restore_quarter i (fun t => M (-t)) s f x).trans (restore_neg hr s f x)

def pair (M : Torus → ℂ) (t : Torus) := four M t + four M (-t)

theorem pair_integrable (hM : Integrable M) : Integrable (pair M) := by
  have hi := four_integrable hM
  exact hi.add hi.comp_neg

theorem extend_integrable (hM : Integrable M) : Integrable (extend M) := by
  refine integrable_finsetSum (range 4) (f:=fun i => pair M ∘ quarter (-(i:ℤ))) ?_
  exact fun i _ => (quarter_transport (-(i:ℤ))).mp.integrable_comp_of_integrable
    (pair_integrable hM)

theorem pair_restore (hM : Integrable M) (hr : IsReal M) (s : Finset Point)
    (f : Arr) (x : Point) :
    restore centered (pair M) s f x =
      4 * (restore centered M s f x + conj (restore centered M s f x)) := by
  have hi := four_integrable hM
  calc
    _ = restore centered (four M) s f x +
        restore centered (fun t => four M (-t)) s f x := by
      unfold restore pair
      simp only [add_mul]
      exact integral_add (BandRestore.integrable_weighted hi s f x)
        (BandRestore.integrable_weighted hi.comp_neg s f x)
    _ = _ := by
      rw [restore_neg hr.four,four_restore hM,map_mul,map_ofNat,mul_add]

/-- The reconstruction is 32 times the real part of the original one.
The multiplier itself is the sum, with no averaging. -/
theorem extend_restore (hM : Integrable M) (hr : IsReal M) (s : Finset Point)
    (f : Arr) (x : Point) :
    restore centered (extend M) s f x =
      16 * (restore centered M s f x + conj (restore centered M s f x)) := by
  have hi (i : ℕ) := BandRestore.integrable_weighted
    ((quarter_transport (-(i:ℤ))).mp.integrable_comp_of_integrable (pair_integrable hM)) s f x
  calc
    _ = ∑ i ∈ range 4, restore centered (pair M ∘ quarter (-(i:ℤ))) s f x := by
      unfold restore extend
      simp only [sum_mul]
      exact integral_finsetSum (range 4) (fun i _ => hi i)
    _ = _ := by
      simp only [restore_quarter,pair_restore hM hr,sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring

theorem extend_restore_re (hM : Integrable M) (hr : IsReal M) (s : Finset Point)
    (f : Arr) (x : Point) :
    restore centered (extend M) s f x =
      ((32*(restore centered M s f x).re:ℝ):ℂ) := by
  rw [extend_restore hM hr,Complex.add_conj]
  push_cast
  ring

theorem bound (hM : Integrable M) (hr : IsReal M) (s : Finset Point)
    (f : Arr) (x : Point) :
    ‖restore centered (extend M) s f x‖ ≤ 32 * ‖restore centered M s f x‖ := by
  rw [extend_restore_re hM hr,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 32)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)

variable {t l μ H a b : ℝ} {J : ℕ}

theorem real_band (h : Annuli.Valid t l μ H J)
    (hd : 1-a-b = CriticalGeometry.D l μ) (he : b-a = CriticalGeometry.E l μ) :
    IsReal (band t l μ H a b J) := by
  intro s
  rw [RadialIntegral.telescope h hd he,Complex.conj_ofReal]

theorem real_swappedBand (h : Annuli.Valid t l μ H J)
    (hd : 1-a-b = CriticalGeometry.D μ l) (he : b-a = CriticalGeometry.E μ l) :
    IsReal (swappedBand t l μ H a b J) := by
  intro s
  rw [SwapRestore.telescope h hd he,Complex.conj_ofReal]

theorem real_swappedBand_of_complement (h : Annuli.Valid t l μ H J)
    (hd : 1-a-(1-b) = CriticalGeometry.D l μ) (he : 1-b-a = CriticalGeometry.E l μ) :
    IsReal (swappedBand t l μ H a b J) :=
  (real_band h hd he).comp swap

/-- A separate pointwise bound for the small-symbol reconstruction test. -/
theorem pointwise {B : ℝ} (hb : ∀ t, ‖M t‖ ≤ B) (s : Torus) :
    ‖extend M s‖ ≤ 32*B := by
  have h₄ (t : Torus) : ‖four M t‖ ≤ 4*B := by
    unfold four
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _i ∈ range 2, ∑ _j ∈ range 2, B)
    · apply sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => hb _)
    · simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
      exact le_of_eq (by ring)
  unfold extend
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _i ∈ range 4, (4*B+4*B))
  · exact sum_le_sum fun _ _ => (norm_add_le _ _).trans (add_le_add (h₄ _) (h₄ _))
  · simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

/-- Every term of the 32-term orbit has the same reconstruction norm,
including arbitrary transverse representatives. -/
theorem restore_orbit (i j k : ℤ) (reversed : Bool) (hM : Integrable M)
    (hr : IsReal M) (s : Finset Point) (f : Arr) (x : Point) :
    restore centered (fun t => M (shift 0 j k
      (if reversed then -(quarter i t) else quarter i t))) s f x =
    if reversed then conj (restore centered M s f x) else restore centered M s f x := by
  cases reversed with
  | false =>
    exact (restore_quarter i (M ∘ shift 0 j k) s f x).trans (restore_shift 0 j k hM s f x)
  | true =>
    exact (restore_neg_quarter i (hr.comp (shift 0 j k)) s f x).trans
      (congrArg conj (restore_shift 0 j k hM s f x))

end Sectors

