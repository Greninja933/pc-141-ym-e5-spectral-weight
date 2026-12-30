import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open MeasureTheory Set
noncomputable section
namespace YME5

/-!
# Two noisy readings of a positive transfer law

The first coordinate runs from zero to M. The comparator has support in [0,1].
The alternative has a measured fraction p in [b,M], where 1 < b ≤ M.
Errors e and d are the allowed differences of the two laws' readings.
-/

structure Curve (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x
  cont : ContinuousOn f (Ici 0)
  cvx : ConvexOn ℝ (Ici 0) f

variable {f : ℝ → ℝ} {b M e d p t : ℝ}

theorem Curve.below (hf : Curve f) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ t := by
  have h := hf.cvx.2 (show (1:ℝ) ∈ Ici 0 by simp) (show (0:ℝ) ∈ Ici 0 by simp)
    ht.1 (sub_nonneg.mpr ht.2) (show t + (1-t) = 1 by ring)
  simpa [smul_eq_mul, hf.one, hf.zero] using h

theorem Curve.above (hf : Curve f) (ht : 1 ≤ t) : t ≤ f t := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, hf.one]
  have hs := hf.cvx.slope_mono_adjacent (show (0:ℝ) ∈ Ici 0 by simp)
    (show t ∈ Ici 0 from zero_le_one.trans ht) zero_lt_one h
  rw [hf.one, hf.zero, sub_zero, div_one] at hs
  linarith [(le_div_iff₀ (by linarith : 0 < t - 1)).mp hs]

theorem Curve.tail (hf : Curve f) (hb : 1 < b) (ht : b ≤ t) :
    f b - b ≤ f t - t := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [h]
  have hs := hf.cvx.slope_mono_adjacent (show (0:ℝ) ∈ Ici 0 by simp)
    (show t ∈ Ici 0 by exact le_trans (by linarith) ht)
    (show 0 < b by linarith) h
  rw [hf.zero, sub_zero, sub_zero] at hs
  have h1 : 1 ≤ f b / b := (one_le_div (by linarith : 0 < b)).mpr (hf.above hb.le)
  linarith [(le_div_iff₀ (sub_pos.mpr h)).mp (h1.trans hs)]

/-- Probability laws, with the integrability conditions on the actual readings. -/
structure Law (f : ℝ → ℝ) (M : ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  bounds : ∀ᵐ x ∂μ, x ∈ Icc 0 M
  first : Integrable (fun x => x) μ
  second : Integrable f μ

/-- Exact mass p, with no restriction on how many atoms either measure may have. -/
def Hidden (f : ℝ → ℝ) (M b e d p : ℝ) : Prop :=
  ∃ μ ν : Measure ℝ, Law f M μ ∧ Law f 1 ν ∧ μ.real (Ici b) = p ∧
    |(∫ x, x ∂μ) - (∫ x, x ∂ν)| ≤ e ∧
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ d

/-- A single residual coordinate t and scalar inequalities. -/
def Test (f : ℝ → ℝ) (b e d p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ p*b ≤ 1+e ∧
  ∃ t ∈ Icc (0 : ℝ) 1, p*f b + (1-p)*f t ≤ 1+d ∧
    p*(f b-b) ≤ e+d + (1-p)*(t-f t)

theorem power_curve {r : ℝ} (hr : 1 ≤ r) : Curve (fun x => x ^ r) where
  zero := Real.zero_rpow (by linarith)
  one := Real.one_rpow r
  pos _ h := Real.rpow_nonneg h _
  cont := (Real.continuous_rpow_const (by linarith : 0 ≤ r)).continuousOn
  cvx := convexOn_rpow hr

/-- Independent absolute error bars centered at a common reading. -/
theorem common_reading {u v a : ℝ} :
    (∃ y : ℝ, |u-y| ≤ a ∧ |v-y| ≤ a) ↔ |u-v| ≤ 2*a := by
  simp only [abs_le]
  constructor
  · rintro ⟨y, ⟨h1,h2⟩, h3,h4⟩
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    exact ⟨(u+v)/2, ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩


/-- Replace the part below b by a single test coordinate. When its mean
exceeds one, convexity allows us to discard it in both inequalities. -/
theorem residual (hf : Curve f) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x => x) μ) (hj : Integrable f μ) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      μ.real univ * f t ≤ ∫ x, f x ∂μ ∧
      μ.real univ * (f t-t) ≤ (∫ x, f x ∂μ) - ∫ x, x ∂μ := by
  by_cases h0 : μ = 0
  · subst μ
    exact ⟨0, by simp, by simp [hf.zero], by simp [hf.zero]⟩
  let _ : NeZero μ := ⟨h0⟩
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr h0)
    (measure_ne_top _ _)
  let t := (μ.real univ)⁻¹ * ∫ x, x ∂μ
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hm.le) (integral_nonneg_of_ae hs)
  have ht' : μ.real univ * t = ∫ x, x ∂μ := mul_inv_cancel_left₀ hm.ne' _
  have hjensen := hf.cvx.map_average_le hf.cont isClosed_Ici
    (f := fun x : ℝ => x) hs hi hj
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul] at hjensen
  have hj' : μ.real univ * f t ≤ ∫ x, f x ∂μ := by
    have h := mul_le_mul_of_nonneg_left hjensen hm.le
    rwa [mul_inv_cancel_left₀ hm.ne'] at h
  rcases le_total t 1 with h | h
  · exact ⟨t, ⟨ht,h⟩, hj', by rw [mul_sub, ht']; linarith⟩
  · have hle := mul_le_mul_of_nonneg_left (hf.above h) hm.le
    refine ⟨0, by simp, ?_, ?_⟩
    · rw [hf.zero, mul_zero]
      exact (mul_nonneg hm.le (hf.pos _ ht)).trans hj'
    · rw [hf.zero, sub_zero, mul_zero]
      linarith

/-- Retain the comparator's moments to detect strictness at a putative optimum. -/
theorem balance {μ ν : Measure ℝ} (hf : Curve f) (hb : 1 < b)
    (hμ : Law f M μ) (_hν : Law f 1 ν) (hmass : μ.real (Ici b) = p)
    (hx : |(∫ x, x ∂μ) - (∫ x, x ∂ν)| ≤ e)
    (hy : |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ d) :
    0 ≤ p ∧ p ≤ 1 ∧ p*b ≤ (∫ x, x ∂ν)+e ∧
    ∃ t ∈ Icc (0 : ℝ) 1, p*f b+(1-p)*f t ≤ (∫ x, f x ∂ν)+d ∧
      p*(f b-b) ≤ e+d+(1-p)*(t-f t)+((∫ x, f x ∂ν)-(∫ x, x ∂ν)) := by
  subst p
  let _ := hμ.prob
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  have hy2 := (abs_le.mp hy).2
  have hx' := integral_add_compl measurableSet_Ici hμ.first (s := Ici b)
  have hy' := integral_add_compl measurableSet_Ici hμ.second (s := Ici b)
  have hr : ∀ᵐ x ∂μ.restrict (Ici b)ᶜ, 0 ≤ x :=
    ae_restrict_of_ae (hμ.bounds.mono fun _ hi => hi.1)
  obtain ⟨t,ht,h1,h2⟩ := residual hf _ hr hμ.first.integrableOn hμ.second.integrableOn
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    measureReal_compl measurableSet_Ici, probReal_univ] at h1 h2
  have hc : 0 ≤ ∫ x in (Ici b)ᶜ, x ∂μ := integral_nonneg_of_ae hr
  have hm : ∀ᵐ x ∂μ.restrict (Ici b), b ≤ x := ae_restrict_mem measurableSet_Ici
  have hl := integral_mono_ae (integrable_const b) hμ.first.integrableOn hm
  have hu := integral_mono_ae (integrable_const (f b-b))
    (hμ.second.integrableOn.sub hμ.first.integrableOn)
    (hm.mono fun _ hi => hf.tail hb hi)
  rw [setIntegral_const, smul_eq_mul] at hl
  simp only [Pi.sub_apply] at hu
  rw [setIntegral_const, smul_eq_mul, integral_sub hμ.second.integrableOn
    hμ.first.integrableOn] at hu
  refine ⟨measureReal_nonneg, measureReal_le_one, ?_, t, ht, ?_, ?_⟩ <;> linarith

/-- Every admissible pair of Borel laws passes the scalar test. -/
theorem necessary (hf : Curve f) (hb : 1 < b)
    (h : Hidden f M b e d p) : Test f b e d p := by
  obtain ⟨μ,ν,hμ,hν,rfl,hx,hy⟩ := h
  let _ := hν.prob
  have hνx : (∫ x, x ∂ν) ≤ 1 := by
    have h := integral_mono_ae hν.first (integrable_const (1:ℝ))
      (hν.bounds.mono fun _ hi => hi.2)
    simpa using h
  have hνy : (∫ x, f x ∂ν) ≤ ∫ x, x ∂ν :=
    integral_mono_ae hν.second hν.first (hν.bounds.mono fun _ hi => hf.below hi)
  obtain ⟨hp,hp',hx',t,ht,hy',hz⟩ := balance hf hb hμ hν rfl hx hy
  exact ⟨hp,hp',by linarith,t,ht,by linarith,by linarith⟩


/-- The remaining weight is placed at the lower endpoint. -/
def atom (w x : ℝ) : Measure ℝ := ENNReal.ofReal w • Measure.dirac x

def three (p b u t : ℝ) : Measure ℝ :=
  atom p b + atom u t + atom (1-p-u) 0

variable {u : ℝ}

theorem int_atom (g : ℝ → ℝ) (w x : ℝ) : Integrable g (atom w x) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem read_atom (g : ℝ → ℝ) (x : ℝ) (hp : 0 ≤ p) :
    (∫ y, g y ∂atom p x) = p * g x := by
  rw [atom, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp, smul_eq_mul]

theorem read_three (g : ℝ → ℝ) (hg : g 0 = 0) (hp : 0 ≤ p) (hu : 0 ≤ u) (b t : ℝ) :
    (∫ y, g y ∂three p b u t) = p*g b + u*g t := by
  rw [three, integral_add_measure ((int_atom _ _ _).add_measure (int_atom _ _ _))
    (int_atom _ _ _), integral_add_measure (int_atom _ _ _) (int_atom _ _ _),
    read_atom _ _ hp, read_atom _ _ hu]
  simp [atom, integral_smul_measure, hg]

theorem atom_bounds (w : ℝ) (ht : t ∈ Icc (0 : ℝ) M) :
    ∀ᵐ x ∂atom w t, x ∈ Icc 0 M := by
  rw [ae_iff]
  simp [atom, Measure.smul_apply, Measure.dirac_apply, ht.1, ht.2]

theorem law_three (f : ℝ → ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hw : u ≤ 1-p)
    (hb : b ∈ Icc (0:ℝ) M) (ht : t ∈ Icc (0:ℝ) M) :
    Law f M (three p b u t) := by
  constructor
  · constructor
    simp only [three, atom, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp hu, ← ENNReal.ofReal_add (add_nonneg hp hu)
      (sub_nonneg.mpr hw), show p+u+(1-p-u) = 1 by ring, ENNReal.ofReal_one]
  · exact ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨atom_bounds _ hb, atom_bounds _ ht⟩,
      atom_bounds _ ⟨le_rfl, hb.1.trans hb.2⟩⟩
  · exact ((int_atom _ _ _).add_measure (int_atom _ _ _)).add_measure (int_atom _ _ _)
  · exact ((int_atom _ _ _).add_measure (int_atom _ _ _)).add_measure (int_atom _ _ _)

theorem tail_three (hp : 0 ≤ p) (hb : 1 < b) (ht : t ≤ 1) (u : ℝ) :
    (three p b u t).real (Ici b) = p := by
  have hbt := not_le.mpr (lt_of_le_of_lt ht hb)
  have hb' : ¬ b ≤ 0 := by linarith
  simp [measureReal_def, three, atom, Measure.add_apply, Measure.smul_apply,
    hbt, hb', ENNReal.toReal_ofReal hp]


theorem Curve.mono (hf : Curve f) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    f x ≤ f y := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, hf.zero]
    exact hf.pos _ (hx.trans hy)
  rcases eq_or_lt_of_le hy with h' | h'
  · rw [h']
  have hs := hf.cvx.slope_mono_adjacent (show (0:ℝ) ∈ Ici 0 by simp)
    (show y ∈ Ici 0 from hx.trans hy) h h'
  rw [hf.zero, sub_zero, sub_zero] at hs
  linarith [(le_div_iff₀ (sub_pos.mpr h')).mp ((div_nonneg (hf.pos _ hx) hx).trans hs)]

/-- Two levels in each law suffice. The residual point can be slid toward
zero so its entire weight equals the available residual probability. -/
theorem two_weights (hf : Curve f) (hb : 1 < b) (he : 0 ≤ e) (hd : 0 ≤ d)
    (h : Test f b e d p) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ Icc (0 : ℝ) 1,
      |p*b + (1-p)*t - q| ≤ e ∧ |p*f b + (1-p)*f t - q| ≤ d := by
  obtain ⟨hp,hp',hx,t,ht,hy,hz⟩ := h
  have ha := mul_le_mul_of_nonneg_left (hf.above hb.le) hp
  have hc := mul_nonneg (sub_nonneg.mpr hp') (hf.pos t ht.1)
  by_cases h0 : p*(f b-b) ≤ e+d
  · let q := max 0 (max (p*b-e) (p*f b-d))
    have hq0 : 0 ≤ q := le_max_left _ _
    have hq1 : q ≤ 1 := max_le zero_le_one (max_le (by linarith) (by linarith))
    have hq2 : p*b-e ≤ q := (le_max_left _ _).trans (le_max_right _ _)
    have hq3 : p*f b-d ≤ q := (le_max_right _ _).trans (le_max_right _ _)
    have hpb := mul_nonneg hp (zero_le_one.trans hb.le)
    have hq4 : q ≤ p*b+e := max_le (by linarith) (max_le (by linarith) (by linarith))
    have hq5 : q ≤ p*f b+d := max_le (by linarith) (max_le (by linarith) (by linarith))
    refine ⟨0, by simp, q, ⟨hq0,hq1⟩, ?_, ?_⟩ <;> simp only [hf.zero, mul_zero, add_zero, abs_le] <;>
      constructor <;> linarith
  · let g : ℝ → ℝ := fun x => (1-p)*(x-f x)
    have hg : ContinuousOn g (Icc 0 t) :=
      (continuousOn_id.sub (hf.cont.mono (show Icc 0 t ⊆ Ici (0:ℝ) from
        fun _ h => h.1))).const_mul _
    have hh : p*(f b-b)-(e+d) ∈ Icc (g 0) (g t) := by
      constructor
      · simp only [g, hf.zero, sub_zero, mul_zero]
        linarith
      · unfold g
        linarith
    obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc ht.1 hg hh
    change (1-p)*(r-f r) = p*(f b-b)-(e+d) at hr'
    let q := p*b + (1-p)*r + e
    have hq : 0 ≤ q := add_nonneg (add_nonneg
      (mul_nonneg hp (zero_le_one.trans hb.le)) (mul_nonneg (sub_nonneg.mpr hp') hr.1)) he
    have hq' : q ≤ 1 := by
      unfold q
      linarith [mul_le_mul_of_nonneg_left (hf.mono hr.1 hr.2) (sub_nonneg.mpr hp')]
    refine ⟨r, ⟨hr.1, hr.2.trans ht.2⟩, q, ⟨hq,hq'⟩, ?_, ?_⟩ <;>
      rw [abs_le] <;> unfold q <;> constructor <;> linarith

/-- Sharpness using actual positive probability measures. -/
theorem sufficient (hf : Curve f) (hb : 1 < b) (hM : b ≤ M)
    (he : 0 ≤ e) (hd : 0 ≤ d) (h : Test f b e d p) : Hidden f M b e d p := by
  obtain ⟨t,ht,q,hq,hx,hy⟩ := two_weights hf hb he hd h
  have hu := sub_nonneg.mpr h.2.1
  have ha := law_three f h.1 hu le_rfl ⟨zero_le_one.trans hb.le, hM⟩
    ⟨ht.1, ht.2.trans (hb.le.trans hM)⟩
  have hn := law_three f hq.1 (le_refl (0:ℝ)) (sub_nonneg.mpr hq.2)
    ⟨zero_le_one, le_refl (1:ℝ)⟩ ⟨le_refl (0:ℝ), zero_le_one⟩
  refine ⟨_, _, ha, hn, tail_three h.1 hb ht.2 (1-p), ?_, ?_⟩
  · rw [read_three (fun x => x) rfl h.1 hu, read_three (fun x => x) rfl hq.1 le_rfl]
    simpa using hx
  · rw [read_three f hf.zero h.1 hu, read_three f hf.zero hq.1 le_rfl]
    simpa [hf.one] using hy

theorem exact_test (hf : Curve f) (hb : 1 < b) (hM : b ≤ M)
    (he : 0 ≤ e) (hd : 0 ≤ d) : Hidden f M b e d p ↔ Test f b e d p :=
  ⟨necessary hf hb, sufficient hf hb hM he hd⟩


/-- The maximum hiding capacity at each residual coordinate. -/
def capacity (f : ℝ → ℝ) (b e d t : ℝ) : ℝ :=
  min (min 1 ((1+e)/b)) (min ((1+d-f t)/(f b-f t))
    ((e+d+(t-f t))/(f b-b+(t-f t))))

theorem test_iff_capacity (hf : Curve f) (hb : 1 < b) (hg : b < f b) :
    Test f b e d p ↔ 0 ≤ p ∧ ∃ t ∈ Icc (0 : ℝ) 1, p ≤ capacity f b e d t := by
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      p ≤ capacity f b e d t ↔
      (p ≤ 1 ∧ p*b ≤ 1+e) ∧ p*f b+(1-p)*f t ≤ 1+d ∧
      p*(f b-b) ≤ e+d+(1-p)*(t-f t) := by
    have ht' := hf.below ht
    have ht1 := ht.2
    simp only [capacity, le_min_iff, le_div_iff₀ (by linarith : 0 < b),
      le_div_iff₀ (by linarith : 0 < f b - f t),
      le_div_iff₀ (by linarith : 0 < f b - b + (t - f t))]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, by linarith, by linarith⟩
  constructor
  · rintro ⟨hp, h1, h2, t, ht, h3⟩
    exact ⟨hp,t,ht,(eq t ht).mpr ⟨⟨h1,h2⟩,h3⟩⟩
  · rintro ⟨hp, t, ht, h⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := (eq t ht).mp h
    exact ⟨hp,h1,h2,t,ht,h3⟩

theorem capacity_nonneg (hf : Curve f) (hb : 1 < b) (hg : b < f b)
    (he : 0 ≤ e) (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ capacity f b e d t := by
  have ht' := hf.below ht
  have ht1 := ht.2
  unfold capacity
  exact le_min (le_min zero_le_one (div_nonneg (by linarith) (by linarith)))
    (le_min (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)))

/-- The scalar maximum is attained, and the attainable masses form an interval. -/
theorem exact_maximum (hf : Curve f) (hb : 1 < b) (hM : b ≤ M)
    (hg : b < f b) (he : 0 ≤ e) (hd : 0 ≤ d) :
    ∃ t ∈ Icc (0:ℝ) 1, ∀ p, Hidden f M b e d p ↔ p ∈ Icc 0 (capacity f b e d t) := by
  have hfc := hf.cont.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
  have hf1 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f b - f x ≠ 0 := by
    linarith [hf.below hx, hx.2]
  have hf2 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f b - b + (x - f x) ≠ 0 := by
    linarith [hf.below hx]
  have hco : ContinuousOn (capacity f b e d) (Icc (0:ℝ) 1) :=
    continuousOn_const.inf (((continuousOn_const.sub hfc).div
      (continuousOn_const.sub hfc) hf1).inf
      ((continuousOn_const.add (continuousOn_id.sub hfc)).div
      (continuousOn_const.add (continuousOn_id.sub hfc)) hf2))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hco
  refine ⟨t,ht,fun p => ?_⟩
  rw [exact_test hf hb hM he hd, test_iff_capacity hf hb hg]
  constructor
  · rintro ⟨hp,x,hx,h⟩
    exact ⟨hp,h.trans (hm hx)⟩
  · exact fun h => ⟨h.1,t,ht,h.2⟩


/-! ## Equal time increments -/

def square (x : ℝ) := x^2

theorem square_curve : Curve square := by
  have h : square = fun x : ℝ => x ^ (2:ℝ) := by
    funext x
    exact (Real.rpow_two x).symm
  rw [h]
  exact power_curve (by norm_num)

def pivot (b e d : ℝ) : ℝ :=
  max 0 (min (1/2) ((b-1-b*e-d)/(b-1+e)))

theorem pivot_mem (b e d : ℝ) : pivot b e d ∈ Icc (0:ℝ) (1/2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Moving a feasible residual mean to this fixed point preserves both
constraints. The identity in the proof compares the two constraints
before dividing by their positive slopes in p. -/
theorem pivot_works (hb : 1 < b) (he : 0 ≤ e) (h : Test square b e d p) :
    let s := pivot b e d
    p*b^2+(1-p)*s^2 ≤ 1+d ∧ p*(b^2-b) ≤ e+d+(1-p)*(s-s^2) := by
  obtain ⟨_,hp,_,t,ht,hy,hz⟩ := h
  simp only [square] at hy hz
  let s := pivot b e d
  have hs : s ∈ Icc 0 (1/2) := pivot_mem b e d
  have hs0 := hs.1
  have hs1 := hs.2
  have ht0 := ht.1
  have hw := sub_nonneg.mpr hp
  let Y := p*b^2+(1-p)*s^2-(1+d)
  let Z := p*(b^2-b)-(e+d+(1-p)*(s-s^2))
  have cross : (b+s)*Z-(b+s-1)*Y = b-1-b*e-d-s*(b-1+e) := by
    unfold Y Z
    ring
  have hdv : 0 < b-1+e := by linarith
  have hbs : 0 < b+s-1 := by linarith
  have hbs' : 0 < b+s := by linarith
  have yDown (h : s ≤ t) : Y ≤ 0 := by
    have hsq : s^2 ≤ t^2 := by nlinarith
    unfold Y
    linarith [mul_le_mul_of_nonneg_left hsq hw]
  have zUp (h : t ≤ s ∨ s = 1/2) : Z ≤ 0 := by
    have hs' : t-t^2 ≤ s-s^2 := by
      rcases h with h | h
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1-s-t)]
      · rw [h]
        nlinarith [sq_nonneg (t-1/2)]
    unfold Z
    linarith [mul_le_mul_of_nonneg_left hs' hw]
  suffices Y ≤ 0 ∧ Z ≤ 0 from ⟨sub_nonpos.mp this.1, sub_nonpos.mp this.2⟩
  rcases le_total s t with h | h
  · have hY := yDown h
    refine ⟨hY, ?_⟩
    rcases eq_or_lt_of_le hs1 with heq | hlt
    · exact zUp (.inr heq)
    have hs' : (b-1-b*e-d)/(b-1+e) ≤ s := by
      have hm : min (1/2) ((b-1-b*e-d)/(b-1+e)) ≤ s := le_max_right _ _
      exact (min_le_iff.mp hm).resolve_left (not_le.mpr hlt)
    apply nonpos_of_mul_nonpos_right _ hbs'
    linarith [(div_le_iff₀ hdv).mp hs',mul_nonpos_of_nonneg_of_nonpos hbs.le hY]
  · have hZ := zUp (.inl h)
    refine ⟨?_,hZ⟩
    rcases eq_or_lt_of_le hs0 with heq | hlt
    · exact yDown (heq.symm.le.trans ht0)
    have hs' : s ≤ (b-1-b*e-d)/(b-1+e) := by
      have hm : s ≤ max 0 (min (1/2) ((b-1-b*e-d)/(b-1+e))) := le_rfl
      exact ((le_max_iff.mp hm).resolve_left (not_le.mpr hlt)).trans (min_le_right _ _)
    apply nonpos_of_mul_nonpos_right _ hbs
    linarith [(le_div_iff₀ hdv).mp hs',mul_nonpos_of_nonneg_of_nonpos hbs'.le hZ]

/-- A closed formula without a search over t. -/
theorem square_exact (hb : 1 < b) (hM : b ≤ M) (he : 0 ≤ e) (hd : 0 ≤ d) :
    Hidden square M b e d p ↔ p ∈ Icc 0 (capacity square b e d (pivot b e d)) := by
  have hg : b < square b := by unfold square; nlinarith
  rw [exact_test square_curve hb hM he hd]
  let s := pivot b e d
  have hs := pivot_mem b e d
  have ht := square_curve.below (show s ∈ Icc 0 1 from ⟨hs.1,hs.2.trans (by norm_num)⟩)
  constructor
  · intro h
    obtain ⟨hy,hz⟩ := pivot_works hb he h
    refine ⟨h.1,le_min (le_min h.2.1 ((le_div_iff₀ (zero_lt_one.trans hb)).mpr h.2.2.1))
      (le_min ?_ ?_)⟩
    · apply (le_div_iff₀ (by change 0 < square b - square s; linarith [hs.2])).mpr
      change p * (b^2-s^2) ≤ 1+d-s^2
      linarith
    · apply (le_div_iff₀ (by linarith : 0 < square b-b+(s-square s))).mpr
      change p*(b^2-b+(s-s^2)) ≤ e+d+(s-s^2)
      linarith
  · exact fun h => (test_iff_capacity square_curve hb hg).mpr
      ⟨h.1,s,⟨hs.1,hs.2.trans (by norm_num)⟩,h.2⟩


/-! ## Excluding the zero transfer endpoint -/

/-- Map the clipped first coordinate back to its original value. -/
def unscale (l x : ℝ) : ℝ := l + (1-l)*x

def clip (f : ℝ → ℝ) (l x : ℝ) : ℝ :=
  (f (unscale l x) - f l) / (1-f l)

def cut (l b : ℝ) := (b-l)/(1-l)

variable {l : ℝ}

theorem unscale_ge (hl : l < 1) (ht : 0 ≤ t) : l ≤ unscale l t :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl.le) ht)

theorem clip_curve (hf : Curve f) (hl : 0 ≤ l) (hl' : l < 1) :
    Curve (clip f l) := by
  have hf' : 0 < 1-f l := by linarith [hf.below ⟨hl,hl'.le⟩]
  have hm : MapsTo (unscale l) (Ici 0) (Ici 0) :=
    fun _ hx => hl.trans (unscale_ge hl' hx)
  constructor
  · simp [clip, unscale]
  · simp [clip, unscale, hf.one, hf'.ne']
  · exact fun _ hx => div_nonneg (sub_nonneg.mpr (hf.mono hl (unscale_ge hl' hx))) hf'.le
  · have hu : Continuous (unscale l) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact ((hf.cont.comp hu.continuousOn hm).sub continuousOn_const).div
      continuousOn_const (fun _ _ => hf'.ne')
  · refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy a c ha hc hac
    have hv := hf.cvx.2 (hm hx) (hm hy) ha hc hac
    simp only [smul_eq_mul] at hv ⊢
    have eq : unscale l (a*x+c*y) = a*unscale l x+c*unscale l y := by
      unfold unscale
      linear_combination -l * hac
    rw [clip, eq, clip, clip, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, div_le_div_iff_of_pos_right hf']
    linarith [congrArg (fun z => z * f l) hac]


theorem unscale_cut (hl : l < 1) (b : ℝ) : unscale l (cut l b) = b := by
  unfold unscale cut
  rw [mul_div_cancel₀ _ (sub_pos.mpr hl).ne']
  ring

open Filter Topology

/-- For a strictly smaller hidden fraction, all constraints remain feasible
after excluding a neighborhood of zero. No positive slack in e or d is needed. -/
theorem clip_test {p' : ℝ} (hf : Curve f) (hb : 1 < b) (hg : b < f b)
    (h : Test f b e d p) (hp' : 0 ≤ p') (hlt : p' < p) :
    ∃ l ∈ Ioo (0:ℝ) 1, Test (clip f l) (cut l b) e d p' := by
  obtain ⟨_,hp,hx,t,ht,hy,hz⟩ := h
  have htb := hf.below ht
  have hh := ht.2
  have htx := ht.1
  have hx' : p'*b < 1+e := by nlinarith
  have hy' : p'*f b+(1-p')*f t < 1+d := by
    linarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < f b-f t)]
  have hz' : p'*(f b-b) < e+d+(1-p')*(t-f t) := by
    linarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < f b-b+(t-f t))]
  have hi : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [hf.zero] using ((hf.cont (0:ℝ) (by simp)).mono Ioi_subset_Ici_self).tendsto
  have one : Tendsto (fun l : ℝ => 1-l) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := 𝓝[>] (0:ℝ))).sub hi
  have lift : Tendsto (fun l => unscale l t) (𝓝[>] 0) (𝓝 t) := by
    simpa [unscale] using hi.add (one.mul (tendsto_const_nhds (x := t)))
  have ft : Tendsto (fun l => f (unscale l t)) (𝓝[>] 0) (𝓝 (f t)) := by
    apply (hf.cont t htx).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨lift, ?_⟩
    filter_upwards [self_mem_nhdsWithin,hi.eventually_lt tendsto_const_nhds zero_lt_one]
      with l hl h1
    exact le_trans (le_of_lt hl) (unscale_ge h1 htx)
  have cb : Tendsto (fun l => cut l b) (𝓝[>] 0) (𝓝 b) := by
    simpa [cut] using! ((tendsto_const_nhds (x := b)).sub hi).div one one_ne_zero
  have den : Tendsto (fun l => 1-f l) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hf0
  have cft : Tendsto (fun l => clip f l t) (𝓝[>] 0) (𝓝 (f t)) := by
    simpa [clip] using! (ft.sub hf0).div den one_ne_zero
  have cfb : Tendsto (fun l => (f b-f l)/(1-f l)) (𝓝[>] 0) (𝓝 (f b)) := by
    simpa using! ((tendsto_const_nhds (x := f b)).sub hf0).div den one_ne_zero
  have h1 := (cb.const_mul p').eventually_lt tendsto_const_nhds hx'
  have h2 := ((cfb.const_mul p').add (cft.const_mul (1-p'))).eventually_lt
    tendsto_const_nhds hy'
  have h3 := ((cfb.sub cb).const_mul p').eventually_lt
    ((((tendsto_const_nhds (x := t)).sub cft).const_mul (1-p')).const_add (e+d)) hz'
  obtain ⟨l,hl,hl',h1',h2',h3'⟩ := (show ∀ᶠ l in 𝓝[>] (0:ℝ),
      0 < l ∧ l < 1 ∧ _ from
    (show ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l from self_mem_nhdsWithin).and
      ((hi.eventually_lt tendsto_const_nhds zero_lt_one).and (h1.and (h2.and h3)))).exists
  refine ⟨l,⟨hl,hl'⟩,hp',hlt.le.trans hp,h1'.le,t,ht,?_,?_⟩
  · rw [clip, unscale_cut hl']
    exact h2'.le
  · rw [clip, unscale_cut hl']
    exact h3'.le


/-- The physical sharpness witnesses are the alternative p at b and 1-p at x,
and the comparator q at 1 and 1-q at l. All coordinates are strictly positive. -/
def FinitePair (f : ℝ → ℝ) (b e d p : ℝ) : Prop :=
  ∃ l ∈ Ioo (0:ℝ) 1, ∃ x ∈ Icc l 1, ∃ q ∈ Icc (0:ℝ) 1,
    |p*b + (1-p)*x - (q+(1-q)*l)| ≤ e ∧
    |p*f b + (1-p)*f x - (q+(1-q)*f l)| ≤ d

theorem restore {z y q : ℝ} (hl : 0 ≤ l) (hl' : l < 1) (he : 0 ≤ e)
    (h : |p*((z-l)/(1-l)) + (1-p)*((y-l)/(1-l)) - q| ≤ e) :
    |p*z + (1-p)*y - (q+(1-q)*l)| ≤ e := by
  have hn := sub_pos.mpr hl'
  have eq : p*z + (1-p)*y - (q+(1-q)*l) =
      (1-l)*(p*((z-l)/(1-l))+(1-p)*((y-l)/(1-l))-q) := by
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos hn]
  exact (mul_le_mul_of_nonneg_left h hn.le).trans (mul_le_of_le_one_left he (by linarith))

theorem finite_sharp {p' : ℝ} (hf : Curve f) (hb : 1 < b) (hg : b < f b)
    (he : 0 ≤ e) (hd : 0 ≤ d)
    (h : Hidden f M b e d p) (hp' : 0 ≤ p') (hlt : p' < p) :
    FinitePair f b e d p' := by
  obtain ⟨l,⟨hl,hl'⟩,ht⟩ := clip_test hf hb hg (necessary hf hb h) hp' hlt
  have hb' : 1 < cut l b := (one_lt_div (sub_pos.mpr hl')).mpr (by linarith)
  obtain ⟨s,hs,q,hq,hx,hy⟩ := two_weights (clip_curve hf hl.le hl') hb' he hd ht
  have hs' : unscale l s ≤ 1 := by
    unfold unscale
    linarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hl'.le)]
  refine ⟨l,⟨hl,hl'⟩,unscale l s,⟨unscale_ge hl' hs.1,hs'⟩,q,hq,?_,?_⟩
  · apply restore hl.le hl' he
    have eq : (unscale l s-l)/(1-l) = s := by
      rw [div_eq_iff (sub_pos.mpr hl').ne']
      unfold unscale
      ring
    rw [eq]
    exact hx
  · rw [clip, unscale_cut hl'] at hy
    exact restore (hf.pos _ hl.le) (lt_of_le_of_lt (hf.below ⟨hl.le,hl'.le⟩) hl') hd hy


/-! ## Transfer law and numerical certificates -/

/-- Positive time separations h and h*r give a power curve. -/
theorem transfer_coordinate {D E h r : ℝ} :
    Real.exp ((h*r)*(D-E)) = Real.exp (h*(D-E)) ^ r := by
  rw [← Real.exp_mul]
  congr 1
  ring

/-- Every positive transfer coordinate up to M gives a finite nonnegative energy. -/
theorem energy_of_coordinate {D h x : ℝ} (hh : 0 < h)
    (hx : 0 < x) (hM : x ≤ Real.exp (h*D)) :
    ∃ E : ℝ, 0 ≤ E ∧ Real.exp (h*(D-E)) = x := by
  have he := Real.log_le_log hx hM
  rw [Real.log_exp] at he
  refine ⟨D-Real.log x / h, sub_nonneg.mpr ((div_le_iff₀ hh).mpr ?_), ?_⟩
  · linarith
  · rw [sub_sub_cancel, mul_div_cancel₀ _ hh.ne', Real.exp_log hx]

theorem power_sharp {r : ℝ} (hr : 1 < r) (hb : 1 < b) (hM : b ≤ M)
    (he : 0 ≤ e) (hd : 0 ≤ d) :
    ∃ t ∈ Icc (0:ℝ) 1, let A := capacity (fun x => x^r) b e d t
                       (∀ p, Hidden (fun x => x^r) M b e d p ↔ p ∈ Icc 0 A) ∧
                       (∀ p ∈ Ico (0:ℝ) A, FinitePair (fun x => x^r) b e d p) := by
  have hf := power_curve hr.le
  have hg : b < b^r := by simpa using Real.rpow_lt_rpow_of_exponent_lt hb hr
  obtain ⟨t,ht,h⟩ := exact_maximum hf hb hM hg he hd
  refine ⟨t,ht,h,fun p hp => ?_⟩
  exact finite_sharp hf hb hg he hd ((h _).mpr
    ⟨capacity_nonneg hf hb hg he hd ht,le_rfl⟩) hp.1 hp.2

theorem quadratic_example :
    (∀ p, Hidden square 4 2 (1/4) (1/4) p ↔ p ∈ Icc 0 (11/36)) ∧
    FinitePair square 2 (1/4) (1/4) (11/36) ∧ (11/36:ℝ) < 1/3 := by
  have eq : capacity square 2 (1/4) (1/4) (pivot 2 (1/4) (1/4)) = 11/36 := by
    norm_num [capacity, pivot, square, min_def, max_def]
  refine ⟨fun p => ?_, ?_, by norm_num⟩
  · rw [square_exact (by norm_num) (by norm_num) (by norm_num) (by norm_num), eq]
  · refine ⟨1/10, ?_, 1/5, ?_, 1, ?_, ?_, ?_⟩ <;> norm_num [square]

def cube (x : ℝ) : ℝ := x^3

theorem cube_curve : Curve cube := by
  have h : cube = fun x : ℝ => x ^ (3:ℝ) := by
    funext x
    simp [cube]
  rw [h]
  exact power_curve (by norm_num)

/-- Normalized readings at offsets h and 3h. The gap on the alternate
spectrum can be half as large, with precisely 25 percent at that edge. -/
theorem cubic_example :
    (∀ p, Hidden cube 4 2 (1/8) (35/32) p ↔ p ∈ Icc 0 (1/4)) ∧
    FinitePair cube 2 (1/8) (35/32) (1/4) := by
  constructor
  · intro p
    rw [exact_test cube_curve (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨hp,hp',_,t,ht,hy,hz⟩
      simp only [cube] at hy hz
      have hpos := mul_nonneg (sub_nonneg.mpr hp') (mul_nonneg
        (sq_nonneg (t-1/2)) (add_nonneg ht.1 zero_le_one))
      exact ⟨hp,by linarith⟩
    · rintro ⟨hp,hp'⟩
      refine ⟨hp, by linarith, by linarith, 1/2, by norm_num, ?_, ?_⟩ <;>
        unfold cube <;> linarith
  · refine ⟨1/4, ?_, 1/2, ?_, 1, ?_, ?_, ?_⟩ <;> norm_num [cube]


/-! ## When can the sharp threshold be attained without zero transfer? -/

/-- A comparator with no zero-transfer atom attaining a maximum below
one must be concentrated at x=1. Applies at every noise level. -/
theorem endpoint_rigidity {μ ν : Measure ℝ} (hf : Curve f) (hb : 1 < b) (hM : b ≤ M)
    (hg : b < f b) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hstrict : ∀ x ∈ Ioo (0:ℝ) 1, f x < x)
    (hμ : Law f M μ) (hν : Law f 1 ν) (hn : ∀ᵐ x ∂ν, 0 < x)
    (hmass : μ.real (Ici b) = p) (hp : p < 1)
    (hx : |(∫ x, x ∂μ) - (∫ x, x ∂ν)| ≤ e)
    (hy : |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ d)
    (hmax : ∀ u, Hidden f M b e d u → u ≤ p) : ∀ᵐ x ∂ν, x = 1 := by
  let _ := hν.prob
  have hνx : (fun x : ℝ => x) ≤ᵐ[ν] (fun _ => (1:ℝ)) := hν.bounds.mono fun _ hi => hi.2
  have hνy : f ≤ᵐ[ν] (fun x => x) := hν.bounds.mono fun _ hi => hf.below hi
  have h1 := integral_mono_ae hν.first (integrable_const (1:ℝ)) hνx
  have h2 := integral_mono_ae hν.second hν.first hνy
  rcases eq_or_lt_of_le h1 with hx' | hx'
  · exact (integral_eq_iff_of_ae_le hν.first (integrable_const (1:ℝ)) hνx).mp hx'
  rcases eq_or_lt_of_le h2 with hy' | hy'
  · have ha := (integral_eq_iff_of_ae_le hν.second hν.first hνy).mp hy'
    filter_upwards [hn, hν.bounds, ha] with x hpos hbound hfx
    exact hbound.2.eq_or_lt.resolve_right
      (fun hlt => (hstrict x ⟨hpos,hlt⟩).ne hfx)
  have ha : (∫ x, x ∂ν) < 1 := by simpa using hx'
  obtain ⟨hp0,_,hx0,t,ht,hy0,hz0⟩ := balance hf hb hμ hν hmass hx hy
  have htt := hf.below ht
  have ht1 := ht.2
  have hlt : p < capacity f b e d t := by
    refine lt_min (lt_min hp ((lt_div_iff₀ (zero_lt_one.trans hb)).mpr (by linarith)))
      (lt_min ?_ ?_)
    · exact (lt_div_iff₀ (by linarith : 0 < f b - f t)).mpr (by linarith)
    · exact (lt_div_iff₀ (by linarith : 0 < f b - b + (t-f t))).mpr (by linarith)
  exact False.elim (hlt.not_ge (hmax _ ((exact_test hf hb hM he hd).mpr
    ((test_iff_capacity hf hb hg).mpr ⟨hp0.trans hlt.le,t,ht,le_rfl⟩))))

/-- No exact positive maximum with two error-free readings of unequal
orders is achieved by a comparison law with only finite energies. -/
theorem exact_nonattainment {μ ν : Measure ℝ} {r : ℝ}
    (hr : 1 < r) (hb : 1 < b) (hM : b ≤ M)
    (hμ : Law (fun x => x^r) M μ) (hν : Law (fun x => x^r) 1 ν)
    (hn : ∀ᵐ x ∂ν, 0 < x) (hmass : μ.real (Ici b) = p) (hp : 0 < p)
    (hx : (∫ x, x ∂μ) = ∫ x, x ∂ν)
    (hy : (∫ x, x^r ∂μ) = ∫ x, x^r ∂ν) :
    ∃ u, Hidden (fun x => x^r) M b 0 0 u ∧ p < u := by
  let _ := hμ.prob
  let _ := hν.prob
  have hf := power_curve hr.le
  have hg : b < b^r := by simpa using Real.rpow_lt_rpow_of_exponent_lt hb hr
  have h : Hidden (fun x => x^r) M b 0 0 p :=
    ⟨μ,ν,hμ,hν,hmass,by simp [hx],by simp [hy]⟩
  have hp' : p < 1 := by
    have hpb := (necessary hf hb h).2.2.1
    nlinarith
  by_contra! hmax
  have hv : ∀ᵐ x ∂ν, x = 1 := endpoint_rigidity hf hb hM hg le_rfl le_rfl
    (fun x hx => by simpa using Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2 hr)
    hμ hν hn hmass hp' (by simp [hx]) (by simp [hy]) hmax
  have h1 : (∫ x, x ∂μ) = 1 := by
    rw [hx,integral_congr_ae (g := fun _ => (1:ℝ)) hv]
    simp
  have h2 : (∫ x, x^r ∂μ) = 1 := by
    rw [hy,integral_congr_ae (g := fun _ => (1:ℝ))
      (hv.mono fun x h => by simp [h])]
    simp
  have hj := (strictConvexOn_rpow hr).ae_eq_const_or_map_average_lt
    hf.cont isClosed_Ici (f := fun x : ℝ => x)
    (hμ.bounds.mono fun _ hi => hi.1) hμ.first hμ.second
  rw [average_eq_integral, average_eq_integral, h1, h2, Real.one_rpow] at hj
  have ha : ∀ᵐ x ∂μ, x = 1 := hj.resolve_right (lt_irrefl _)
  have hz : μ (Ici b) = 0 := measure_mono_null
    (show Ici b ⊆ {x : ℝ | ¬ x = 1} by
      intro x hx' heq
      change b ≤ x at hx'
      change x = 1 at heq
      linarith) (ae_iff.mp ha)
  rw [← hmass, measureReal_def, hz, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp


#print axioms common_reading
#print axioms exact_test
#print axioms two_weights
#print axioms exact_maximum
#print axioms square_exact
#print axioms finite_sharp
#print axioms transfer_coordinate
#print axioms energy_of_coordinate
#print axioms power_sharp
#print axioms quadratic_example
#print axioms cubic_example
#print axioms endpoint_rigidity
#print axioms exact_nonattainment

end YME5
