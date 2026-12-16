import Q484.Arch.Volume

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

variable {Y X ι : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- A prepared coordinate box. The density comparison is for the whole
restricted measure, independent of the section and threshold. -/
structure Box (μ : Measure Y) (X : Type*) [MeasurableSpace X] (f : Y → ℝ) where
  domain : Set Y
  coord : Y → X × ℂ
  meas : Measurable coord
  base : Measure X
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  finite : base Set.univ ≤ ENNReal.ofReal mass
  density : ℝ
  density_nonneg : 0 ≤ density
  compare : Measure.map coord (μ.restrict domain) ≤
    ENNReal.ofReal density • (base.prod volume)
  order : ℕ
  pos : 0 < order
  unit : ℝ
  unit_pos : 0 < unit
  target : Set (X × ℂ)
  target_meas : MeasurableSet target
  maps : Set.MapsTo coord domain target
  value : X × ℂ → ℝ
  measurable : Measurable value
  pull : ∀ y ∈ domain, value (coord y) = f y
  prep : ∀ x : X, ∃ root : Fin order → ℂ, ∀ z : ℂ, (x,z) ∈ target →
    unit * (∏ i, ‖z - root i‖) ≤ value (x,z)

variable {μ : Measure Y} {f : Y → ℝ}

noncomputable def Box.cost (b : Box μ X f) : ℝ :=
  b.density * (b.order * (NNReal.pi : ℝ) * b.mass)

lemma Box.cost_nonneg (b : Box μ X f) : 0 ≤ b.cost := by
  have hd := b.density_nonneg
  have hm := b.mass_nonneg
  unfold cost
  positivity

lemma Box.bound (b : Box μ X f) {t : ℝ} (ht : 0 < t) :
    μ ({y | f y ≤ t} ∩ b.domain) ≤ ENNReal.ofReal
      (b.cost * ((2 / b.unit) * t) ^ (2 / (b.order : ℝ))) := by
  let s := b.target ∩ {p : X × ℂ | b.value p ≤ t}
  have hs : MeasurableSet s := b.target_meas.inter (measurableSet_le b.measurable measurable_const)
  have hp := Q484.Arch.prepared_volume_power b.base b.pos s hs b.unit_pos ht
    (fun x => by
      obtain ⟨r, hr⟩ := b.prep x
      exact ⟨r, fun z hz => (hr z hz.1).trans hz.2⟩)
  have sub : {y | f y ≤ t} ∩ b.domain ⊆ b.coord ⁻¹' s ∩ b.domain := by
    intro y hy
    exact ⟨⟨b.maps hy.2, (b.pull y hy.2).trans_le hy.1⟩, hy.2⟩
  refine (measure_mono sub).trans ?_
  rw [← Measure.restrict_apply (b.meas hs), ← Measure.map_apply b.meas hs]
  refine (b.compare s).trans ?_
  rw [smul_apply, smul_eq_mul]
  grw [hp]
  have hd := b.density_nonneg
  have hm := b.mass_nonneg
  have hu := b.unit_pos
  grw [b.finite]
  unfold cost
  rw [show 2 / b.unit * t = 2 * t / b.unit by ring]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ b.density),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (b.order : ℝ) * (NNReal.pi : ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (b.order : ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ b.density * (b.order * (NNReal.pi : ℝ) * b.mass)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  <;> exact le_of_eq (by ac_rfl)

theorem atlas_bound [Fintype ι] (b : ι → Box μ X f)
    (D : Set Y) (cover : D ⊆ ⋃ i, (b i).domain) {t : ℝ} (ht : 0 < t) :
    μ (D ∩ {y | f y ≤ t}) ≤ ENNReal.ofReal
      (∑ i, (b i).cost * ((2 / (b i).unit) * t) ^ (2 / ((b i).order : ℝ))) := by
  have sub : D ∩ {y | f y ≤ t} ⊆ ⋃ i, {y | f y ≤ t} ∩ (b i).domain := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover hy.1)
    exact Set.mem_iUnion.mpr ⟨i, hy.2, hi⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_le_sum fun i _ => (b i).bound ht
  · intro i _
    have hu := (b i).unit_pos
    exact mul_nonneg (b i).cost_nonneg (Real.rpow_nonneg (by positivity) _)

end Q484.Tubes





