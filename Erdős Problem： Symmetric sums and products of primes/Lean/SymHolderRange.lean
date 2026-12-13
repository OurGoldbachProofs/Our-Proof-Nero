import SymHolderProjection
import SymHolderPlateau
import SymHolderDescend
import SymHolderProjected
import SymHolderDoubling
import SymHolderRegularity
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace SymHolder
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
theorem range_reg (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {m : ℕ} (π : K →+ (Fin m → AddCircle (1:ℝ))) (pc : Continuous π)
    {α : K} (hd : DenseRange fun n : ℤ => n • α)
    {A : Set π.range} {b : π.range → ℝ} (ca : IsCompact A)
    (hp : μ.map π.rangeRestrict A ≠ 0) (cb : ContinuousOn b A) {δ : ℝ} (hδ : 0 < δ)
    (mid : ∀ h : K, dist (π h) 0 < δ → ∀ᵐ x ∂μ.map π.rangeRestrict,
        x ∈ A → x-π.rangeRestrict h ∈ A → x+π.rangeRestrict h ∈ A →
        b (x-π.rangeRestrict h)+b (x+π.rangeRestrict h) ≤ 2*b x) :
    ∃ A₀ : Set π.range, MeasurableSet A₀ ∧ A₀ ⊆ A ∧ μ.map π.rangeRestrict A₀ ≠ 0 ∧
    ∃ L : ℕ, ∀ x ∈ A₀, ∀ y ∈ A₀, ∀ s : ℕ, dist x y < ((2:ℝ)⁻¹)^((s+1)*L) →
      |b x-b y| < ((2:ℝ)⁻¹)^s := by
  have sur : Function.Surjective π.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have cr : Continuous π.rangeRestrict := pc.subtype_mk _
  letI : CompactSpace π.range := sur.compactSpace cr
  letI : IsProbabilityMeasure (μ.map π.rangeRestrict) := ⟨by simp [Measure.map_apply cr.measurable]⟩
  haveI : (μ.map π.rangeRestrict).IsAddLeftInvariant := by
    constructor
    intro a
    obtain ⟨y,rfl⟩ := sur a
    rw [Measure.map_map (by fun_prop) cr.measurable]
    have eq : (π.rangeRestrict y + ·) ∘ π.rangeRestrict = π.rangeRestrict ∘ (y + ·) := by
      funext x; simp
    rw [eq, ← Measure.map_map cr.measurable (by fun_prop), map_add_left_eq_self]
  letI : (μ.map π.rangeRestrict).IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by simp) (by simp) (by simp)
  have dense : DenseRange (fun n : ℤ => n • π.rangeRestrict α) := by
    simpa [Function.comp_def] using sur.denseRange.comp hd cr
  refine regularity (μ.map π.rangeRestrict) dense (C := (8 : ℝ≥0∞)^m)
    (by finiteness) (fun x _ hr => doubling _ π.range.subtype x hr) ca hp cb hδ ?_
  intro h hh
  obtain ⟨y,rfl⟩ := sur h
  filter_upwards [mid y hh] with x hx using fun ha hp hm => hx ha hm hp
#print axioms range_reg
end SymHolder
