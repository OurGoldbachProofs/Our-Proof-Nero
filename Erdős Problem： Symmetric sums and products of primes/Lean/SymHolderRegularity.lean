import SymHolderPointwise
import SymHolderStep
import SymHolderOsc
open MeasureTheory Metric Set
open scoped ENNReal
namespace SymHolder

variable {Q : Type*} [MetricSpace Q] [AddCommGroup Q] [IsTopologicalAddGroup Q]
    [IsIsometricVAdd Q Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]

theorem regularity (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {α : Q} (hd : DenseRange fun n : ℤ => n • α) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (double : ∀ x : Q, ∀ r : ℝ, 0 < r → μ (ball x (4*r)) ≤ C * μ (ball x r))
    {A : Set Q} (hA : IsCompact A) (hp : μ A ≠ 0) {b : Q → ℝ} (cb : ContinuousOn b A)
    {δ : ℝ} (hδ : 0 < δ)
    (mid : ∀ h : Q, dist h 0 < δ → ∀ᵐ x ∂μ,
      x ∈ A → x+h ∈ A → x-h ∈ A → b (x-h) + b (x+h) ≤ 2*b x) :
    ∃ A₀ : Set Q, MeasurableSet A₀ ∧ A₀ ⊆ A ∧ μ A₀ ≠ 0 ∧
      ∃ L : ℕ, ∀ x ∈ A₀, ∀ y ∈ A₀, ∀ s : ℕ,
        dist x y < ((2:ℝ)⁻¹)^((s+1)*L) → |b x-b y| < ((2:ℝ)⁻¹)^s := by
  obtain ⟨D,mD,sub,null,den⟩ := density_core μ hC double hA.measurableSet
  have nonzero : μ D ≠ 0 := by
    intro h
    apply hp
    have eq := measure_inter_add_sdiff (μ := μ) A mD
    rwa [inter_eq_self_of_subset_right sub, null, h, zero_add, eq_comm] at eq
  obtain ⟨S,mS,sD,ps,r,hr,estimate⟩ := step μ hd hC double mD nonzero (b := b) hδ
    (fun x hx h hh hm hp' => pointwise μ (fun u v w => dist_add_left u v w)
      hA.measurableSet sub den cb (mid h hh) x hx hp' hm)
  obtain ⟨B,hB⟩ := (hA.image_of_continuousOn cb.abs).bddAbove
  refine ⟨S,mS,sD.trans sub,ps,oscillation sD (B := B) ?_ hr estimate⟩
  intro x hx
  exact hB ⟨x,sub hx,rfl⟩

#print axioms regularity
end SymHolder
