import Mathlib
open MeasureTheory MeasureTheory.Measure Filter
namespace SymHolder
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [CompactSpace K] [T2Space K] {H : AddSubgroup K} [CompactSpace H] {μ : Measure K} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
  {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
  {S : Set K} {φ : K → ℝ}

noncomputable def plateauSet (H : AddSubgroup K) (ν : Measure H) (S : Set K) (φ : K → ℝ) :=
  {x : K | x ∈ S ∧ 0.98 ≤ ν.real {h : H | x + (h:K) ∈ S ∧ φ (x + (h:K)) = φ x}}

theorem plateau_meas (hs : MeasurableSet S) (hf : Measurable φ) :
    MeasurableSet (plateauSet H ν S φ) := by
  have m : Measurable (fun p : K × H => p.1 + (p.2:K)) := by fun_prop
  have t : MeasurableSet {p : K × H | p.1 + (p.2:K) ∈ S ∧ φ (p.1 + (p.2:K)) = φ p.1} :=
    (hs.preimage m).inter (measurableSet_eq_fun (hf.comp m) (hf.comp measurable_fst))
  exact hs.inter (measurableSet_le measurable_const (measurable_measure_prodMk_left t).ennreal_toReal)
theorem plateau_transport (x : K) (b : ℝ) (y : H)
    (hy : x + (y:K) ∈ S) (eq : φ (x + (y:K)) = b)
    (p : 0.98 ≤ ν.real {h : H | x + (h:K) ∈ S ∧ φ (x + (h:K)) = b}) :
    x + (y:K) ∈ plateauSet H ν S φ := by
  refine ⟨hy, ?_⟩
  rw [eq]
  let A := {h : H | x + (h:K) ∈ S ∧ φ (x + (h:K)) = b}
  have e : {h : H | x + (y:K) + (h:K) ∈ S ∧ φ (x + (y:K) + (h:K)) = b} =
      (fun h => y + h) ⁻¹' A := by
    ext h
    simp [A, add_assoc]
  rw [e, measureReal_def, measure_preimage_add]
  exact p

theorem fiber_ae {Q : K → Prop} (m : MeasurableSet {x | Q x}) (a : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ x ∂μ, ∀ᵐ h : H ∂ν, Q (x + (h:K)) := by
  have t : MeasurableSet {p : H × K | Q (p.2 + (p.1:K))} :=
    m.preimage (show Measurable (fun p : H × K => p.2 + (p.1:K)) by fun_prop)
  apply (ae_ae_comm (p := fun h : H => fun x : K => Q (x + (h:K))) t).mp
  exact Eventually.of_forall fun h => (measurePreserving_add_right μ (h:K)).quasiMeasurePreserving.ae a
end SymHolder

