import SymErgodicInvariant
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
namespace SymPrime

theorem ergodic_reduce_aux {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (_hp : MeasurePreserving T μ μ)
    (he : ∀ᵐ x ∂μ, Ergodic T (condExpKernel μ (invField T) x))
    {p q : X → Prop} (mp : MeasurableSet {x | p x}) (hq : ∀ᵐ x ∂μ, q x)
    {f : X → ℝ} (hf : Integrable f μ) {I : Type} [Countable I] {g : I → ℕ → Set X}
    (gm : ∀ i j, MeasurableSet (g i j)) (gs : ∀ i, (∑' j, μ (g i j)) ≠ ⊤)
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → Ergodic T ν → (∀ᵐ x ∂ν, q x) →
      Integrable f ν → (∀ i, (∑' j, ν (g i j)) ≠ ⊤) → ∀ᵐ x ∂ν, p x) :
    ∀ᵐ x ∂μ, p x := by
  have le := invField_le T
  let K := (condExpKernel μ (invField T)).comap id (measurable_id'' le)
  have eq : K ∘ₘ μ = μ := by
    ext s hs
    have e := congrArg (fun ν : Measure X => ν s) (condExpKernel_comp_trim (μ := μ) le)
    rw [Measure.bind_apply hs (condExpKernel μ (invField T)).aemeasurable,
      lintegral_trim le ((condExpKernel μ (invField T)).measurable_coe hs)] at e
    rw [Measure.bind_apply hs K.aemeasurable]
    exact e
  have small : ∀ᵐ x ∂μ, ∀ i, (∑' j, K x (g i j)) ≠ ⊤ := by
    rw [ae_all_iff]
    intro i
    have m := fun j => K.measurable_coe (gm i j)
    have bound : (∫⁻ x, ∑' j, K x (g i j) ∂μ) ≠ ⊤ := by
      rw [lintegral_tsum (fun j => (m j).aemeasurable)]
      convert gs i using 2
      funext j
      exact (Measure.bind_apply (gm i j) K.aemeasurable).symm.trans
        (congrArg (fun ν : Measure X => ν (g i j)) eq)
    exact (ae_lt_top (Measurable.tsum m) bound).mono fun _ hx => hx.ne
  have hq' : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, q y := Measure.ae_ae_of_ae_comp (by rwa [eq])
  suffices ∀ᵐ x ∂K ∘ₘ μ, p x by rwa [eq] at this
  apply Measure.ae_comp_of_ae_ae mp
  filter_upwards [he,hq',hf.condExpKernel_ae (m := invField T),small] with x hx hy hz hs
  exact h (K x) inferInstance hx hy hz hs

#print axioms ergodic_reduce_aux
end SymPrime
