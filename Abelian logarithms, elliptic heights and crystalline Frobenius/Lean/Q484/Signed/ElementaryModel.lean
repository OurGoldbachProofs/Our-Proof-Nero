import Q484.Signed.PrimaryCyclic
import Q484.Signed.PresentationDistinguished
import Q484.Signed.SignedPseudo

namespace Q484.Signed
universe u

/-- A primary product, followed by adjoining the distinguished cyclic
factors one at a time. The exponent and polynomial product are fixed
by these modules before the rationalization is taken. -/
inductive ElementaryModel (p : ℕ) [Fact p.Prime] :
    {M : Type u} → [AddCommGroup M] → [Module ℤ_[p] M] →
    [Module (PowerSeries ℤ_[p]) M] → [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] →
    Module.End ℤ_[p] M → PowerSeries ℤ_[p] → Prop
  | primary {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]
      [Module (PowerSeries ℤ_[p]) M] [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] (E : Module.End ℤ_[p] M)
      (hE : ∀ x, E x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
      {ι : Type} [Fintype ι] (n : ι → ℕ)
      (e : M ≃ₗ[PowerSeries ℤ_[p]] (∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p]) ^ n i})) :
      ElementaryModel p E (PowerSeries.C (p : ℤ_[p]) ^ ∑ i, n i)
  | distinguished {M V : Type u} [AddCommGroup M] [Module ℤ_[p] M]
      [AddCommGroup V] [Module ℤ_[p] V]
      [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) V]
      [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) V]
      {I : Ideal ℤ_[p]} [IsAdicComplete I ℤ_[p]]
      {f : Polynomial ℤ_[p]} (hf : f.IsDistinguishedAt I)
      (E : Module.End ℤ_[p] M) (R : Module.End ℤ_[p] V)
      (e : M ≃ₗ[PowerSeries ℤ_[p]] (PowerSeries ℤ_[p] ⧸ Ideal.span {(f : PowerSeries ℤ_[p])}) × V)
      (hE : ∀ x, E x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
      (hR : ∀ x, R x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
      {ξ : PowerSeries ℤ_[p]} (tail : ElementaryModel p R ξ) :
      ElementaryModel p E ((f : PowerSeries ℤ_[p]) * ξ)

set_option maxHeartbeats 1800000 in
theorem ElementaryModel.presentation {p : ℕ} [Fact p.Prime] {D : Type*}
    [AddCommGroup D] [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D] {E : Module.End ℤ_[p] D} {ξ : PowerSeries ℤ_[p]}
    (model : ElementaryModel p E ξ) : IntegralPresentation (E.baseChange ℚ_[p]) ξ := by
  induction model with
  | primary E hE n e => exact primaryCyclicPresentation n E e.toAddEquiv
  | distinguished hf E R e hE hR tail ih =>
    refine integralPresentation_distinguished hf E R (e.restrictScalars ℤ_[p]) ?_ ih
    intro x
    simp only [LinearEquiv.restrictScalars_apply, hE, hR, map_smul]
    rfl

noncomputable def SignedCharacteristic.ofElementary {p : ℕ} [Fact p.Prime] {M D : Type*}
    [AddCommGroup M] [AddCommGroup D] [Module ℤ_[p] M] [Module ℤ_[p] D]
    [Module (PowerSeries ℤ_[p]) M] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    (f : M →ₗ[PowerSeries ℤ_[p]] D)
    (hk : Finite (LinearMap.ker f)) (hc : Finite (D ⧸ LinearMap.range f))
    (E : Module.End ℤ_[p] M) (hE : ∀ x, E x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
    (R : Module.End ℤ_[p] D) (hR : ∀ x, R x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
    {ξ : PowerSeries ℤ_[p]} (model : ElementaryModel p R ξ) : SignedCharacteristic p M :=
  SignedCharacteristic.ofPseudo f hk hc E hE ⟨ξ,R,hR,model.presentation⟩

end Q484.Signed
