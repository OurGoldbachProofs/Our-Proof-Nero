import Q484.Readout.ArchSequence
import Q484.Readout.PeriodTensor
import Q484.Main.ChartPeriods
import Q484.FourierCut.FamilyReadout

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Main Q484.Scales Q484.Projection.ProjectiveChart Q484.FourierCut

set_option maxHeartbeats 2500000 in
theorem archPlaces {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx : Type} [Fintype ρ] [Fintype Idx]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (bost : bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      let R := smoothR (m j)
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
        ∃ bad : Fin N → Finset (Fin n → ZMod N),
          (∀ t, (bad t).card * ⌊R⌋₊ ^ 40 ≤ Nat.card (Fin n → ZMod N)) ∧
          ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
            rowHeight C Q label x ψ.toRingHom ≤ max 2 (B * ((8 * (R ^ b)⁻¹)^r)⁻¹) := by
  obtain ⟨exp, basis, comparison, t, onto, hexp, inc, _, _⟩ := chart_periods E c hc bost
  obtain ⟨e, ker⟩ := period_basis_tensor exp basis comparison inc
  obtain ⟨u, hu⟩ := onto (restrictPoints E.total (fieldPointArrow K ℂ) P)
  exact archSequence C P e exp onto ker u hu m k
    (family_readout hexp onto e t u f i hi C hC h hk hn)

end Q484.Readout
