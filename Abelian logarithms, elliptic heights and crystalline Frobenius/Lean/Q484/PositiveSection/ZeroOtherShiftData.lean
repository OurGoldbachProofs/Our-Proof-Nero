import Q484.Local.OtherShiftData
import Q484.Local.OtherAcceptance
import Q484.Local.OtherShiftGrid
import Q484.Local.OtherShiftCount
import Q484.Projection.ShiftConclusion
open Q484.Projection
open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.PositiveSection
open Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem zeroOtherShiftData [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    (R : E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (g : ℕ) (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hggk : GGKComparison (K := K) A) :
    ∃ (B : ℕ) (H G : ℝ), 0 ≤ H ∧ 0 ≤ G ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P]
      {n N : ℕ} [NeZero N] (σ : F →ₐ[K] L) (Q : fieldRows E.total F)
      (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      Function.Injective label → N • Q = restrictPoints E.total (fieldPointArrow K F) R →
    ∀ (recv : Finset (FinitePlace F)),
      ∃ loci : ∀ S : Finset P, Option (Fin n) → Finset (↥S → Fin n → ZMod N),
      (∀ S : Finset P, S.card = g+1 → ∀ a,
        (loci S a).card ≤ B * N ^ (2 * (g + (g+1)*(g-1)))) ∧
      let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S)))
      ∀ Hf : ℝ, H * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
        ((Fintype.card P).choose (g+1) : ℝ) * G ≤ Hf - Real.log N →
    ∃ good : (P → Option (Fin n) → Fin n → ZMod N) → FinitePlace F → FullGrid (Fin n) N → Prop,
      (∀ f ∉ incidence, Function.Injective f → ∀ v ∉ recv, ∀ x,
        (univ.filter fun i => ¬ good f v (x + gridTorsionEmbed (Fin n) N (f i))).card ≤
          Fintype.card (Option (Fin n)) * g) ∧
      ∀ f ∉ incidence, Function.Injective f →
        ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
          (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf - Real.log N) ∧
          ∀ v ∉ recv, ∀ y, good f v y → ∀ (h : chartKeep C Q label y) j t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (weight v) := by
  obtain ⟨B,H,G,hH,hG,data⟩ := otherShiftData E e he i C hU count R hn g hg hdim hggk
  refine ⟨B,H,G,hH,hG,?_⟩
  intro F P _ _ _ _ _ n N _ σ Q label hi hQ recv
  obtain ⟨loci,hbad,cert⟩ := data (P := P) σ Q label hi hQ recv
  refine ⟨loci,hbad,?_⟩
  intro incidence Hf budget
  exact otherAcceptance C Q label recv g incidence (H * (1 + Real.log N)) G Hf budget cert

end Q484.PositiveSection
