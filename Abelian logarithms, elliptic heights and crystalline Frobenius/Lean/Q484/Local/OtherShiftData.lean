import Q484.Local.OtherShiftGrid
import Q484.Local.OtherShiftCount
import Q484.Projection.ShiftConclusion
open Q484.Projection
open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem otherShiftData [Fintype I] {L : Type} [Field L] [CharZero L]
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
      ∀ f ∉ (powersetCard (g+1) (univ : Finset P)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S))), Function.Injective f →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset P → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤
          H * (1 + Real.log N)) ∧
        (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / finrank ℚ F ≤ G) ∧
        ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S) := by
  obtain ⟨D,j,hc,cut,_⟩ := projectiveDivisor A e i hn
  letI : IsClosedImmersion j.left := hc.1
  obtain ⟨B,hB⟩ := otherShiftCount count E j hc g hg hdim
  obtain ⟨H,G,hH,hG,hgrid⟩ := otherShiftGrid E e he i C hU R j g hggk
    (fun k l => shiftCertificate (A := A) e i j k l he cut)
  refine ⟨B,H,G,hH,hG,?_⟩
  intro F P _ _ _ _ _ n N _ σ Q label hi hQ recv
  exact ⟨relativeSchemeLoci (Lab := P) (fieldSpecMap K F) j
    (fun (_ : Option (Fin n)) z => (E.project _ (label z)).toMul) g,
    hB σ label hi, hgrid (P := P) Q label hQ recv⟩

end Q484.Local
