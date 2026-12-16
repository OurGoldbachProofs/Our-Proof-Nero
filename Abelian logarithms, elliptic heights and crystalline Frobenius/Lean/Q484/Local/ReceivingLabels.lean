import Q484.Local.ReceivingIntersection
import Q484.Local.RelativeBad

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem receivingLabels {K L P : Type} [Field K] [NumberField K]
    [NormedField L] [CharZero L] [IsAlgClosed L] [Finite P]
    (fw : geometricIntersectionInput K L) (A : AbelianVariety K)
    (f : A.variety.left ⟶ space P K) [IsClosedImmersion f]
    (c : P) (hn : Nonempty (f ⁻¹ᵁ U K c)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ [Algebra K L], ∀ (N : ℕ) [NeZero N],
      ∀ {D : Type} [Field D] [Algebra K D] (E : VectorExtension A)
        {I : Type} [Fintype I] (label : (I → ZMod N) →+ E.ambientPoints D)
        (σ : D →ₐ[K] L) (y : E.ambientPoints L),
      Function.Injective label → N • E.project (Over.mk (fieldSpecMap K L)) y = 0 →
      (Finset.univ.filter fun a => ¬ Main.inChart
        ((receivingTranslate E label σ y a).toMul.left ≫ f) c).card ≤ C * N^(2*(g-1)) := by
  obtain ⟨C,hC⟩ := receivingTorsionBound fw A f c hn g hg hdim
  refine ⟨C, ?_⟩
  intro alg N inst D _ _ E I _ label σ y hi hy
  obtain ⟨B,hb,hB⟩ := hC N (NeZero.pos N)
  have h := (receiving_bad_cover E label σ y (f ⁻¹ᵁ U K c) B hi hy
    (fun x hx hu => (hB x).mpr ⟨hx,hu⟩) hb).2.2
  exact (Finset.card_le_card (fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)).trans h

end Q484.Local
