import Q484.Curve.ModelConjugate
import Q484.Curve.CountHom
import Q484.Curve.ModelStabilizer

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 1500000 in
theorem mixedModel_orbit {k K J : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] [IsAlgClosed K] [Algebra.IsAlgebraic k K] [Countable K]
    (A : J → AbelianVariety K) (B : J → AbelianVariety k)
    (e : ∀ j, (A j).variety ≅ ambientBase (B j).variety K) [∀ j, IsMonHom (e j).hom] :
    letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
    ∀ i j (f : (A i).variety ⟶ (A j).variety) [IsMonHom f],
      (Set.range (fun σ : K ≃ₐ[k] K => conjugateAdd σ (mapPoints (A i) (A j) f))).Finite ∧
      ∀ σ : K ≃ₐ[k] K, ∃ (g : (A i).variety ⟶ (A j).variety) (_ : IsMonHom g),
        mapPoints (A i) (A j) g = conjugateAdd σ (mapPoints (A i) (A j) f) := by
  letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
  letI : IsAlgClosure k K := ⟨inferInstance,inferInstance⟩
  letI : IsGalois k K := by infer_instance
  intro i j f hf
  have geo := modelConjugate (A i) (A j) (B i) (B j) (e i) (e j) f
  refine ⟨mixedFiniteOrbit (G := K ≃ₐ[k] K)
    (modelAction_stabilizer (A i) (B i) (e i))
    (modelAction_stabilizer (A j) (B j) (e j)) _ ?_,geo⟩
  letI := countable_variety_hom (A i) (A j)
  let F : {g : (A i).variety ⟶ (A j).variety // IsMonHom g} → (A i).points →+ (A j).points :=
    fun g => @mapPoints K _ (A i) (A j) g.val g.property
  apply (Set.countable_range F).mono
  rintro _ ⟨σ,rfl⟩
  obtain ⟨g,hg,he⟩ := geo σ
  exact ⟨⟨g,hg⟩,he⟩

end Q484.Curve
