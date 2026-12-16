import Q484.Geometry.OrbitDense
import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Q484.Spread
open Q484.Geometry

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem field_projection_surjective {X : Over (Spec (.of F))} {Y : Scheme}
    (e : Y ≅ pullback X.hom (fieldSpecMap F K)) :
    Function.Surjective (e.hom ≫ pullback.fst X.hom (fieldSpecMap F K)) := by
  have : Surjective (fieldSpecMap F K) := by
    constructor
    intro z
    exact ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum F) _ _⟩
  intro z
  obtain ⟨w, hw⟩ := (pullback.fst X.hom (fieldSpecMap F K)).surjective z
  refine ⟨e.inv w, ?_⟩
  change (e.inv ≫ e.hom ≫ pullback.fst X.hom (fieldSpecMap F K)) w = z
  rwa [Iso.inv_hom_id_assoc]

variable [IsAlgClosed K] {A : AbelianVariety F} {B : AbelianVariety K}

theorem dense_descent (π : B.variety.left ⟶ A.variety.left)
    (hπ : Function.Surjective π) (j : A.points →+ B.points)
    (hj : ∀ x, (j x).toMul.left ≫ π = fieldSpecMap F K ≫ x.toMul.left)
    (x : A.points) (hd : B.cyclicDense (j x)) :
    DenseRange (fun n : ℤ => pointSupport A.variety (n • x).toMul) := by
  have h := (B.cyclicDense_iff_denseRange (j x)).mp hd
  intro z
  obtain ⟨w, rfl⟩ := hπ z
  apply closure_mono _ (image_closure_subset_closure_image π.continuous
    (Set.mem_image_of_mem π (h w)))
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨n, ?_⟩
  change pointSupport A.variety (n • x).toMul =
    π (pointSupport B.variety (n • j x).toMul)
  rw [← map_zsmul j n x]
  change (n • x).toMul.left (⊥ : PrimeSpectrum F) =
    ((j (n • x)).toMul.left ≫ π) (⊥ : PrimeSpectrum K)
  rw [hj]
  exact congrArg (fun z : PrimeSpectrum F => (n • x).toMul.left z)
    (Subsingleton.elim (α := PrimeSpectrum F) _ _)

theorem projected_dense_descent {E : VectorExtension A} {D : VectorExtension B}
    (π : B.variety.left ⟶ A.variety.left)
    (hπ : Function.Surjective π) (j : A.points →+ B.points)
    (hj : ∀ x, (j x).toMul.left ≫ π = fieldSpecMap F K ≫ x.toMul.left)
    (k : E.points →+ D.points)
    (hk : ∀ x, D.project (fieldSource K) (k x) = j (E.project (fieldSource F) x))
    (x : E.points) (hd : B.cyclicDense (D.project (fieldSource K) (k x))) :
    DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource F) x).toMul) := by
  rw [hk] at hd
  exact dense_descent π hπ j hj _ hd

end Q484.Spread
