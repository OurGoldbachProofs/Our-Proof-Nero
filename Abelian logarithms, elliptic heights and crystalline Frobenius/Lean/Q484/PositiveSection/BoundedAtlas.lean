import Q484.PositiveSection.Bounded
import Q484.PositiveSection.Atlas
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2400000

theorem bounded_character_bound (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J B I : Type} [Fintype J] [CommRing B] [Algebra K B] [Fintype I] (z : I → B)
    (σ : J → Type) [∀ j, Fintype (σ j)]
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (q : ∀ j, MvPolynomial (σ j) K →ₐ[K] R j) (hq : ∀ j, Function.Surjective (q j))
    (i : ∀ j, Option (σ j))
    (f : ∀ j, specFamilySource K (R j) ⟶ A.variety)
    (s : ∀ j, poleOpen (T := specFamilySource K (R j)) (chartEquation (q j) (i j)) ⟶ E.total)
    (hs : ∀ j, s j ≫ E.projection =
      poleInclusion (T := specFamilySource K (R j)) (chartEquation (q j) (i j)) ≫ f j)
    (S : (B →ₐ[K] ℂ) → E.ambientPoints ℂ)
    (cover : ∀ φ, ∃ j x, ‖chartH (q j) (i j) x‖ = ‖frame z φ‖ ∧
      liftedSection (E := E) (T := specFamilySource K (R j)) (chartEquation (q j) (i j))
        (s j) (specFamily (boundedEval (q j) x)) = S φ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame z φ‖ →
        ‖character e exp m (S φ)‖ ≤ Real.exp (C * M * (eta ^ d)⁻¹) := by
  letI : ∀ j, CompactSpace (boundedSpec (q j)) := fun j => boundedSpec_compact (q j) (hq j)
  letI : ∀ j, IsAffine (specFamilySource K (R j)).left := fun j => by
    change IsAffine (Spec (.of (R j)))
    infer_instance
  exact atlas_character_bound hexp onto C good e ker z (fun j => boundedSpec (q j))
    (fun j => specFamilySource K (R j)) (fun j => chartEquation (q j) (i j)) f s hs
    (fun j x => specFamily (boundedEval (q j) x))
    (fun j => specFamily_continuous _ (boundedEval_continuous (q j)))
    (fun j => chartScale (q j)) (fun j => chartScale_continuous (q j))
    (fun j => chartH (q j) (i j)) (fun j => chartH_bound (q j) (i j))
    (fun j => chartH_eq (q j) (i j)) S cover
end Q484.PositiveSection

