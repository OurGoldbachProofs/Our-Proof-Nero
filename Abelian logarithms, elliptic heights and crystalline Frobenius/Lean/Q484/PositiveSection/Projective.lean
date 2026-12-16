import Q484.PositiveSection.Maximal
import Q484.PositiveSection.BoundedAtlas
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

theorem projective_character_bound (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {J B : Type} [Fintype J] [DecidableEq J] [CommRing B] [Algebra K B]
    (i : J) (z : {k : J // k ≠ i} → B)
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (q : ∀ j, MvPolynomial {k : J // k ≠ j} K →ₐ[K] R j)
    (hq : ∀ j, Function.Surjective (q j))
    (f : ∀ j, specFamilySource K (R j) ⟶ A.variety)
    (s : ∀ j, poleOpen (T := specFamilySource K (R j))
      (chartEquation (q j) (omitted i j)) ⟶ E.total)
    (hs : ∀ j, s j ≫ E.projection =
      poleInclusion (T := specFamilySource K (R j)) (chartEquation (q j) (omitted i j)) ≫ f j)
    (S : (B →ₐ[K] ℂ) → E.ambientPoints ℂ)
    (trans : ∀ (φ : B →ₐ[K] ℂ) (r : J → ℂ), r i = 1 →
      (∀ k, φ (z k) = r k.val) → ∀ j, r j ≠ 0 →
      ∃ ψ : R j →ₐ[K] ℂ, (∀ k, ψ (q j (MvPolynomial.X k)) = r k.val / r j) ∧
        liftedSection (E := E) (T := specFamilySource K (R j))
          (chartEquation (q j) (omitted i j)) (s j) (specFamily ψ) = S φ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
      (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame z φ‖ →
        ‖character e exp m (S φ)‖ ≤ Real.exp (C * M * (eta ^ d)⁻¹) := by
  exact bounded_character_bound hexp onto C good e ker z (fun j => {k : J // k ≠ j})
    R q hq (omitted i) f s hs S (cover_by_maximal i z R q S
      (fun j ψ => liftedSection (E := E) (T := specFamilySource K (R j))
        (chartEquation (q j) (omitted i j)) (s j) (specFamily ψ)) trans)
end Q484.PositiveSection
