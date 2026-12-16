import Q484.Geometry.EtaleDual
import Q484.Geometry.Tangent

namespace Q484.Geometry
open scoped TensorProduct
open KaehlerDifferential

section
variable (K R S : Type*) [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Module R K] [Module S K] [IsScalarTower K R K] [IsScalarTower K S K]
  [IsScalarTower R S K]

theorem cotangentDual_bijective
    (d : Derivation K S K → Derivation K R K)
    (hd : ∀ D r, d D r = D (algebraMap R S r)) (h : Function.Bijective d) :
    Function.Bijective (fun g : Ω[S⁄K] →ₗ[S] K => g.comp (mapBaseChange K R S)) := by
  let e : (Ω[R⁄K] →ₗ[R] K) ≃ₗ[S] (S ⊗[R] Ω[R⁄K] →ₗ[S] K) :=
    LinearMap.liftBaseChangeEquiv S
  let a := linearMapEquivDerivation K S (M := K)
  let b := linearMapEquivDerivation K R (M := K)
  have he : (fun g : Ω[S⁄K] →ₗ[S] K => g.comp (mapBaseChange K R S)) =
      e ∘ b.symm ∘ d ∘ a := by
    funext g
    apply e.symm.injective
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
    apply b.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Derivation.ext
    intro r
    rw [hd]
    change g (mapBaseChange K R S ((1 : S) ⊗ₜ[R] D K R r)) =
      g (D K S (algebraMap R S r))
    rw [mapBaseChange_tmul, one_smul, map_D]
  rw [he]
  exact e.bijective.comp (b.symm.bijective.comp (h.comp a.bijective))

end

theorem cotangentPoint (K R S : Type) [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (φ : S →ₐ[K] K)
    (h : ∀ u : R →ₐ[K] DualNumber K, (∀ r, (u r).fst = φ (algebraMap R S r)) →
      ∃! v : S →ₐ[K] DualNumber K, (∀ s, (v s).fst = φ s) ∧
        ∀ r, v (algebraMap R S r) = u r) :
    letI := φ.toRingHom.toAlgebra
    Function.Bijective (fun g : Ω[S⁄K] →ₗ[S] K => g.comp (mapBaseChange K R S)) := by
  let f := IsScalarTower.toAlgHom K R S
  letI := φ.toRingHom.toAlgebra
  letI := (φ.comp f).toRingHom.toAlgebra
  letI : IsScalarTower K S K := IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  letI : IsScalarTower K R K :=
    IsScalarTower.of_algebraMap_eq fun k => ((φ.comp f).commutes k).symm
  letI : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let d := tangentMapAt (φ.comp f) φ (fun _ _ => rfl) (fun _ _ => rfl) f rfl
  exact cotangentDual_bijective K R S d (fun _ _ => rfl)
    (etaleDual_bijective f φ h d (fun _ _ => rfl))

end Q484.Geometry
