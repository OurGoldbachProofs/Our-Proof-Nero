import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Height

variable {O Ω J D V A : Type*} [CommRing O] [CommRing Ω]
  [AddCommGroup D] [AddCommGroup V] [AddCommGroup A]

theorem torus_model_injective (torusO : (J → Additive Oˣ) →+ D)
    (i : (J → Additive Ωˣ) →+ V) (j : D →+ V) (ρ : O →+* Ω)
    (hi : Function.Injective i) (hρ : Function.Injective ρ)
    (toric : ∀ z, j (torusO z) = i (fun s =>
      Additive.ofMul (Units.map ρ.toMonoidHom (z s).toMul))) :
    Function.Injective torusO := by
  intro z z' h
  have he := congrArg j h
  rw [toric, toric] at he
  funext s
  apply Additive.toMul.injective
  apply Units.ext
  apply hρ
  exact congrArg Units.val (Additive.ofMul.injective (congrFun (hi he) s))

theorem torus_model_kernel {S : Scheme.{0}} {X Z T : Over S}
    (π : X ⟶ Z) (ι : T ⟶ X) (t : T ⟶ Over.mk (𝟙 S))
    (torusO : (J → Additive Oˣ) →+ D) (projO : D →+ A)
    (points : D ≃ (Over.mk (𝟙 S) ⟶ X)) (product : A ≃ (Over.mk (𝟙 S) ⟶ Z))
    (units : (J → Additive Oˣ) ≃ (Over.mk (𝟙 S) ⟶ T))
    (project : ∀ d, points d ≫ π = product (projO d))
    (toric : ∀ z, points (torusO z) = units z ≫ ι)
    (sq : IsPullback ι t π (product 0)) :
    Function.Injective torusO ∧ ∀ y, projO y = 0 ↔ ∃ z, torusO z = y := by
  have ht (s : Over.mk (𝟙 S) ⟶ T) : s ≫ t = 𝟙 _ := by
    apply Over.OverMorphism.ext
    simpa using Over.w (s ≫ t)
  constructor
  · intro a b h
    apply units.injective
    apply sq.hom_ext
    · rw [← toric, ← toric, h]
    · rw [ht, ht]
  intro y
  constructor
  · intro h
    have hw : points y ≫ π = 𝟙 _ ≫ product 0 := by rw [project, h, Category.id_comp]
    refine ⟨units.symm (sq.lift _ _ hw), points.injective ?_⟩
    rw [toric, units.apply_symm_apply, sq.lift_fst]
  · rintro ⟨z, rfl⟩
    apply product.injective
    rw [← project, toric, Category.assoc, sq.w, ← Category.assoc, ht, Category.id_comp]

end Q484.Height
