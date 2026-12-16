import Q484.Curve.MixedIsogeny
import Q484.Curve.ModelFixedPoints
import Q484.Curve.ModelMapEquivariant
import Q484.Curve.FixedIsogeny

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000 in
theorem mixedArrow_inverse {k F I : Type} [Field k] [CharZero k] [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
    (A₀ : AbelianVariety F) (A : I → AbelianVariety F) (e : I → ℕ)
    (B₀ : AbelianVariety k) (B : I → AbelianVariety k)
    (e₀ : A₀.variety ≅ ambientBase B₀.variety F) [IsMonHom e₀.hom]
    (iso : ∀ i, (A i).variety ≅ ambientBase (B i).variety F) [∀ i, IsMonHom (iso i).hom]
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (q : ∀ i, Fin (e i) → (B₀.variety ⟶ (B i).variety)) [∀ i b, IsMonHom (q i b)]
    (sq : ∀ i b, π i b ≫ (iso i).hom = e₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (q i b))
    (P : AbelianVariety F) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) P.variety ρ))
    (f : A₀.variety ⟶ P.variety) [IsMonHom f] [IsFinite f.left] [Surjective f.left]
    (fac : ∀ i b, f ≫ ρ ⟨i,b⟩ = π i b) :
    ∃ (back : (∀ i, Fin (e i) → (B i).points) →+ B₀.points) (N : ℕ), 0 < N ∧
      (∀ x, back (mixedArrow B₀ B e q x) = N • x) ∧ ∀ y, mixedArrow B₀ B e q (back y) = N • y := by
  letI := modelAction A₀ B₀ e₀
  letI : ∀ i, DistribMulAction (F ≃ₐ[k] F) (A i).points := fun i => modelAction (A i) (B i) (iso i)
  let j : (∀ i, Fin (e i) → (B i).points) →+ (∀ i, Fin (e i) → (A i).points) := {
    toFun := fun y i b => modelInclusion (A i) (B i) (iso i) (y i b)
    map_zero' := by funext i b; exact map_zero _
    map_add' := by intro y z; funext i b; exact map_add _ _ _ }
  obtain ⟨surj,fin⟩ := mixedArrow_isogeny A₀ A e π P ρ h f fac
  refine fixedIsogeny (G := F ≃ₐ[k] F) (modelInclusion A₀ B₀ e₀) j
    (modelInclusion_injective A₀ B₀ e₀) ?_ (modelInclusion_mem_iff A₀ B₀ e₀) ?_
    (mixedArrow A₀ A e π) (mixedArrow B₀ B e q) ?_ ?_ surj
  · intro x y he
    funext i b
    exact modelInclusion_injective (A i) (B i) (iso i) (congrFun (congrFun he i) b)
  · intro y σ
    funext i b
    exact (modelInclusion_mem_iff (A i) (B i) (iso i) (j y i b)).mp ⟨y i b,rfl⟩ σ
  · intro x
    funext i b
    apply Additive.toMul.injective
    exact modelInclusion_natural A₀ B₀ e₀ (A i) (B i) (iso i) (π i b) (q i b) (sq i b) x
  · intro σ x
    funext i b
    exact modelMap_equivariant A₀ B₀ e₀ (A i) (B i) (iso i) (π i b) (q i b) (sq i b) σ x

end Q484.Curve
