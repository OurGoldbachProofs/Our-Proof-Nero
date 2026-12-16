import Q484.Curve.StollSelectorImage
import Q484.Curve.StollLieInclusion
import Q484.Curve.StollSelectorRange
import Q484.Curve.StollSelectorLie
import Q484.Curve.StollProductPointImage
import Q484.Curve.SigmaComplementPolar

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2300000

theorem stollMaximalImage {F I : Type} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    [Fintype I] (d e : I → ℕ)
    (A : AbelianVariety F) {g : ℕ} (C : A.parameters (Fin g)) (good : A.goodParameters C)
    (B : I → AbelianVariety F) (D : ∀ i, (B i).parameters (Fin (d i)))
    (hd : ∀ i, (B i).goodParameters (D i))
    (π : ∀ i, Fin (e i) → (A.variety ⟶ (B i).variety)) [∀ i b, IsMonHom (π i b)]
    (P : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), P.variety ⟶ (B j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (prod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (B j.1).variety) P.variety proj))
    (φ : A.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (J : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (hJ : ∀ k i b l, J (Pi.single k 1) i b l =
      (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
        ((D i).pull (π i b) (MonObj.one_comp (X := fieldSource F) (π i b)))) l k)
    (S : I → Prop) (V : Submodule F (Fin g → F))
    (hv : ∀ v, v ∈ V ↔ ∀ i, ¬ S i → J v i = 0) :
    ∃ (H : AbelianVariety F) (j : H.variety ⟶ A.variety) (_ : IsMonHom j),
      IsClosedImmersion j.left ∧ subgroupLie H A j C = V ∧
      (∀ (X : AbelianVariety F) (u : X.variety ⟶ A.variety) [IsMonHom u],
        subgroupLie X A u C ≤ V → subgroupPoints X A u ≤ subgroupPoints H A j) ∧
      ∀ y : P.points, (∀ i b, ¬ S i → mapPoints P (B i) (proj ⟨i,b⟩) y = 0) ↔
        ∃ x ∈ subgroupPoints H A j, mapPoints A P φ x = y := by
  classical
  obtain ⟨r,mr,t,ht,hr⟩ := stollProductSelector e A B π P proj prod φ fac S
  obtain ⟨H,j,mj,cl,pts,eq⟩ := stollSelectorImage L p A C r
  have he : subgroupLie H A j C = V := by
    rw [eq]
    ext v
    rw [hv v]
    have hc : (lieParameterEquiv A C good).toLinearMap = Q484.Spread.chartDerivative C := by
      ext x i
      rfl
    rw [← hc]
    exact stollSelectorRange (lieParameterEquiv A C good) J
      (factorDifferential A A r) S t ht
      (stollSelectorLie d e A C good B D hd π J hJ r S t hr) v
  refine ⟨H,j,mj,cl,he,?_,?_⟩
  · intro X u mu hu
    exact subgroupPoints_of_lie L p A C good X H u j (hu.trans_eq he.symm)
  intro y
  rw [pts,stollProductPointImage e A B π P proj prod φ fac S r t ht hr (sigmaMilneFiniteFlat A) y]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,⟨x,rfl⟩,hx⟩
  · rintro ⟨_,⟨x,rfl⟩,hx⟩
    exact ⟨x,hx⟩

end Q484.Curve
