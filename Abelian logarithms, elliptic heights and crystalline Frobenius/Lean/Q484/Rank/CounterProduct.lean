import Q484.Rank.CounterStructural
import Q484.Rank.PowerExistence

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj

def counterColumns {G : Type*} [AddCommGroup G] (P Q : G) : Fin 2 → Fin 2 → G :=
  ![![P,Q], ![Q,-P]]

theorem counter_product {G L : Type*} [AddCommGroup G] [Field L] (ℓ : G →+ L) (P Q : G) :
    (Matrix.of fun i j => ℓ (counterColumns P Q j i)) = counterMatrix (ℓ P) (ℓ Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [counterColumns, counterMatrix]

theorem counter_product_points {K : Type} [Field K] (A B : AbelianVariety K)
    (π : Fin 2 → (B.variety ⟶ A.variety))
    (h : IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety) B.variety π))
    (P Q : A.points) :
    ∃ X : Fin 2 → B.points, (∀ i j, (X j).toMul ≫ π i = (counterColumns P Q j i).toMul) ∧
      ∀ (L : Type) [Field L] (ℓ : A.points →+ L),
        (Matrix.of fun i j => ℓ (Additive.ofMul ((X j).toMul ≫ π i))) =
          counterMatrix (ℓ P) (ℓ Q) := by
  let X : Fin 2 → B.points := fun j =>
    Additive.ofMul (Fan.IsLimit.lift h (fun i => (counterColumns P Q j i).toMul))
  have hx (i j : Fin 2) : (X j).toMul ≫ π i = (counterColumns P Q j i).toMul :=
    Fan.IsLimit.fac h (fun k => (counterColumns P Q j k).toMul) i
  refine ⟨X, hx, ?_⟩
  intro L hL ℓ
  simp only [hx]
  exact counter_product ℓ P Q

theorem exists_counter_product {K : Type} [Field K] (A : AbelianVariety K) (P Q : A.points) :
    ∃ (B : AbelianVariety K) (π : Fin 2 → (B.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety) B.variety π)) ∧
      ∃ X : Fin 2 → B.points, (∀ i j, (X j).toMul ≫ π i = (counterColumns P Q j i).toMul) ∧
      ∀ (L : Type) [Field L] (ℓ : A.points →+ L),
        (Matrix.of fun i j => ℓ (Additive.ofMul ((X j).toMul ≫ π i))) =
          counterMatrix (ℓ P) (ℓ Q) := by
  obtain ⟨B, π, hm, ⟨h⟩⟩ := existsAbelianPower A (Fin 2)
  exact ⟨B, π, hm, ⟨h⟩, counter_product_points A B π h P Q⟩

end Q484.Rank
