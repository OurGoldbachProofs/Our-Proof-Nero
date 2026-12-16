import Q484.Crystal.PDChartComparison

namespace Q484.Crystal
open KaehlerDifferential
noncomputable section
universe u
variable {I J : Type*} (R : Type*) [CommRing R]
    (A : I → Type u) (B : J → Type u) (T : Type u)
    [∀ i, CommRing (A i)] [∀ j, CommRing (B j)] [CommRing T]
    [∀ i, Algebra R (A i)] [∀ j, Algebra R (B j)] [Algebra R T]
    (left right : J → I)
    [∀ j, Algebra (A (left j)) (B j)] [∀ j, Algebra (A (right j)) (B j)]
    [∀ j, IsScalarTower R (A (left j)) (B j)] [∀ j, IsScalarTower R (A (right j)) (B j)]

def coverDifference : ((i : I) → A i) →ₗ[R] ((j : J) → B j) :=
  LinearMap.pi fun j =>
    (IsScalarTower.toAlgHom R (A (left j)) (B j)).toLinearMap.comp (LinearMap.proj (left j)) -
    (IsScalarTower.toAlgHom R (A (right j)) (B j)).toLinearMap.comp (LinearMap.proj (right j))

def coverForms : ((i : I) → Ω[A i⁄R]) →ₗ[R] ((j : J) → Ω[B j⁄R]) :=
  LinearMap.pi fun j =>
    ((KaehlerDifferential.map R R (A (left j)) (B j)).restrictScalars R).comp
        (LinearMap.proj (left j)) -
    ((KaehlerDifferential.map R R (A (right j)) (B j)).restrictScalars R).comp
        (LinearMap.proj (right j))

variable (j₀₁ j₀₂ j₁₂ : J)
    (r₀₁ : B j₀₁ →ₗ[R] T) (r₀₂ : B j₀₂ →ₗ[R] T) (r₁₂ : B j₁₂ →ₗ[R] T)

def coverTriple : ((j : J) → B j) →ₗ[R] T :=
  r₀₁.comp (LinearMap.proj j₀₁) - r₀₂.comp (LinearMap.proj j₀₂) +
    r₁₂.comp (LinearMap.proj j₁₂)

theorem coverTriple_zero
    (h₀ : ∀ x : (i : I) → A i,
      r₀₁ (algebraMap (A (left j₀₁)) (B j₀₁) (x (left j₀₁))) =
      r₀₂ (algebraMap (A (left j₀₂)) (B j₀₂) (x (left j₀₂))))
    (h₁ : ∀ x : (i : I) → A i,
      r₀₁ (algebraMap (A (right j₀₁)) (B j₀₁) (x (right j₀₁))) =
      r₁₂ (algebraMap (A (left j₁₂)) (B j₁₂) (x (left j₁₂))))
    (h₂ : ∀ x : (i : I) → A i,
      r₀₂ (algebraMap (A (right j₀₂)) (B j₀₂) (x (right j₀₂))) =
      r₁₂ (algebraMap (A (right j₁₂)) (B j₁₂) (x (right j₁₂))))
    (x : (i : I) → A i) :
    coverTriple R B T j₀₁ j₀₂ j₁₂ r₀₁ r₀₂ r₁₂ (coverDifference R A B left right x) = 0 := by
  let l := fun j => algebraMap (A (left j)) (B j) (x (left j))
  let r := fun j => algebraMap (A (right j)) (B j) (x (right j))
  change r₀₁ (l j₀₁ - r j₀₁) - r₀₂ (l j₀₂ - r j₀₂) + r₁₂ (l j₁₂ - r j₁₂) = 0
  dsimp only [l,r]
  rw [map_sub,map_sub,map_sub,h₀ x,h₁ x,h₂ x]
  abel

variable (δ : ((j : J) → B j) →ₗ[R] T)
    (hδ : ∀ x, δ (coverDifference R A B left right x) = 0)

/-- The second component retains the Čech differential on triple intersections. -/
def coverSquare (hδ : ∀ x, δ (coverDifference R A B left right x) = 0) :
    ChartSquare R ((i : I) → A i) ((i : I) → Ω[A i⁄R]) ((j : J) → B j)
      (((j : J) → Ω[B j⁄R]) × T) where
  d := LinearMap.pi fun i => (D R (A i)).toLinearMap.comp (LinearMap.proj i)
  e := (LinearMap.pi fun j => (D R (B j)).toLinearMap.comp (LinearMap.proj j)).prod δ
  r := coverDifference R A B left right
  s := (coverForms R A B left right).prod 0
  comm x := by
    refine Prod.ext ?_ (hδ x).symm
    funext j
    change KaehlerDifferential.map R R (A (left j)) (B j) (D R _ (x (left j))) -
      KaehlerDifferential.map R R (A (right j)) (B j) (D R _ (x (right j))) =
      D R (B j) (algebraMap (A (left j)) (B j) (x (left j)) -
        algebraMap (A (right j)) (B j) (x (right j)))
    rw [KaehlerDifferential.map_D,KaehlerDifferential.map_D,map_sub]

def coverTargetForms (Q : ∀ j, PDCoordinate R (B j)) :
    (((j : J) → ↥(pdNormalized (Q j).deriv)) × T) ≃ₗ[R] (((j : J) → Ω[B j⁄R]) × T) :=
  LinearEquiv.prodCongr (LinearEquiv.piCongrRight fun j => (Q j).forms) (LinearEquiv.refl R T)

def coverPDComparison (P : ∀ i, PDCoordinate R (A i)) (Q : ∀ j, PDCoordinate R (B j)) :
    ((coverSquare R A B T left right δ hδ).reindexForms
      (V := (((j : J) → ↥(pdNormalized (Q j).deriv)) × T))
      (U := ((i : I) → ↥(pdNormalized (P i).deriv)))
      (LinearEquiv.piCongrRight fun i => (P i).forms)
      (coverTargetForms R B T Q)).H1 ≃ₗ[R] (coverSquare R A B T left right δ hδ).H1 :=
  ChartSquare.compare (ChartSquare.reindexComparison _ _ _)

end
end Q484.Crystal



