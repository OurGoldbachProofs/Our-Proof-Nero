import Q484.Crystal.CechCone

namespace Q484.Crystal.CechDouble
noncomputable section
variable {R : Type*} [CommRing R] {V : ℕ → ℕ → Type*}
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  (T : CechDouble R V)

/-- Row zero is the augmented source, so its horizontal differential
in the cone is the negative of the original Čech differential. -/
def sourceD (i : ℕ) := -T.h i 0

theorem sourceSquare (x : V 0 0) : T.sourceD 1 (T.sourceD 0 x) = 0 := by
  simp [sourceD, T.hh]

def targetD : V 0 1 →ₗ[R] (V 1 1 × V 0 2) :=
  (T.h 0 1).prod (T.v 0 1)

def targetNext : (V 1 1 × V 0 2) →ₗ[R] (V 2 1 × V 1 2 × V 0 3) where
  toFun y := (T.h 1 1 y.1, T.v 1 1 y.1 + T.h 0 2 y.2, T.v 0 2 y.2)
  map_add' x y := by simp [add_add_add_comm]
  map_smul' r y := by simp [smul_add]

theorem targetSquare (x : V 0 1) : T.targetNext (T.targetD x) = 0 := by
  change (T.h 1 1 (T.h 0 1 x), T.v 1 1 (T.h 0 1 x) + T.h 0 2 (T.v 0 1 x),
    T.v 0 2 (T.v 0 1 x)) = 0
  rw [T.hh, T.anti, T.vv]
  rfl

def augmentOne : V 1 0 →ₗ[R] (V 1 1 × V 0 2) := (T.v 1 0).prod 0

def augmentTwo : V 2 0 →ₗ[R] (V 2 1 × V 1 2 × V 0 3) := (T.v 2 0).prod 0

theorem augmentCommute (i : ℕ) (x : V i 0) :
    T.v (i+1) 0 (T.sourceD i x) = T.h i 1 (T.v i 0 x) := by
  rw [sourceD, LinearMap.neg_apply, map_neg]
  exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans (T.anti i 0 x))

/-- The shifted cone of the augmentation is the total complex, by
swapping the source coordinate with the target block in each degree. -/
def augmentedComparison
    (lift₀₁ : ∀ z, T.v 0 1 z = 0 → ∃ x, T.v 0 0 x = z)
    (inj₁₀ : ∀ y, T.v 1 0 y = 0 → y = 0)
    (lift₀₂ : ∀ z, T.v 0 2 z = 0 → ∃ b, T.v 0 1 b = z)
    (lift₁₁ : ∀ y, T.v 1 1 y = 0 → ∃ a, T.v 1 0 a = y)
    (inj₂₀ : ∀ x, T.v 2 0 x = 0 → x = 0) :
    (LinearMap.ker (T.sourceD 1) ⧸ cechBoundaries (T.sourceD 0) (T.sourceD 1)
      T.sourceSquare) ≃ₗ[R]
    (LinearMap.ker T.targetNext ⧸ cechBoundaries T.targetD T.targetNext T.targetSquare) := by
  refine T.coneComparison (T.sourceD 0) (T.sourceD 1) T.targetD T.targetNext
    T.sourceSquare T.targetSquare (T.v 0 0) T.augmentOne T.augmentTwo ?_ ?_
    (T.sourceD 2) (LinearEquiv.refl R _) (LinearEquiv.prodComm R _ _)
    (LinearEquiv.prodComm R _ _) (LinearEquiv.prodComm R _ _).toLinearMap
    ?_ ?_ ?_ lift₀₁ inj₁₀ lift₀₂ lift₁₁ inj₂₀
  · intro x
    exact Prod.ext (T.augmentCommute 0 x) (T.vv 0 0 x).symm
  · intro x
    change (T.v 2 0 (T.sourceD 1 x), (0 : V 1 2), (0 : V 0 3)) =
      (T.h 1 1 (T.v 1 0 x), T.v 1 1 (T.v 1 0 x) + T.h 0 2 0, T.v 0 2 0)
    rw [T.augmentCommute, T.vv, map_zero, map_zero, add_zero]
  · intro x
    change (-(-T.h 0 0 x), T.v 0 0 x) = (T.h 0 0 x, T.v 0 0 x)
    rw [neg_neg]
  · intro a b
    change (-(-T.h 1 0 b), T.h 0 1 a + T.v 1 0 b, T.v 0 1 a + 0) =
      (T.h 1 0 b, T.v 1 0 b + T.h 0 1 a, T.v 0 1 a)
    rw [neg_neg, add_zero, add_comm (T.h 0 1 a) (T.v 1 0 b)]
  · intro y c
    change (-(-T.h 2 0 c), T.h 1 1 y.1 + T.v 2 0 c,
      (T.v 1 1 y.1 + T.h 0 2 y.2) + 0, T.v 0 2 y.2 + 0) =
      (T.h 2 0 c, T.v 2 0 c + T.h 1 1 y.1,
        T.v 1 1 y.1 + T.h 0 2 y.2, T.v 0 2 y.2)
    rw [neg_neg, add_zero, add_zero, add_comm (T.h 1 1 y.1) (T.v 2 0 c)]

end
end Q484.Crystal.CechDouble
