import Q473Plus.Surface.BracketIndex

namespace Q473Plus.Surface
variable {R : Type*} [CommRing R]

/-- In the coordinates (A,B,C,E), the ordered pairs are (A,C) and (B,E).
Here e inverts the norm of v+wω and f inverts D. -/
def frameMap (D v w e f : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun X := ![v*X 0+D*w*X 1,e*(v*X 2-D*w*f*X 3),
    w*X 0+v*X 1,e*(v*f*X 3-w*X 2)]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

def frameCoords (D v w e : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun X := ![e*(v*X 0-D*w*X 2),e*(v*X 2-w*X 0),
    v*X 1+D*w*X 3,D*(w*X 1+v*X 3)]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

theorem frame_left (D v w e f : R) (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1)
    (X : Fin 4 → R) : frameCoords D v w e (frameMap D v w e f X) = X := by
  funext i
  fin_cases i <;> simp [frameCoords,frameMap]
  · linear_combination X 0*he
  · linear_combination X 1*he
  · linear_combination X 2*he
  · linear_combination D*f*X 3*he + X 3*hf

theorem frame_right (D v w e f : R) (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1)
    (X : Fin 4 → R) : frameMap D v w e f (frameCoords D v w e X) = X := by
  funext i
  fin_cases i <;> simp [frameCoords,frameMap]
  · linear_combination X 0*he
  · linear_combination X 1*he - e*D*w*(w*X 1+v*X 3)*hf
  · linear_combination X 2*he
  · linear_combination X 3*he + e*v*(w*X 1+v*X 3)*hf

def frameScale (t : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun X := ![X 0,t^2*X 1,t^4*X 2,t^2*X 3]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

def surfaceFrame (D t v w e f : R) := (frameMap D v w e f).comp (frameScale t)

theorem surfaceFrame_range (D t v w e f : R)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) :
    LinearMap.range (surfaceFrame D t v w e f) = surfaceP D t v w := by
  ext X
  rw [surfaceP_iff D t v w (isUnit_iff_exists_inv.mpr ⟨e,he⟩)]
  constructor
  · rintro ⟨Y,rfl⟩
    refine ⟨⟨(v^2-D*w^2)*Y 1,?_⟩,⟨e*(v^2-D*w^2)*Y 2,?_⟩,
      ⟨e*f*(v^2-D*w^2)*Y 3,?_⟩⟩ <;>
      simp [surfaceFrame,frameMap,frameScale] <;> ring
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩⟩
    refine ⟨![(frameCoords D v w e X) 0,e*A,B,D*C],?_⟩
    have h : frameScale t ![(frameCoords D v w e X) 0,e*A,B,D*C] =
        frameCoords D v w e X := by
      funext i
      fin_cases i <;> simp [frameScale,frameCoords,hA,hB,hC] <;> ring
    exact (congrArg (frameMap D v w e f) h).trans (frame_right D v w e f he hf X)

theorem surfaceFrame_inj [IsDomain R] (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) :
    Function.Injective (surfaceFrame D t v w e f) := by
  intro X Y h
  have hi : Function.Injective (frameMap D v w e f) :=
    Function.LeftInverse.injective (frame_left D v w e f he hf)
  have eXY : frameScale t X = frameScale t Y := hi h
  funext i
  fin_cases i
  · exact congrFun eXY 0
  · exact mul_left_cancel₀ (pow_ne_zero 2 ht) (congrFun eXY 1)
  · exact mul_left_cancel₀ (pow_ne_zero 4 ht) (congrFun eXY 2)
  · exact mul_left_cancel₀ (pow_ne_zero 2 ht) (congrFun eXY 3)

noncomputable def surfaceBasisEquiv [IsDomain R] (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) :
    (Fin 4 → R) ≃ₗ[R] surfaceP D t v w :=
  (LinearEquiv.ofInjective (surfaceFrame D t v w e f)
    (surfaceFrame_inj D t v w e f ht he hf)).trans
    (LinearEquiv.ofEq _ _ (surfaceFrame_range D t v w e f he hf))

theorem surfaceBasisEquiv_apply [IsDomain R] (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (X : Fin 4 → R) :
    (surfaceBasisEquiv D t v w e f ht he hf X).val = surfaceFrame D t v w e f X := rfl

end Q473Plus.Surface
