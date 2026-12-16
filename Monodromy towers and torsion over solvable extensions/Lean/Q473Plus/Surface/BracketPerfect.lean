import Q473Plus.Surface.BracketFrame

namespace Q473Plus.Surface
variable {R : Type*} [CommRing R]

def surfaceTrace (D : R) (X Y : Fin 4 → R) : R :=
  2*((X 0*Y 1+D*X 2*Y 3)-(Y 0*X 1+D*Y 2*X 3))

def standardPair (X Y : Fin 4 → R) : R :=
  (X 0*Y 2+X 1*Y 3)-(Y 0*X 2+Y 1*X 3)

theorem frame_pair (D v w e f : R)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (X Y : Fin 4 → R) :
    frameMap D v w e f X 0 * frameMap D v w e f Y 1 +
      D * frameMap D v w e f X 2 * frameMap D v w e f Y 3 =
      X 0*Y 2+X 1*Y 3 := by
  simp [frameMap]
  linear_combination (X 0*Y 2+D*f*X 1*Y 3)*he + X 1*Y 3*hf

theorem surfaceFrame_pair (D t v w e f : R)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (X Y : Fin 4 → R) :
    surfaceTrace D (surfaceFrame D t v w e f X) (surfaceFrame D t v w e f Y) =
      t^4*(2*standardPair X Y) := by
  simp only [surfaceTrace,surfaceFrame,LinearMap.comp_apply,frame_pair D v w e f he hf]
  simp [frameScale,standardPair]
  ring

def standardDual (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun X Y => 2*standardPair X Y)
    (by intros; simp [standardPair]; ring)
    (by intros; simp [standardPair]; ring)
    (by intros; simp [standardPair]; ring)
    (by intros; simp [standardPair]; ring)

theorem standardDual_bijective (h₂ : IsUnit (2 : R)) :
    Function.Bijective (standardDual R) := by
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp h₂
  let E₀ : Fin 4 → R := ![1,0,0,0]
  let E₁ : Fin 4 → R := ![0,1,0,0]
  let E₂ : Fin 4 → R := ![0,0,1,0]
  let E₃ : Fin 4 → R := ![0,0,0,1]
  let recover := fun F : (Fin 4 → R) →ₗ[R] R =>
    ![q*F E₂,q*F E₃,-q*F E₀,-q*F E₁]
  have left (X : Fin 4 → R) : recover (standardDual R X) = X := by
    funext i
    fin_cases i <;> simp [recover,standardDual,standardPair,E₀,E₁,E₂,E₃]
    · linear_combination X 0*hq
    · linear_combination X 1*hq
    · linear_combination X 2*hq
    · linear_combination X 3*hq
  refine ⟨Function.LeftInverse.injective left,?_⟩
  intro F
  refine ⟨recover F,?_⟩
  apply LinearMap.ext
  intro X
  have expand : X 0 • E₀ + X 1 • E₁ + X 2 • E₂ + X 3 • E₃ = X := by
    funext i
    fin_cases i <;> simp [E₀,E₁,E₂,E₃]
  have eq := congrArg F expand
  simp only [map_add,map_smul,smul_eq_mul] at eq
  change 2*standardPair (recover F) X = F X
  rw [← eq]
  simp [standardPair,recover]
  linear_combination (X 0*F E₀+X 1*F E₁+X 2*F E₂+X 3*F E₃)*hq

variable [IsDomain R]

noncomputable def normalizedTrace (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) :
    surfaceP D t v w →ₗ[R] surfaceP D t v w →ₗ[R] R :=
  let E := (surfaceBasisEquiv D t v w e f ht he hf).symm.toLinearMap
  LinearMap.mk₂ R (fun X Y => standardDual R (E X) (E Y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem normalizedTrace_spec (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (X Y : surfaceP D t v w) :
    surfaceTrace D X.val Y.val = t^4 * normalizedTrace D t v w e f ht he hf X Y := by
  let E := surfaceBasisEquiv D t v w e f ht he hf
  change surfaceTrace D X.val Y.val = t^4*(2*standardPair (E.symm X) (E.symm Y))
  have H := surfaceFrame_pair D t v w e f he hf (E.symm X) (E.symm Y)
  change surfaceTrace D (E (E.symm X)).val (E (E.symm Y)).val = _ at H
  simpa using H

theorem normalizedTrace_alt (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (X : surfaceP D t v w) :
    normalizedTrace D t v w e f ht he hf X X = 0 := by
  let E := surfaceBasisEquiv D t v w e f ht he hf
  change 2*standardPair (E.symm X) (E.symm X) = 0
  simp [standardPair]

theorem normalizedTrace_perfect (D t v w e f : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (h₂ : IsUnit (2 : R)) :
    Function.Bijective (normalizedTrace D t v w e f ht he hf) := by
  let E := surfaceBasisEquiv D t v w e f ht he hf
  constructor
  · intro X Y h
    apply E.symm.injective
    apply (standardDual_bijective h₂).1
    apply LinearMap.ext
    intro Z
    have eZ := DFunLike.congr_fun h (E Z)
    change standardDual R (E.symm X) (E.symm (E Z)) =
      standardDual R (E.symm Y) (E.symm (E Z)) at eZ
    simpa using eZ
  · intro F
    obtain ⟨X,hX⟩ := (standardDual_bijective h₂).2 (F.comp E.toLinearMap)
    refine ⟨E X,?_⟩
    apply LinearMap.ext
    intro Y
    change standardDual R (E.symm (E X)) (E.symm Y) = F Y
    rw [E.symm_apply_apply,hX]
    simp

end Q473Plus.Surface
