import Q473Plus.Surface.BracketFull
import Q473Plus.Surface.BracketCoinvariants

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R]

def standardLie (N : Module.End R (Fin 4 → R)) : Prop :=
  ∀ X Y, standardPair (N X) Y + standardPair X (N Y) = 0

noncomputable def floorCoords {D t v w : R}
    (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w) :
    Module.End R (Fin 4 → R) :=
  E.symm.toLinearMap.comp ((t^4 • (LinearMap.id : Module.End R (Fin 4 → R))).codRestrict
    (surfaceP D t v w) (surfaceP_floor D t v w))

theorem floorCoords_apply {D t v w : R} (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w)
    (X : Fin 4 → R) : (E (floorCoords E X)).val = t^4 • X := by
  change (E (E.symm ⟨t^4 • X,surfaceP_floor D t v w X⟩)).val = _
  rw [E.apply_symm_apply]

theorem floorCoords_left {D t v w : R} (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w)
    (X : Fin 4 → R) : floorCoords E (E X).val = t^4 • X := by
  apply E.injective
  apply Subtype.ext
  rw [floorCoords_apply,map_smul]
  rfl

noncomputable def clearedAction {D t v w : R}
    (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w) (N : Module.End R (Fin 4 → R)) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.toLin'.symm ((frameEmbedding E).comp (N.comp (floorCoords E)))

theorem clearedAction_apply {D t v w : R}
    (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w) (N : Module.End R (Fin 4 → R))
    (X : Fin 4 → R) :
    clearedAction E N *ᵥ X = (E (N (floorCoords E X))).val := by
  rw [← Matrix.toLin'_apply,clearedAction,LinearEquiv.apply_symm_apply]
  rfl

theorem trace_scale_right (D r : R) (X Y : Fin 4 → R) :
    surfaceTrace D X (r • Y) = r*surfaceTrace D X Y := by
  simp [surfaceTrace]; ring

theorem trace_scale_left (D r : R) (X Y : Fin 4 → R) :
    surfaceTrace D (r • X) Y = r*surfaceTrace D X Y := by
  simp [surfaceTrace]; ring

theorem clearedAction_lie {D t v w : R} (ht : t ≠ 0)
    (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w)
    (pair : ∀ X Y, surfaceTrace D (E X).val (E Y).val = t^4*standardPair X Y)
    (N : Module.End R (Fin 4 → R)) (hN : standardLie N) :
    traceLie D (clearedAction E N) := by
  intro X Y
  apply mul_left_cancel₀ (pow_ne_zero 4 ht)
  rw [mul_add,mul_zero,← trace_scale_right,← trace_scale_left D (t^4) X,
    ← floorCoords_apply E Y,← floorCoords_apply E X,clearedAction_apply,clearedAction_apply,
    pair,pair,← mul_add,hN (floorCoords E X) (floorCoords E Y),mul_zero]

theorem clearedAction_transport {D t v w : R}
    (E : (Fin 4 → R) ≃ₗ[R] surfaceP D t v w)
    (N : Module.End R (Fin 4 → R)) (r : R) (X : Fin 4 → R) :
    (r • clearedAction E N) *ᵥ (E X).val = (E ((r*t^4) • N X)).val := by
  rw [smul_mulVec,clearedAction_apply,floorCoords_left,map_smul,map_smul,map_smul,mul_smul]
  rfl

theorem scaled_standard_lift (D c a b p v w e f q : R) (L j : ℕ)
    (hp : p ≠ 0) (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1)
    (hc : c ∣ p^L) (N : Module.End R (Fin 4 → R)) (hN : standardLie N) :
    let E := symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq
    ∃ M ∈ scaledF D (p^L) c a b p j,
      ∀ X, M *ᵥ (E X).val = (E (p^(j+6*L) • N X)).val := by
  let E := symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq
  have h := clearedAction_lie (pow_ne_zero L hp) E
    (symplecticBasis_pair D (p^L) v w e f q (pow_ne_zero L hp) he hf hq) N hN
  have mem := surface_contains_traceLie D (p^L) c a b
    (isUnit_iff_exists_inv.mpr ⟨q,hq⟩) (isUnit_iff_exists_inv.mpr ⟨f,hf⟩) hc h
  refine ⟨p^j • ((p^L)^2 • clearedAction E N),⟨_,mem,rfl⟩,?_⟩
  intro X
  change _ *ᵥ (E X).val = (E (p^(j+6*L) • N X)).val
  rw [smul_smul,clearedAction_transport E N,← pow_mul,← pow_mul,← pow_add,← pow_add,
    show j+L*2+L*4=j+6*L by omega]

end Q473Plus.Surface
