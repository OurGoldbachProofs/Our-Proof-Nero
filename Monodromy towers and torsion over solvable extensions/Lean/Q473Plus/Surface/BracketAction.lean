import Q473Plus.Surface.BracketPerfect
import Q473Plus.Surface.BracketSmall

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R]

def pairScale (r : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun X := ![X 0,X 1,r*X 2,r*X 3]
  map_add' := by intros; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; funext i; fin_cases i <;> simp <;> ring

theorem pairScale_cancel (r s : R) (h : r*s = 1) (X : Fin 4 → R) :
    pairScale r (pairScale s X) = X := by
  funext i
  fin_cases i <;> simp [pairScale,← mul_assoc,h]

def pairEquiv (q : R) (hq : 2*q = 1) : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) :=
  { pairScale q with
    invFun := pairScale 2
    left_inv := pairScale_cancel 2 q hq
    right_inv := pairScale_cancel q 2 ((mul_comm q 2).trans hq) }

theorem pairEquiv_standard (q : R) (hq : 2*q = 1) (X Y : Fin 4 → R) :
    2*standardPair (pairEquiv q hq X) (pairEquiv q hq Y) = standardPair X Y := by
  simp [standardPair,pairEquiv,pairScale]
  linear_combination (X 0*Y 2+X 1*Y 3-(Y 0*X 2+Y 1*X 3))*hq

theorem surfaceTrace_lie (D t c a b : R) {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ surfaceF D t c a b) (X Y : Fin 4 → R) :
    surfaceTrace D (M *ᵥ X) Y + surfaceTrace D X (M *ᵥ Y) = 0 := by
  induction hM using Submodule.span_induction with
  | zero => simp [surfaceTrace]
  | add A B _ _ ih jh =>
    rw [add_mulVec,add_mulVec]
    simp only [surfaceTrace,Pi.add_apply] at *
    linear_combination ih + jh
  | smul r A _ ih =>
    rw [smul_mulVec,smul_mulVec]
    simp only [surfaceTrace,Pi.smul_apply,smul_eq_mul] at *
    linear_combination r*ih
  | mem M h =>
    rcases h with ⟨k,u,s,i,j,l,rfl⟩ | ⟨i,j,l,s,rfl⟩
    · generalize a*k+t^2*u = U
      generalize b*k+t^2*s = V
      simp [surfaceTrace,linMat,mulVec,dotProduct,Fin.sum_univ_four]
      ring
    · rw [smul_mulVec,smul_mulVec]
      simp [surfaceTrace,semiMat,mulVec,dotProduct,Fin.sum_univ_four]
      ring

variable [IsDomain R]

noncomputable def symplecticBasis (D t v w e f q : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) :
    (Fin 4 → R) ≃ₗ[R] surfaceP D t v w :=
  (pairEquiv q hq).trans (surfaceBasisEquiv D t v w e f ht he hf)

theorem symplecticBasis_pair (D t v w e f q : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (X Y : Fin 4 → R) :
    surfaceTrace D (symplecticBasis D t v w e f q ht he hf hq X).val
      (symplecticBasis D t v w e f q ht he hf hq Y).val = t^4*standardPair X Y := by
  exact (surfaceFrame_pair D t v w e f he hf (pairEquiv q hq X) (pairEquiv q hq Y)).trans
    (congrArg (t^4*·) (pairEquiv_standard q hq X Y))

noncomputable def frameAction {P : Submodule R (Fin 4 → R)}
    (E : (Fin 4 → R) ≃ₗ[R] P) (M : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ x : P, M *ᵥ x.val ∈ P) : Module.End R (Fin 4 → R) :=
  E.symm.toLinearMap.comp
    (((Matrix.toLin' M).comp P.subtype).codRestrict P h |>.comp E.toLinearMap)

theorem frameAction_eq {P : Submodule R (Fin 4 → R)}
    (E : (Fin 4 → R) ≃ₗ[R] P) (M : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ x : P, M *ᵥ x.val ∈ P) (X : Fin 4 → R) :
    (E (frameAction E M h X)).val = M *ᵥ (E X).val := by
  change (E (E.symm ⟨M *ᵥ (E X).val,h (E X)⟩)).val = _
  rw [E.apply_symm_apply]

theorem frameAction_lie (D t c a b v w e f q : R) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1)
    {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ surfaceF D t c a b)
    (h : ∀ x : surfaceP D t v w, M *ᵥ x.val ∈ surfaceP D t v w)
    (X Y : Fin 4 → R) :
    let E := symplecticBasis D t v w e f q ht he hf hq
    standardPair (frameAction E M h X) Y + standardPair X (frameAction E M h Y) = 0 := by
  let E := symplecticBasis D t v w e f q ht he hf hq
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 4 ht)
  rw [mul_add,mul_zero,← symplecticBasis_pair D t v w e f q ht he hf hq,
    ← symplecticBasis_pair D t v w e f q ht he hf hq,frameAction_eq,frameAction_eq]
  exact surfaceTrace_lie D t c a b hM (E X).val (E Y).val

theorem scaled_preserves (D c a b p v w : R) (L j : ℕ) (hj : 4*L ≤ j)
    {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ scaledF D (p^L) c a b p j)
    (X : surfaceP D (p^L) v w) :
    M *ᵥ X.val ∈ surfaceP D (p^L) v w := by
  simpa using scaled_surface_small D c a b p v w L j 0 (by omega) hM X.val

theorem scaled_frame_lie (D c a b p v w e f q : R) (L j : ℕ) (hj : 4*L ≤ j)
    (hp : p ≠ 0) (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1)
    {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ scaledF D (p^L) c a b p j)
    (X Y : Fin 4 → R) :
    let E := symplecticBasis D (p^L) v w e f q (pow_ne_zero L hp) he hf hq
    let h := scaled_preserves D c a b p v w L j hj hM
    standardPair (frameAction E M h X) Y + standardPair X (frameAction E M h Y) = 0 := by
  have hF : M ∈ surfaceF D (p^L) c a b := by
    obtain ⟨A,hA,rfl⟩ := hM
    exact Submodule.smul_mem _ (p^j) hA
  exact frameAction_lie D (p^L) c a b v w e f q (pow_ne_zero L hp) he hf hq hF
    (scaled_preserves D c a b p v w L j hj hM) X Y

end Q473Plus.Surface
