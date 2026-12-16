import Q484.Crystal.PDOverlapIso

namespace Q484.Crystal
open KaehlerDifferential
noncomputable section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

def pdPull (f : A →ₐ[R] B) : KaehlerDifferential R A →ₗ[R] KaehlerDifferential R B := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact (KaehlerDifferential.map R R A B).restrictScalars R

theorem pdPull_D (f : A →ₐ[R] B) (x : A) : pdPull f (D R A x) = D R B (f x) := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact KaehlerDifferential.map_D R R A B x

theorem pdPull_smul (f : A →ₐ[R] B) (x : A) (w : KaehlerDifferential R A) :
    pdPull f (x • w) = f x • pdPull f w := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact (map_smul (KaehlerDifferential.map R R A B) x w).trans (algebraMap_smul B x _).symm

theorem pdPull_inverse (e : A ≃ₐ[R] B) (w : KaehlerDifferential R A) :
    pdPull e.symm.toAlgHom (pdPull e.toAlgHom w) = w := by
  have hw : w ∈ Submodule.span A (Set.range (D R A)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [pdPull_D,pdPull_D]
    simp
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ h => rw [pdPull_smul,pdPull_smul,h]; simp

def pdFormsEquiv (e : A ≃ₐ[R] B) :
    KaehlerDifferential R A ≃ₗ[R] KaehlerDifferential R B where
  toLinearMap := pdPull e.toAlgHom
  invFun := pdPull e.symm.toAlgHom
  left_inv := pdPull_inverse e
  right_inv := pdPull_inverse e.symm

theorem pdFormsEquiv_D (e : A ≃ₐ[R] B) (x : A) :
    pdFormsEquiv e (D R A x) = D R B (e x) := pdPull_D e.toAlgHom x

theorem pdFormsEquiv_quotient (e : A ≃ₐ[R] B) (x y : A) (u z : B)
    (hx : e x = u * e y) (hy : z * e y = 1) :
    pdFormsEquiv e (D R A x) =
      e y • D R B u - (u * (e y)^2) • D R B z ∧
    pdFormsEquiv e (D R A y) = -((e y)^2 • D R B z) := by
  have h := congrArg (D R B) hy
  rw [Derivation.leibniz,Derivation.map_one_eq_zero] at h
  have hi : D R B (e y) = -((e y)^2 • D R B z) := by
    have he := congrArg (fun w : KaehlerDifferential R B => e y • w) h
    change e y • (z • D R B (e y) + e y • D R B z) = e y • (0 : KaehlerDifferential R B) at he
    rw [smul_add,smul_smul,smul_smul,mul_comm (e y) z,hy,one_smul,smul_zero,← sq] at he
    exact eq_neg_of_add_eq_zero_left he
  rw [pdFormsEquiv_D,pdFormsEquiv_D,hx,Derivation.leibniz,hi]
  constructor
  · module
  · rfl

end
end Q484.Crystal
