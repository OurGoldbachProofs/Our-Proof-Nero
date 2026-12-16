import Q484.Signed.CMFrobenius
import Q484.Signed.Frobenius

namespace Q484.Signed
open Q484.Crystal
open scoped Matrix

variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- In the eigenbasis the CM map acts on the left of Frobenius,
while its arithmetic conjugate acts on the right. -/
theorem cm_eigen_naturality (J Dσ : M₂) (a b : L)
    (conj : Dσ = !![a,0;0,b] ∨ Dσ = !![b,0;0,a])
    (nat : ∀ v : Fin 2 → L, !![a,0;0,b] *ᵥ (J *ᵥ v) = J *ᵥ (Dσ *ᵥ v)) :
    J * !![a,0;0,b] = !![a,0;0,b] * J ∨ J * !![a,0;0,b] = !![b,0;0,a] * J := by
  have eq : !![a,0;0,b] * J = J * Dσ := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nat]
  rcases conj with rfl | rfl
  · exact Or.inl eq.symm
  · right
    have sum : !![b,0;0,a] = (a+b) • (1 : M₂) - !![a,0;0,b] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, add_comm]
    rw [sum, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at eq
    rw [sum, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, eq, sub_sub_cancel]

/-- The dual isogeny gives the inverse after division by its degree.
The two pullbacks need not coincide. -/
theorem cm_pullback_fields (F : Type*) [Field F] [Algebra F L]
    {I : Type*} {G : I → Type*} (f : ∀ i, G i) (σ : ∀ i, G i → G i)
    (pull dual : ∀ i, G i → Matrix (Fin 2) (Fin 2) F)
    (degree : ∀ i, G i → F) (hdeg : ∀ i g, degree i g ≠ 0)
    (hdual : ∀ i g, dual i g * pull i g = degree i g • 1)
    (T : M₂) (Ti : I → M₂)
    (nat : ∀ i g, ∀ v : Fin 2 → L,
      (algebraMap F L).mapMatrix (pull i g) *ᵥ (T *ᵥ v) =
      Ti i *ᵥ ((algebraMap F L).mapMatrix (pull i (σ i g)) *ᵥ v)) :
    ∀ i, matrixField F T = matrixField F (Ti i) := by
  have inv (i : I) (g : G i) : ((degree i g)⁻¹ • dual i g) * pull i g = 1 := by
    rw [Matrix.smul_mul, hdual, smul_smul, inv_mul_cancel₀ (hdeg i g), one_smul]
  let U (i : I) (g : G i) : (Matrix (Fin 2) (Fin 2) F)ˣ :=
    ⟨pull i g, (degree i g)⁻¹ • dual i g, mul_eq_one_comm.mp (inv i g), inv i g⟩
  intro i
  apply cmCommon (U i (f i)) (U i (σ i (f i))) T (Ti i)
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact nat i (f i) _

theorem cm_common_geometric (F : Type*) [Field F] [Algebra F L]
    {I : Type*} {G : I → Type*} (f : ∀ i, G i) (σ : ∀ i, G i → G i)
    (pull dual : ∀ i, G i → Matrix (Fin 2) (Fin 2) F)
    (degree : ∀ i, G i → F) (hdeg : ∀ i g, degree i g ≠ 0)
    (hdual : ∀ i g, dual i g * pull i g = degree i g • 1)
    (T : M₂) (Ti : I → M₂)
    (nat : ∀ i g, ∀ v : Fin 2 → L,
      (algebraMap F L).mapMatrix (pull i g) *ᵥ (T *ᵥ v) =
      Ti i *ᵥ ((algebraMap F L).mapMatrix (pull i (σ i g)) *ᵥ v))
    (J P Q Dσ : M₂) {a b : L} (hab : a ≠ b)
    (conj : Dσ = !![a,0;0,b] ∨ Dσ = !![b,0;0,a])
    (cmNat : ∀ v : Fin 2 → L, !![a,0;0,b] *ᵥ (J *ᵥ v) = J *ᵥ (Dσ *ᵥ v))
    (htr : J.trace ∈ (⊥ : IntermediateField F L))
    (hd : J.det ∈ (⊥ : IntermediateField F L)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (ht : T = Q * J * P) :
    (∀ i, matrixField F T = matrixField F (Ti i)) ∧
    Algebra.trdeg F (matrixField F T) ≤ 1 ∧
    Algebra.trdeg F (algebraicClosure (matrixField F T) L) ≤ 1 := by
  have h := cm_frobenius_trdeg F J P Q T hab
    (cm_eigen_naturality J Dσ a b conj cmNat) htr hd hne hp hq ht
  exact ⟨cm_pullback_fields F f σ pull dual degree hdeg hdual T Ti nat, h,
    cm_closure_trdeg _ h⟩

end Q484.Signed
