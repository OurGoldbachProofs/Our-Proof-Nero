import Q484.SignedFull.CommonField
import Q484.Signed.SigmaBernardiIsogeny

namespace Q484.Signed
open Q484.Crystal
open scoped Matrix

variable {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- The same geometric maps as in the Bernardi height comparison.
The dual pullback formula uses the order of the actual kernel. -/
theorem cm_isogeny_common_field {I : Type*} (F : Subfield K)
    (E : I → WeierstrassCurve K) (E' : WeierstrassCurve K)
    (f : ∀ i, SigmaBernardiIsogeny (E i) E' F)
    (σ : ∀ i, SigmaBernardiIsogeny (E i) E' F → SigmaBernardiIsogeny (E i) E' F)
    (pull dual : ∀ i, SigmaBernardiIsogeny (E i) E' F → Matrix (Fin 2) (Fin 2) F)
    (hdual : ∀ i g, dual i g * pull i g = (@Fintype.card _ g.kernel : F) • 1)
    (T : M₂) (Ti : I → M₂)
    (nat : ∀ i g, ∀ v : Fin 2 → K,
      (algebraMap F K).mapMatrix (pull i g) *ᵥ (T *ᵥ v) =
      Ti i *ᵥ ((algebraMap F K).mapMatrix (pull i (σ i g)) *ᵥ v))
    (J P Q Dσ : M₂) {a b : K} (hab : a ≠ b)
    (conj : Dσ = !![a,0;0,b] ∨ Dσ = !![b,0;0,a])
    (cmNat : ∀ v : Fin 2 → K, !![a,0;0,b] *ᵥ (J *ᵥ v) = J *ᵥ (Dσ *ᵥ v))
    (htr : J.trace ∈ (⊥ : IntermediateField F K))
    (hd : J.det ∈ (⊥ : IntermediateField F K)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (ht : T = Q * J * P) :
    (∀ i, matrixField F T = matrixField F (Ti i)) ∧
    Algebra.trdeg F (matrixField F T) ≤ 1 ∧
    Algebra.trdeg F (algebraicClosure (matrixField F T) K) ≤ 1 := by
  refine cm_common_geometric F f σ pull dual (fun _ g => (@Fintype.card _ g.kernel : F))
    ?_ hdual T Ti nat J P Q Dσ hab conj cmNat htr hd hne hp hq ht
  intro i g
  letI := g.kernel
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos (α := g.φ.ker)).ne'

end Q484.Signed
