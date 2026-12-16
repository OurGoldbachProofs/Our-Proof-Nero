import Mathlib

namespace Q484.Readout

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {N ℓ : ℕ}

/-- Reduce the matrix of the additive endomorphism in the coordinate basis. -/
noncomputable def reduceLabel (hd : ℓ ∣ N) (f : (I → ZMod N) →+ (I → ZMod N)) :
    (I → ZMod ℓ) →ₗ[ZMod ℓ] (I → ZMod ℓ) :=
  ((LinearMap.toMatrix' (f.toZModLinearMap N)).map (ZMod.castHom hd (ZMod ℓ))).mulVecLin

theorem reduceLabel_apply (hd : ℓ ∣ N) (f : (I → ZMod N) →+ (I → ZMod N))
    (v : I → ZMod N) :
    reduceLabel hd f (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) =
      fun i => ZMod.castHom hd (ZMod ℓ) (f v i) := by
  let M := LinearMap.toMatrix' (f.toZModLinearMap N)
  let r := ZMod.castHom hd (ZMod ℓ)
  have h : M *ᵥ v = f v := LinearMap.toMatrix'_mulVec _ _
  funext i
  change (∑ j, r (M i j) * r (v j)) = r (f v i)
  rw [← h]
  change _ = r (∑ j, M i j * v j)
  rw [map_sum]
  simp only [map_mul]

end Q484.Readout
