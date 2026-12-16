import Q484.Readout.GaloisLabels
import Q484.Readout.AffineAction
import Q484.Readout.OrderedTensor
import Q484.Main.IntegerShear

namespace Q484.Readout
open Q484.Main
noncomputable section

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

def galLetter : G →* ((Letter I → ZMod ℓ) ≃ₗ[ZMod ℓ] (Letter I → ZMod ℓ)) :=
  affineAction (galLinear hd label hinj honto) (galShift hd label honto Q hQ)
    (galLinear_mul hd label hinj honto) (galLinear_one hd label hinj honto)
    (galShift_mul hd label hinj honto Q hQ)

def galOrdered (k : ℕ) : G →*
    (((Fin k → Letter I) → ZMod ℓ) ≃ₗ[ZMod ℓ] ((Fin k → Letter I) → ZMod ℓ)) :=
  (orderedTensor (ZMod ℓ) (Letter I) k).comp (galLetter hd label hinj honto Q hQ)

theorem galOrdered_shear (g : G) (v : I → ZMod N)
    (fixed : ∀ w, g • label w = label w) (move : g • Q - Q = label v)
    (b : I → ℤ) (red : (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = fun i => (b i : ZMod ℓ))
    (k : ℕ) (z : (Fin k → Letter I) → ZMod ℓ) :
    galOrdered hd label hinj honto Q hQ k g z =
      ((intTensorShear k b).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  have ht : galShift hd label honto Q hQ g = fun i => (b i : ZMod ℓ) := by
    have he : shiftLabel label honto Q hQ g = v :=
      hinj ((label_shiftLabel label honto Q hQ g).trans move)
    unfold galShift
    rw [he, red]
  have hg : galLetter hd label hinj honto Q hQ g = coordinateShear (fun i => (b i : ZMod ℓ)) :=
    affineAction_eq_shear _ _ _ _ _ _ _ (galLinear_fixed hd label hinj honto g fixed) ht
  rw [galOrdered, MonoidHom.comp_apply, hg, orderedTensor_apply, cast_tensor_matrix]

end
end Q484.Readout
