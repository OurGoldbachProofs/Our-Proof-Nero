import Q484.Readout.GlobalLetter
import Q484.Readout.GaloisOrdered
import Q484.Upper.Dual

namespace Q484.Readout
open Q484.Main Q484.Upper Q484.Stopping Matrix
noncomputable section

variable {N ℓ : ℕ} {I G : Type} [Fintype I] [DecidableEq I] [Group G]

theorem orderedTensor_reduce (hd : ℓ ∣ N) (ρ : G →* CoordinateAut I N) (k : ℕ) :
    reduceRepresentation hd ((orderedTensor (ZMod N) I k).comp ρ) =
      (orderedTensor (ZMod ℓ) I k).comp (reduceRepresentation hd ρ) := by
  apply MonoidHom.ext
  intro g
  have he (a b : I) :
      ZMod.castHom hd (ZMod ℓ) (LinearMap.toMatrix' (ρ g).toLinearMap a b) =
        LinearMap.toMatrix' ((reduceRepresentation hd ρ) g).toLinearMap a b := by
    have hs : residueMap I hd (Pi.single b 1) = Pi.single b 1 := by
      funext j
      change ZMod.castHom hd (ZMod ℓ) ((Pi.single b 1 : I → ZMod N) j) = _
      simp only [Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero]
    change residueMap I hd (ρ g (Pi.single b 1)) a =
      reduceAut hd (ρ g) (Pi.single b 1) a
    rw [← reduceAut_apply, hs]
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := residueMap_surjective _ hd y
  change reduceAut hd (orderedTensor (ZMod N) I k (ρ g)) (residueMap _ hd x) =
    orderedTensor (ZMod ℓ) I k (reduceRepresentation hd ρ g) (residueMap _ hd x)
  rw [reduceAut_apply, orderedTensor_apply, orderedTensor_apply, residue_mulVec]
  apply congrArg (fun A : Matrix (Fin k → I) (Fin k → I) (ZMod ℓ) =>
    A.mulVec (residueMap _ hd x))
  ext a b
  simp only [Matrix.map_apply, Matrix.of_apply, map_prod, he]

variable [NeZero N] [Fact ℓ.Prime] {E : Type} [AddCommGroup E] [DistribMulAction G E]
  (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

def globalOrdered (k : ℕ) : G →* CoordinateAut (Fin k → Letter I) N :=
  (orderedTensor (ZMod N) (Letter I) k).comp (globalLetter label hinj honto Q hQ)

theorem globalOrdered_reduce (k : ℕ) :
    reduceRepresentation hd (globalOrdered label hinj honto Q hQ k) =
      galOrdered hd label hinj honto Q hQ k := by
  unfold globalOrdered galOrdered
  rw [orderedTensor_reduce, globalLetter_reduce]

end
end Q484.Readout

