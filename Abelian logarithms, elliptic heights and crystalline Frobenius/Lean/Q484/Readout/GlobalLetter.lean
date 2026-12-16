import Q484.Readout.CompositeAction
import Q484.Readout.GaloisOrdered
import Q484.Upper.Dual

namespace Q484.Readout
open Q484.Upper Q484.Stopping Q484.Main
noncomputable section

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

def globalLetter : G →* CoordinateAut (Letter I) N :=
  ringAffineAction (fun g : G => (torsionAction label hinj honto g).toZModLinearMap N)
    (shiftLabel label honto Q hQ)
    (by
      intro g h v
      apply hinj
      change label (torsionAction label hinj honto (g*h) v) =
        label (torsionAction label hinj honto g (torsionAction label hinj honto h v))
      rw [label_torsionAction, label_torsionAction, label_torsionAction, mul_smul])
    (by
      intro v
      apply hinj
      change label (torsionAction label hinj honto (1 : G) v) = label v
      rw [label_torsionAction, one_smul])
    (by
      intro g h
      apply hinj
      change label (shiftLabel label honto Q hQ (g*h)) =
        label (shiftLabel label honto Q hQ g +
          torsionAction label hinj honto g (shiftLabel label honto Q hQ h))
      rw [map_add, label_shiftLabel, label_shiftLabel, label_torsionAction, label_shiftLabel,
        mul_smul, smul_sub]
      abel)

theorem globalLetter_reduce :
    reduceRepresentation hd (globalLetter label hinj honto Q hQ) =
      galLetter hd label hinj honto Q hQ := by
  ext g z : 2
  obtain ⟨v, rfl⟩ := residueMap_surjective (Letter I) hd z
  change reduceAut hd (globalLetter label hinj honto Q hQ g) (residueMap _ hd v) = _
  rw [reduceAut_apply]
  obtain ⟨⟨x,w,S⟩, rfl⟩ := (ringColumns (I := I) (K := ZMod N)).surjective v
  let r := ZMod.castHom hd (ZMod ℓ)
  have hr (a : ZMod N) (v : I → ZMod N) (M : I → I → ZMod N) :
      residueMap (Letter I) hd (ringColumns (a, v, M)) =
        blockColumns (r a, (fun i => r (v i)), fun j i => r (M j i)) := by
    funext i
    rcases i with (_ | i | ij) <;> rfl
  rw [globalLetter, ringAffineAction_apply, hr, hr]
  change blockColumns (r x,
    (fun i => r ((torsionAction label hinj honto g w + x • shiftLabel label honto Q hQ g) i)),
    fun j i => r (torsionAction label hinj honto g (S j) i)) =
    galLetter hd label hinj honto Q hQ g
      (blockColumns (r x, (fun i => r (w i)), fun j i => r (S j i)))
  rw [galLetter, affineAction_apply]
  apply congrArg blockColumns
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (fun i => r ((torsionAction label hinj honto g w + x • shiftLabel label honto Q hQ g) i)) =
      galLinear hd label hinj honto g (fun i => r (w i)) + r x • galShift hd label honto Q hQ g
    unfold galLinear galShift
    rw [reduceLabel_apply]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, r]
  · funext j
    exact (reduceLabel_apply hd (torsionAction label hinj honto g) (S j)).symm

end
end Q484.Readout

