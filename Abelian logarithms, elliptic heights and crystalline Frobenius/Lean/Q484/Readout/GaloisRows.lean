import Q484.Readout.GaloisOrdered
import Q484.Readout.Residue

namespace Q484.Readout

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (hd : ℓ ∣ N) (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

theorem galLetter_rows (g : G) (x : ℕ) (w : I → ZMod N) (S : I → I → ZMod N) :
    ∃ w' : I → ZMod N, ∃ S' : I → I → ZMod N,
      g • (x • Q + label w) = x • Q + label w' ∧
      (∀ j, g • label (S j) = label (S' j)) ∧
      galLetter hd label hinj honto Q hQ g (residueRow hd x w S) = residueRow hd x w' S' := by
  refine ⟨torsionAction label hinj honto g w + x • shiftLabel label honto Q hQ g,
    fun j => torsionAction label hinj honto g (S j), ?_,
    fun j => (label_torsionAction label hinj honto g (S j)).symm, ?_⟩
  · rw [smul_add, smul_comm g x, map_add, map_nsmul, label_torsionAction,
      label_shiftLabel, smul_sub]
    abel
  · let r := ZMod.castHom hd (ZMod ℓ)
    change galLetter hd label hinj honto Q hQ g
      (blockColumns ((x : ZMod ℓ), (fun i => r (w i)), fun j i => r (S j i))) = _
    rw [galLetter, affineAction_apply]
    have hw : galLinear hd label hinj honto g (fun i => r (w i)) +
        (x : ZMod ℓ) • galShift hd label honto Q hQ g =
        fun i => r ((torsionAction label hinj honto g w +
          x • shiftLabel label honto Q hQ g) i) := by
      unfold galLinear galShift
      rw [reduceLabel_apply]
      funext i
      change r (torsionAction label hinj honto g w i) +
        (x : ZMod ℓ) * r (shiftLabel label honto Q hQ g i) =
        r (torsionAction label hinj honto g w i + x • shiftLabel label honto Q hQ g i)
      rw [map_add, map_nsmul, nsmul_eq_mul]
    rw [hw]
    have hs (j : I) : galLinear hd label hinj honto g (fun i => r (S j i)) =
        fun i => r (torsionAction label hinj honto g (S j) i) :=
      reduceLabel_apply hd _ _
    rw [funext hs]
    rfl

end Q484.Readout


