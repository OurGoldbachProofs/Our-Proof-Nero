import Q484.Readout.GlobalLetter
import Q484.Readout.Residue

namespace Q484.Readout
open Q484.Main Q484.Upper Q484.Stopping
noncomputable section

variable {N : ℕ} [NeZero N] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
  (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

def globalRow (x : ℕ) (w : I → ZMod N) (S : I → I → ZMod N) :
    Letter I → ZMod N := ringColumns ((x : ZMod N), w, S)

theorem globalRow_residue {ℓ : ℕ} [Fact ℓ.Prime] (hd : ℓ ∣ N)
    (x : ℕ) (w : I → ZMod N) (S : I → I → ZMod N) :
    residueMap (Letter I) hd (globalRow x w S) = residueRow hd x w S := by
  funext i
  rcases i with (_ | i | ij)
  · exact map_natCast (ZMod.castHom hd (ZMod ℓ)) x
  · rfl
  · rfl

theorem globalLetter_rows (g : G) (x : ℕ) (w : I → ZMod N) (S : I → I → ZMod N) :
    ∃ w' : I → ZMod N, ∃ S' : I → I → ZMod N,
      g • (x • Q + label w) = x • Q + label w' ∧
      (∀ j, g • label (S j) = label (S' j)) ∧
      globalLetter label hinj honto Q hQ g (globalRow x w S) = globalRow x w' S' := by
  refine ⟨torsionAction label hinj honto g w + x • shiftLabel label honto Q hQ g,
    fun j => torsionAction label hinj honto g (S j), ?_,
    fun j => (label_torsionAction label hinj honto g (S j)).symm, ?_⟩
  · rw [smul_add, smul_comm g x, map_add, map_nsmul, label_torsionAction,
      label_shiftLabel, smul_sub]
    abel
  · rw [globalRow, globalLetter, ringAffineAction_apply, Nat.cast_smul_eq_nsmul]
    rfl

end
end Q484.Readout

