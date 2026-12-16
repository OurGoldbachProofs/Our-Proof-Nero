import Q484.Height.ColumnLinear
import Q484.Height.ColumnProduct

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 2000000

variable {I E : Type} [LinearOrder I] [AddCommGroup E] (N : ℕ) [NeZero N]
  (P Q R : E) (hQ : N • Q = P) (hR : N • R = P)
  (b c : killedBy N E ≃+ TorsionCoords I N)

theorem curveBoxRelabel_formula (x : MOneCoords I (ZMod N)) :
    columnBasis N P R hR c ((columnBasis N P Q hQ b).symm x) =
      (x.1, c (b.symm x.2) +
        x.1 • c ⟨Q-R, by change N • (Q-R) = 0; rw [smul_sub, hQ, hR, sub_self]⟩) := by
  let δ : killedBy N E := ⟨Q-R, by change N • (Q-R) = 0; rw [smul_sub, hQ, hR, sub_self]⟩
  obtain ⟨y, rfl⟩ := (columnBasis N P Q hQ b).surjective x
  rw [Equiv.symm_apply_apply]
  refine Quotient.inductionOn y ?_
  intro a
  have he : (markedRepCoordinates N P R hR a).2 =
      (markedRepCoordinates N P Q hQ a).2 + a.1 • δ := by
    apply Subtype.ext
    change a.2.val - a.1 • R = a.2.val - a.1 • Q + a.1 • (Q-R)
    rw [smul_sub]
    abel
  change ((a.1 : ZMod N), c (markedRepCoordinates N P R hR a).2) =
    ((a.1 : ZMod N), c (b.symm (b (markedRepCoordinates N P Q hQ a).2)) +
      (a.1 : ZMod N) • c δ)
  rw [he, map_add, map_zsmul, b.symm_apply_apply, Int.cast_smul_eq_zsmul]

def curveBoxRelabel :
    MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N) :=
  let f := (columnBasis N P Q hQ b).symm.trans (columnBasis N P R hR c)
  let a := AddMonoidHom.mk' f (by
    intro x y
    simp only [f, Equiv.trans_apply, curveBoxRelabel_formula, Prod.fst_add,
      Prod.snd_add, map_add, add_smul, Prod.mk_add_mk]
    congr 1
    abel)
  { toEquiv := f
    map_add' := a.map_add
    map_smul' := (a.toZModLinearMap N).map_smul }

def curveBoxRelabelAll (u : PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)) :
    CoordinateAut (Col I (PairIndex I)) N :=
  (columnSplit I N).trans (((curveBoxRelabel N P Q R hQ hR b c).prodCongr u).trans
    (columnSplit I N).symm)

theorem curveBoxRelabelAll_spec (u : PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N))
    (x : Col I (PairIndex I) → ZMod N) :
    columnSplit I N (curveBoxRelabelAll N P Q R hQ hR b c u x) =
      (columnBasis N P R hR c ((columnBasis N P Q hQ b).symm (columnSplit I N x).1),
       u (columnSplit I N x).2) :=
  (columnSplit I N).apply_symm_apply _

end
end Q484.JointCrystal
