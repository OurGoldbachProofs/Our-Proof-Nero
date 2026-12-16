import Q484.JointCrystal.CurveBoxRelabel

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 1700000

variable {I E : Type} [LinearOrder I] [AddCommGroup E] (N : ℕ) [NeZero N]
  (P Q R : E) (hQ : N • Q = P) (hR : N • R = P)
  (b c : killedBy N E ≃+ TorsionCoords I N)
  (u : PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N))

def curveBoxAuxSplit (I : Type) [LinearOrder I] (N : ℕ) :
    (Col I (PairIndex I) → ZMod N) ≃ₗ[ZMod N]
      MOneCoords I (ZMod N) × PureCopies (ZMod N) where
  toEquiv := splitPureCopies I (ZMod N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def curveBoxAuxRelabel : CoordinateAut (Col I (PairIndex I)) N :=
  (columnSplit I N).trans (((curveBoxRelabel N P Q R hQ hR b c).prodCongr u).trans
    (curveBoxAuxSplit I N).symm)

theorem curveBoxAuxRelabel_spec (x : Col I (PairIndex I) → ZMod N) :
    let a := columnSplit I N x
    let δ : killedBy N E := ⟨Q-R, by change N • (Q-R) = 0; rw [smul_sub, hQ, hR, sub_self]⟩
    let y := curveBoxAuxRelabel N P Q R hQ hR b c u x
    splitPureCopies I (ZMod N) y =
      ((a.1.1, c (b.symm a.1.2) + a.1.1 • c δ), u a.2) := by
  intro a δ y
  have he : curveBoxAuxSplit I N y =
      (columnBasis N P R hR c ((columnBasis N P Q hQ b).symm a.1), u a.2) :=
    (curveBoxAuxSplit I N).apply_symm_apply _
  rw [curveBoxRelabel_formula] at he
  exact he

theorem curveBoxAuxRelabel_scalar (x : Col I (PairIndex I) → ZMod N) :
    curveBoxAuxRelabel N P Q R hQ hR b c u x .scalar = x .scalar :=
  congrArg (fun z : MOneCoords I (ZMod N) × PureCopies (ZMod N) => z.1.1)
    (curveBoxAuxRelabel_spec N P Q R hQ hR b c u x)

end
end Q484.JointCrystal
