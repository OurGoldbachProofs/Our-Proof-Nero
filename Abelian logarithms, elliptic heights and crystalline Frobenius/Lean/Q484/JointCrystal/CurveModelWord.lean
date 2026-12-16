import Q484.JointCrystal.CurveModel

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
variable {I A D Y G : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup D]
  [AddCommGroup Y] [Group G] [DistribMulAction G A] [DistribMulAction G D]
  [DistribMulAction G Y] (N : ℕ) [NeZero N]

variable (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : G, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ (ZMod N × ZMod N))
  (β : killedBy N A ≃+ (ZMod N × ZMod N))

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

def curveModelEntry (g : G) (i j : Col I (PairIndex I)) : ZMod N :=
  let C := curveModelDecode N P Q hQ b β₀ β
  C.symm (curveModelTranslate N P fixed g (C (Pi.single j 1))) i

theorem curveModelEntry_eq (g : G) (i j : Col I (PairIndex I)) :
    curveModelEntry N P Q hQ fixed b β₀ β g i j =
      LinearMap.toMatrix'
        ((columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β) g).toLinearMap) i j := by
  unfold curveModelEntry
  dsimp only
  rw [← curveModelDecode_act, Equiv.symm_apply_apply, LinearMap.toMatrix'_apply]
  rfl

def curveModelMatrix (k : ℕ) (g : G) :
    Matrix (MarkWord I (PairIndex I) k) (MarkWord I (PairIndex I) k) (ZMod N) :=
  Matrix.of fun i j => ∏ t, curveModelEntry N P Q hQ fixed b β₀ β g (i t) (j t)

theorem curveModelWord_act (k : ℕ) (g : G) (x : MarkWord I (PairIndex I) k → ZMod N) :
    wordRepresentation k (columnProduct (columnLinear N P Q hQ fixed b)
      (doublePure N β₀ β)) g x =
      (curveModelMatrix N P Q hQ fixed b β₀ β k g).mulVec x := by
  rw [wordRepresentation_apply]
  simp only [curveModelMatrix, curveModelEntry_eq]

theorem curveModelSubgroup (k : ℕ) (g : G)
    (S : AddSubgroup (MarkWord I (PairIndex I) k → ZMod N)) :
    S.map (wordRepresentation k (columnProduct (columnLinear N P Q hQ fixed b)
      (doublePure N β₀ β)) g).toAddEquiv.toAddMonoidHom =
    S.map (curveModelMatrix N P Q hQ fixed b β₀ β k g).mulVecLin.toAddMonoidHom := by
  congr 1

end
end Q484.JointCrystal
