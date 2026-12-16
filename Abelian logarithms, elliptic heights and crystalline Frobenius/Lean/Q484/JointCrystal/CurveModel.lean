import Q484.Height.ColumnProduct
import Q484.Height.ColumnLinear
import Q484.JointCrystal.CurvePureDouble
import Q484.Height.WordReduction

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
variable {I A D Y G : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup D]
  [AddCommGroup Y] [Group G] [DistribMulAction G A] [DistribMulAction G D]
  [DistribMulAction G Y] (N : ℕ) [NeZero N]

def curveModelPure (β : killedBy N A ≃+ (ZMod N × ZMod N)) :
    Matrix (Fin 2) (Fin 2) (ZMod N) ≃ (Fin 2 → killedBy N A) where
  toFun X j := β.symm (X 0 j,X 1 j)
  invFun y := Matrix.of fun i j => if i = 0 then (β (y j)).1 else (β (y j)).2
  left_inv X := by
    ext i j
    fin_cases i <;> simp
  right_inv y := by
    funext j
    exact β.symm_apply_apply (y j)

theorem curveModelPure_act (β : killedBy N A ≃+ (ZMod N × ZMod N)) (g : G)
    (X : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    curveModelPure N β (pureBlock N β g X) =
      fun j => torsionTranslate N g (curveModelPure N β X j) := by
  funext j
  exact β.symm_apply_apply (torsionTranslate N g (β.symm (X 0 j,X 1 j)))

abbrev CurveModelPoints (N : ℕ) (P : Y) (D A : Type) [AddCommGroup D] [AddCommGroup A] :=
  MarkedDivision N P × (Fin 2 → killedBy N D) × (Fin 2 → killedBy N A)

variable (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : G, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ (ZMod N × ZMod N))
  (β : killedBy N A ≃+ (ZMod N × ZMod N))

def curveModelDecode :
    (Col I (PairIndex I) → ZMod N) ≃ CurveModelPoints N P D A :=
  (columnSplit I N).toEquiv.trans ((columnBasis N P Q hQ b).symm.prodCongr
    ((curveModelPure N β₀).prodCongr (curveModelPure N β)))

def curveModelTranslate (g : G) (y : CurveModelPoints N P D A) : CurveModelPoints N P D A :=
  (markedTranslate N P fixed g y.1, (fun j => torsionTranslate N g (y.2.1 j)),
    fun j => torsionTranslate N g (y.2.2 j))

theorem curveModelDecode_act (g : G) (x : Col I (PairIndex I) → ZMod N) :
    curveModelDecode N P Q hQ b β₀ β
      (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β) g x) =
    curveModelTranslate N P fixed g (curveModelDecode N P Q hQ b β₀ β x) := by
  let B := columnBasis N P Q hQ b
  let C := columnSplit I N
  change (B.symm (columnSplit I N (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β) g x)).1,
    curveModelPure N β₀ (columnSplit I N (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β) g x)).2.1,
    curveModelPure N β (columnSplit I N (columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β) g x)).2.2) = _
  rw [columnProduct_split, doublePure_apply]
  exact Prod.ext (B.symm_apply_apply (markedTranslate N P fixed g (B.symm (C x).1)))
    (Prod.ext (curveModelPure_act N β₀ g (C x).2.1) (curveModelPure_act N β g (C x).2.2))

end
end Q484.JointCrystal
