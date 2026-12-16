import Q484.Height.ColumnReduction

namespace Q484.Height
open Q484.Crystal

variable {E I G : Type} [AddCommGroup E] [LinearOrder I] [Group G]
  [DistribMulAction G E] (N : ℕ) (n : ℤ) (R Q : E) (hQ : N • Q = R)
  (hs : N • (n • Q) = n • R) (b : killedBy N E ≃+ TorsionCoords I N)

def columnScaleMap : E →+ E where
  toFun y := n • y
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

theorem columnScale_coordinates (y : MarkedDivision N R) :
    markedCoordinates N (n • R) (n • Q) hs
      (markedBaseChange N (columnScaleMap n) R y) =
      ((markedCoordinates N R Q hQ y).1, n • (markedCoordinates N R Q hQ y).2) := by
  refine Quotient.inductionOn y ?_
  intro a
  refine Prod.ext rfl (Subtype.ext ?_)
  change n • a.2.val - a.1 • (n • Q) = n • (a.2.val - a.1 • Q)
  rw [smul_sub, smul_comm n a.1]

theorem columnEncode_scale (x : Col I (PairIndex I) → ZMod N) :
    columnEncode n (n • R) (n • Q) hs b x =
      markedBaseChange N (columnScaleMap n) R (columnEncode 1 R Q hQ b x) := by
  apply (markedCoordinates N (n • R) (n • Q) hs).injective
  rw [columnScale_coordinates N n R Q hQ hs]
  unfold columnEncode
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← map_zsmul]
  refine Prod.ext rfl (congrArg b.symm ?_)
  refine Prod.ext ?_ ?_
  · funext i
    apply Prod.ext <;> simp [zsmul_eq_mul] <;> ring
  · funext a
    simp [zsmul_eq_mul]
    <;> ring

theorem columnEncode_scale_action
    (fixed : ∀ g : G, g • R = R) (fixed' : ∀ g : G, g • (n • R) = n • R)
    (g : G) (x x' : Col I (PairIndex I) → ZMod N)
    (act : columnEncode 1 R Q hQ b x' =
      markedTranslate N R fixed g (columnEncode 1 R Q hQ b x)) :
    columnEncode n (n • R) (n • Q) hs b x' =
      markedTranslate N (n • R) fixed' g (columnEncode n (n • R) (n • Q) hs b x) := by
  rw [columnEncode_scale N n R Q hQ hs b x', columnEncode_scale N n R Q hQ hs b x, act]
  exact markedBaseChange_action N (columnScaleMap n) R g g fixed fixed'
    (fun y => (smul_comm g n y).symm) _

end Q484.Height
