import Q473Plus.TateReduction

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def levelPair (E : LayerCoordinates p I X) (n : ℕ) (hn : 0 < n)
    (v : I → ℤ_[p]) (x : killedBy X p n) : ZMod (p^n) :=
  ∑ i, PadicInt.toZModPow n (v i) * E.coord n hn x i

theorem transpose_pair (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (n : ℕ) (hn : 0 < n) (v : J → ℤ_[p]) (x : killedBy X p n) :
    levelPair E n hn ((tateMatrix E F f).transpose.mulVec v) x =
      levelPair F n hn v (mapKilled f p n x) := by
  unfold levelPair
  rw [← tateMatrix_reduce E F f n hn x]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
    Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Q473Plus

