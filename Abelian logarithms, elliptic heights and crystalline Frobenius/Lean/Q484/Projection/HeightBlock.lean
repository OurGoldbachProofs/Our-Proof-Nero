import Q484.Readout.GridTube

namespace Q484.Projection
open Q484.Readout

theorem heightBlock {G : Type} [AddCommGroup G] {n N : ℕ} [NeZero N]
    (Q R : G) (label : (Fin n → ZMod N) →+ G) (x : FullGrid (Fin n) N)
    (h : N • Q = R) (j : Option (Fin n)) :
    ∃ m : ℕ, m ≤ N ∧ N • gridBlock Q label x j = m • R := by
  have torsion (v : Fin n → ZMod N) : N • label v = 0 := by
    have hv : N • v = 0 := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [← map_nsmul label, hv, map_zero]
  cases j with
  | none =>
    refine ⟨x.1.val, x.1.isLt.le, ?_⟩
    rw [gridBlock, smul_add, torsion, add_zero, smul_comm N x.1.val Q, h]
  | some i =>
    refine ⟨0, Nat.zero_le N, ?_⟩
    rw [gridBlock, torsion, zero_smul]

end Q484.Projection
