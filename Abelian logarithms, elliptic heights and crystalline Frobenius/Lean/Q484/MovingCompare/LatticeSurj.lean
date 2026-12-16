import Q484.MovingCompare.Spaces

namespace Q484.MovingCompare
open Q484.Stopping
variable {ι : Type} {W : Submodule ℚ (ι → ℚ)} {w : ℕ}

noncomputable def latticeLift {N : ℕ} [NeZero N]
    (v : Module.Basis (Fin w) ℤ (lattice W)) (a : Fin w → ZMod N) : lattice W :=
  ∑ j, ((a j).val : ℤ) • v j

theorem lattice_surj (N : ℕ) [NeZero N] (v : Module.Basis (Fin w) ℤ (lattice W))
    (x : lattice W) :
    ∃ a : Fin w → ZMod N, reduceIntegral N (latticeLift v a).val = reduceIntegral N x.val := by
  refine ⟨fun j => (v.repr x j : ZMod N), ?_⟩
  have h := congrArg (fun y : lattice W => reduceIntegral N ((lattice W).subtype y))
    (v.sum_repr x)
  refine Eq.trans ?_ h
  unfold latticeLift
  change reduceIntegral N ((lattice W).subtype _) = reduceIntegral N ((lattice W).subtype _)
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul (lattice W).subtype, map_smul (lattice W).subtype, map_zsmul, map_zsmul]
  funext i
  simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

end Q484.MovingCompare
