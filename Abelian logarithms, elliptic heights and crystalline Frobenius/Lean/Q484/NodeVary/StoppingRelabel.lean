import Q484.NodeVary.StoppingIndex
import Q484.MovingCompare.Spaces

namespace Q484.NodeVary
open Q484.Tensor Q484.Stopping Q484.Upper Q484.MovingCompare Module
open scoped Classical

variable {d k N D : ℕ}

theorem stopping_relabel (k : ℕ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    ∃ σ : CoordinateAut (Fin k → Fin d) N,
      ∀ S : AddSubgroup ((Fin k → Fin d) → ZMod N),
        S.map σ.toAddEquiv.toAddMonoidHom = relabelGroup g S :=
  ⟨tensorRelabel k g, fun _ => rfl⟩

/-- Transfer the uniform stopping index to the lattice and action in moving comparison. -/
theorem stopping_relabel_index {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {w : ℕ}
    (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) N)
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (U : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hu : finrank ℚ U < w) :
    D ≤ (relabelGroup g S ⊔ (lattice U).toAddSubgroup.map (reduceIntegral N)).index :=
  hi (tensorRelabel k g) U hu

end Q484.NodeVary
