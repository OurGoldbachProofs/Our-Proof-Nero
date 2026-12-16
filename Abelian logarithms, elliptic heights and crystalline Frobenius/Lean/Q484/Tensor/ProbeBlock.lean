import Q484.Spectral.SweepCells
import Q484.Criterion.SpectralPower

namespace Q484.Tensor
open Q484.Spectral Q484.Criterion
noncomputable section

variable {S I : Type}

def probeBlockEquiv (I : Type) [Fintype I] (D B : S → Type) (s : S) :
    (I → D s × B s) ≃ ((I → D s) × (Fin (Fintype.card I) → B s)) where
  toFun x := (fun i => (x i).1, fun j => (x ((Fintype.equivFin I).symm j)).2)
  invFun y i := (y.1 i, y.2 (Fintype.equivFin I i))
  left_inv x := by funext i; simp
  right_inv y := by ext <;> simp

def probeLetters (D B : S → Type) (V : I → Fin 3 → (∀ s, D s) → ℂ)
    (T : (∀ s, B s) → ℂ) (i : I) (j : Fin 3) (x : ∀ s, D s × B s) : ℂ :=
  V i j (fun s => (x s).1) * T (fun s => (x s).2)

variable [Fintype I]

theorem probeBlockSum (D B : S → Type) (V : I → Fin 3 → (∀ s, D s) → ℂ)
    (T : (∀ s, B s) → ℂ) (W : Finset (I → Fin 3)) (x : ∀ s, I → D s × B s) :
    (∑ w ∈ W, sweepCellTensor (fun s => D s × B s) (probeLetters D B V T) w) x =
      (∑ w ∈ W, sweepCellTensor D V w) (fun s => (probeBlockEquiv I D B s (x s)).1) *
        sitePower (Fintype.card I) T (fun s => (probeBlockEquiv I D B s (x s)).2) := by
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [sweepCellTensor, siteProduct, probeLetters, Finset.prod_mul_distrib,
    sitePower, probeBlockEquiv, Equiv.coe_fn_mk]
  exact congrArg (fun z : ℂ => (∏ i, V i (w i) (fun s => (x s i).1)) * z)
    (Equiv.prod_comp (Fintype.equivFin I).symm (fun i => T (fun s => (x s i).2))).symm

theorem probeBlock (D B : S → Type) (V : I → Fin 3 → (∀ s, D s) → ℂ)
    (T : (∀ s, B s) → ℂ) (p : Fin 3 → Fin (Fintype.card I + 1))
    (x : ∀ s, I → D s × B s) :
    (∑ w ∈ sweepLocalWords I p, sweepCellTensor (fun s => D s × B s)
      (probeLetters D B V T) w) x =
      (∑ w ∈ sweepLocalWords I p, sweepCellTensor D V w)
        (fun s => (probeBlockEquiv I D B s (x s)).1) *
        sitePower (Fintype.card I) T (fun s => (probeBlockEquiv I D B s (x s)).2) :=
  probeBlockSum D B V T (sweepLocalWords I p) x

end
end Q484.Tensor
