import Q484.Local.SumGrid
import Q484.Local.ReceivingFactor

namespace Q484.Local

variable {I G D F K V : Type*} {t c : G → ℕ} [DecidableEq G]
    [Field F] [NormedField K]

theorem receiving_sumGrid_bound [DecidableEq D] (σ : F →+* K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (idx : I ≃ Σ g, Fin (t g) × D) (U : ∀ g, Matrix (Fin (c g)) (Fin (t g)) F)
    (R : ℝ) (hr : 0 ≤ R) (hu : ∀ g i j, ‖σ (U g i j)‖ ≤ R) (i j : I) :
    ‖σ (sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g)) i j)‖ ≤ max 1 R := by
  refine sumGrid_entry idx (fun g => reindexedCorrection (Equiv.refl _) (U g))
    (fun x => ‖σ x‖ ≤ max 1 R) ?_ ?_ i j
  · rw [map_zero, norm_zero]
    exact hr.trans (le_max_right _ _)
  · intro g
    exact receiving_reindexed_bound σ ultra (Equiv.refl (Fin (t g) × D)) (U g) R hr (hu g)

theorem sumGrid_totalDegree (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (degree : ℕ) (hdeg : ∀ g i j, (raw g i j).totalDegree ≤ degree) (i j : I) :
    (sumGrid idx raw i j).totalDegree ≤ degree :=
  sumGrid_entry idx raw (fun q => q.totalDegree ≤ degree) (by simp) hdeg i j

end Q484.Local
