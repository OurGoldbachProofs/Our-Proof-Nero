import Q484.Main.Orbit
import Q484.Readout.Growth

namespace Q484.Mixed
open Q484.Main Q484.Readout
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem period_pair_fin (e : Fin d ≃ Letter ι) {τ : ℂ} (hτ : τ ≠ 0)
    {U : Matrix ι ι ℂ} (hU : IsUnit U.det) {x y : ι → ℂ} (hne : x ≠ y) :
    LinearIndependent ℂ ![periodVector τ U x ∘ e, periodVector τ U y ∘ e] := by
  have h := independent_samples (k := 0) hτ hU hne
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha
  apply h a
  rw [Fin.sum_univ_two] at ha ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢
  funext w
  have he := congrFun ha (e.symm (w 0))
  simpa [sample, pureCoordinates, Fin.prod_univ_one] using he

end Q484.Mixed
