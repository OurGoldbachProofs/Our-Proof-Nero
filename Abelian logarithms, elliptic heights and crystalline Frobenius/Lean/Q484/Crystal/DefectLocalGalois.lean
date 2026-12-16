import Q484.Crystal.DefectFrobenius
import Q484.Crystal.DefectGalois

namespace Q484.Crystal
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

variable {p : ℕ} [Fact p.Prime] {α ι : Type}
    [MulAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) α] [DecidableEq α]
    (M : α → ι → Matrix (Fin 2) (Fin 2) ℂ_[p])

theorem local_galois_stable (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : ℂ_[p]) :
    cpGalois g x ∈ algebraicClosure ℚ ℂ_[p] ↔ x ∈ algebraicClosure ℚ ℂ_[p] :=
  defect_closure_stable (cpGalois g)

theorem local_galois_period_full
    (act : endoTransport (cpGalois (p := p)) M)
    (bounds : periodBounds (algebraicClosure ℚ ℂ_[p]) (endoEntries M))
    (s : Finset α) (hs : ¬ ∃ x : α, ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, g • x ∈ s) :
    Algebra.trdeg (algebraicClosure ℚ ℂ_[p])
      (periodField (algebraicClosure ℚ ℂ_[p]) (endoEntries M) s) =
      ((3 * s.card : ℕ) : Cardinal) :=
  frobenius_period_full _ M act bounds s hs

end Q484.Crystal
