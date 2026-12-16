import Q484.Spectral.SweepRealizes
import Q484.Spectral.SweepInputReindex

namespace Q484.Spectral

theorem SweepRealizes.transport {κ κ' F F' M W : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] [Fintype F] [Fintype F']
    {ε : ℝ} {p q : M → ℕ} {V : M → W → Matrix F κ ℂ}
    (h : SweepRealizes ε p q V) (rows : F' ≃ F) (cols : κ' ≃ κ) :
    SweepRealizes ε p q (fun m w => (V m w).submatrix rows cols) := by
  obtain ⟨Ω,fin,ne,draw,chain⟩ := h
  refine ⟨Ω,fin,ne,draw,fun m => ?_⟩
  exact ((chain m).inputReindex cols).reindex rows

end Q484.Spectral
