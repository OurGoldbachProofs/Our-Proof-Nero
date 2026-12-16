import Q484.Spectral.SweepChainMoment

namespace Q484.Spectral

theorem SweepChain.inputReindex {κ κ' Ω ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] [Fintype Ω] [Fintype ι]
    {ε : ℝ} {W : Ω → Matrix ι κ ℂ} {p q : ℕ}
    (h : SweepChain κ ε W p q) (e : κ' ≃ κ) :
    SweepChain κ' ε (fun w => (W w).submatrix id e) p q := by
  induction h with
  | start =>
    have he : (fun _ : Unit => (1 : Matrix κ κ ℂ).submatrix id e) =
        (fun _ : Unit => (1 : Matrix κ' κ' ℂ).submatrix e.symm id) := by
      funext w
      ext i j
      simp [Matrix.one_apply, Equiv.symm_apply_eq]
    rw [he]
    exact SweepChain.start.reindex e.symm
  | append prev V a b kind localBound ih =>
    exact ih.append V a b kind localBound
  | carry prev V a b kind localBound ih =>
    exact ih.carry V a b kind localBound
  | reindex prev f ih =>
    exact ih.reindex f

end Q484.Spectral
