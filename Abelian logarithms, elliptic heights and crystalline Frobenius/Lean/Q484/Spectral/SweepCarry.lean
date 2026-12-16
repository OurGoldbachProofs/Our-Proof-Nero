import Q484.Spectral.SweepMoment

namespace Q484.Spectral

variable {Ω ι κ τ α : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [Fintype τ]
    [Fintype α] [DecidableEq α] {d : α → Type}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- Only active legs are randomized. Other exposed legs pass untouched
through the current node and are incorporated into the column index. -/
noncomputable def sweepCarry (V : Matrix ι (∀ i, d i) ℂ)
    (W : Ω → Matrix ((∀ i, d i) × τ) κ ℂ)
    (ω : Ω × (∀ i, Equiv.Perm (d i)) × (∀ i, d i → Bool)) : Matrix (ι × τ) κ ℂ :=
  fun i j => sweepAppend V (fun w a (b : τ × κ) => W w (a, b.1) b.2) ω i.1 (i.2,j)

theorem sweepMoment.carry [Nonempty (∀ i, d i)]
    {W : Ω → Matrix ((∀ i, d i) × τ) κ ℂ} {m : ℝ}
    (h : sweepMoment W m) (V : Matrix ι (∀ i, d i) ℂ) :
    sweepMoment (sweepCarry V W) (m * (frobeniusSq V / Fintype.card (∀ i, d i))) := by
  let W' : Ω → Matrix (∀ i, d i) (τ × κ) ℂ := fun w a b => W w (a,b.1) b.2
  have h' : sweepMoment W' m := by
    unfold sweepMoment at h ⊢
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h
    simp only [frobeniusSq, W', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have he := h'.step V
  unfold sweepMoment at he ⊢
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) he
  change frobeniusSq (fun i : ι × τ => fun j : κ => sweepAppend V W' w i.1 (i.2,j)) = _
  simp only [frobeniusSq, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

end Q484.Spectral

