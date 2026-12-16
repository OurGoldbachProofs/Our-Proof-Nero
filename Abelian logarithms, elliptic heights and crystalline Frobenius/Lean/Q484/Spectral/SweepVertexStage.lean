import Q484.Spectral.SweepCounts
import Q484.Spectral.SweepExecution
import Q484.Spectral.SweepLocalNorm

namespace Q484.Spectral
noncomputable section

variable {Check α ι τ F G : Type} [Fintype α] [DecidableEq α]
    {d : α → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    [Nonempty (∀ i, d i)] [Fintype ι] [Fintype τ] {m : ℕ}

def sweepMaskedVertex (z : Check ⊕ Fin m) (Y E : Matrix ι (∀ i, d i) ℂ)
    (s : Finset (Fin m)) : Matrix ι (∀ i, d i) ℂ :=
  match z with
  | .inl _ => Y
  | .inr j => if j ∈ s then E else Y-E

def sweepVertexStage (z : Check ⊕ Fin m) (Y E : Matrix ι (∀ i, d i) ℂ)
    (pre : ((∀ i, d i) × τ) ≃ F) (post : G ≃ (ι × τ))
    (ε : ℝ) (hy : signedSweepColumns Y)
    (he : ∀ j, z = .inr j → Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq Y) = ε) :
    SweepStage (Finset (Fin m)) F G ε (fun s => sweepSelected s z)
      (fun s => sweepRemaining s z) where
  α := α
  d := d
  ι := ι
  τ := τ
  pre := pre
  post := post
  V := sweepMaskedVertex z Y E
  kind := by
    intro s
    rcases sweepCounts_cases s z with h | h | h <;> simp [h.1,h.2]
  bound := by
    intro s
    cases z with
    | inl _ => exact sweepCheckBound hy ε
    | inr j =>
      have h := sweepCellBounds hy (he j rfl)
      by_cases hj : j ∈ s
      · simpa [sweepMaskedVertex, sweepSelected, sweepRemaining, hj] using h.1
      · simpa [sweepMaskedVertex, sweepSelected, sweepRemaining, hj] using h.2

end
end Q484.Spectral
