import Q484.Spectral.SweepExecution

namespace Q484.Spectral
noncomputable section

/-- A chain may carry a recursively nested seed. The actual network
only sees the decoded draw, common to all of its masks. -/
def SweepRealizes {κ F M W : Type} [Fintype κ] [DecidableEq κ] [Fintype F]
    (ε : ℝ) (p q : M → ℕ) (V : M → W → Matrix F κ ℂ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (draw : Ω → W),
    ∀ m, SweepChain κ ε (fun w => V m (draw w)) (p m) (q m)

variable {κ M F G W W' : Type} [Fintype κ] [DecidableEq κ] [Fintype F] [Fintype G]
  {ε : ℝ} {p q a b : M → ℕ} {V : M → W → Matrix F κ ℂ}

theorem SweepRealizes.start (w : W) (e : F ≃ κ)
    (h : ∀ m, V m w = (1 : Matrix κ κ ℂ).submatrix e id) :
    SweepRealizes ε (fun _ => 0) (fun _ => 0) V := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => w, fun m => ?_⟩
  simp only [h]
  exact SweepChain.start.reindex e

theorem SweepRealizes.next (prev : SweepRealizes ε p q V)
    (S : SweepStage M F G ε a b) (U : M → W' → Matrix G κ ℂ)
    (decode : W → (∀ i, Equiv.Perm (S.d i)) → (∀ i, S.d i → Bool) → W')
    (step : ∀ m w perm signs,
      U m (decode w perm signs) =
      (sweepCarry (S.V m) (fun z => (V m z).submatrix S.pre id)
        (w,perm,signs)).submatrix S.post id) :
    SweepRealizes ε (fun m => p m + a m) (fun m => q m + b m) U := by
  obtain ⟨Ω,fin,ne,draw,h⟩ := prev
  letI := fin
  letI := ne
  refine ⟨Ω × (∀ i, Equiv.Perm (S.d i)) × (∀ i, S.d i → Bool), inferInstance,
    inferInstance, fun z => decode (draw z.1) z.2.1 z.2.2, fun m => ?_⟩
  simp only [step]
  exact (((h m).reindex S.pre).carry (S.V m) (a m) (b m)
    (S.kind m) (S.bound m)).reindex S.post

end
end Q484.Spectral
