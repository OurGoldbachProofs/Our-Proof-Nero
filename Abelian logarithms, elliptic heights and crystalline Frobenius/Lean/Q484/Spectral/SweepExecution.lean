import Q484.Spectral.SweepChainMoment

namespace Q484.Spectral
noncomputable section

/-- One random seed space for all masks, even when their vertex tensors differ. -/
structure SweepExecution (κ M F : Type) [Fintype κ] [DecidableEq κ] [Fintype F]
    (ε : ℝ) (p q : M → ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  [inhabitedSeed : Nonempty Ω]
  value : M → Ω → Matrix F κ ℂ
  chain : ∀ m, SweepChain κ ε (value m) (p m) (q m)

attribute [instance] SweepExecution.finite SweepExecution.inhabitedSeed

structure SweepStage (M F G : Type) (ε : ℝ) (a b : M → ℕ) where
  α : Type
  [legs : Fintype α]
  [eqLeg : DecidableEq α]
  d : α → Type
  [digits : ∀ i, Fintype (d i)]
  [eqDigit : ∀ i, DecidableEq (d i)]
  [hasWord : Nonempty (∀ i, d i)]
  ι : Type
  [outputs : Fintype ι]
  τ : Type
  [bypass : Fintype τ]
  pre : ((∀ i, d i) × τ) ≃ F
  post : G ≃ (ι × τ)
  V : M → Matrix ι (∀ i, d i) ℂ
  kind : ∀ m, a m + b m ≤ 1
  bound : ∀ m, frobeniusSq (V m) / (Fintype.card (∀ i, d i) : ℝ) ≤
    (ε ^ a m * (1 + ε) ^ b m) ^ 2

attribute [instance] SweepStage.legs SweepStage.eqLeg SweepStage.digits
  SweepStage.eqDigit SweepStage.hasWord SweepStage.outputs SweepStage.bypass

variable {κ M F G : Type} [Fintype κ] [DecidableEq κ] [Fintype F] [Fintype G]
  {ε : ℝ} {p q a b : M → ℕ}

def SweepExecution.start (e : F ≃ κ) :
    SweepExecution κ M F ε (fun _ => 0) (fun _ => 0) where
  Ω := Unit
  value := fun _ _ => (1 : Matrix κ κ ℂ).submatrix e id
  chain := fun _ => SweepChain.start.reindex e

def SweepExecution.next (X : SweepExecution κ M F ε p q)
    (S : SweepStage M F G ε a b) :
    SweepExecution κ M G ε (fun m => p m + a m) (fun m => q m + b m) where
  Ω := X.Ω × (∀ i, Equiv.Perm (S.d i)) × (∀ i, S.d i → Bool)
  value := fun m w => (sweepCarry (S.V m)
    (fun z => (X.value m z).submatrix S.pre id) w).submatrix S.post id
  chain := fun m => (((X.chain m).reindex S.pre).carry (S.V m)
    (a m) (b m) (S.kind m) (S.bound m)).reindex S.post

def sweepRun (F : ℕ → Type) [∀ i, Fintype (F i)] (e : F 0 ≃ κ)
    (a b : ℕ → M → ℕ) (n : ℕ)
    (stages : ∀ i, i < n → SweepStage M (F i) (F (i+1)) ε (a i) (b i)) :
    ∀ i, i ≤ n → SweepExecution κ M (F i) ε
      (fun m => ∑ j ∈ Finset.range i, a j m)
      (fun m => ∑ j ∈ Finset.range i, b j m)
  | 0, _ => by simpa using (SweepExecution.start (M := M) (ε := ε) e)
  | i+1, h => by
    simp only [Finset.sum_range_succ]
    exact (sweepRun F e a b n stages i (Nat.le_of_succ_le h)).next (stages i h)

end
end Q484.Spectral
