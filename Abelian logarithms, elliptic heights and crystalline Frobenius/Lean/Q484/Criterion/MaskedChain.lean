import Q484.Criterion.MaskedExpansion
import Q484.Spectral.MaskedGauge

namespace Q484.Criterion
open Q484.Spectral MvPolynomial Real

theorem maskedChain {T J I H σ Systems : Type} [Fintype I] [DecidableEq I] [Fintype H]
    {s d t : ℕ} (D : T → (Fin s → Fin 2) → ℕ → Matrix I I σ)
    (P : T → (Fin s → Fin 2) → ℕ → Matrix I H σ)
    (Q : T → (Fin s → Fin 2) → ℕ → Matrix H I σ)
    (R : T → Matrix I (EndIndex s d) σ) (L : T → Matrix (EndIndex s d) I σ)
    (x y : J → EndIndex s d) (word : J → Fin s → Fin 2)
    (position : ChainEntries s d t → Fin t → J)
    (hpos : ∀ u i, let j := position ((groupLegs s d t).symm u) i
      x j = u (.inl 0) i ∧ y j = u (.inl 1) i ∧ word j = fun a => u (.inr a) i)
    (mask : σ → Option Bool) (i₀ i₁ : σ)
    (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (φ : Systems → ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (base diam : ℝ)
    (upper : ∀ b k (z : σ → ℂ), (∀ i c, mask i = some c → z i = if c then 1 else 0) →
      φ b (chainOutput (fun w i => (D k w i).map z + (P k w i).map z * (Q k w i).map z)
        ((R k).map z) ((L k).map z)) ≤ exp (base * log 2 / diam)) :
    let entries := pathEntry
      (fun k j (p : StationPath s I (I ⊕ H)) => L k (y j) (p.1 0))
      (fun k j p => R k (p.1 (Fin.last s)) (x j))
      (fun k j p (i : Fin s) => maskLeft (D k (word j) i.rev.val) (P k (word j) i.rev.val) (p.1 i.castSucc) (p.2 i))
      (fun k j p i => maskRight (Q k (word j) i.rev.val) i₀ i₁ (p.2 i) (p.1 i.succ))
    ∀ b k (f : MvPolynomial (T ⊕ σ) ℤ →+* ℂ),
      (∀ i c, mask i = some c → f (MvPolynomial.X (Sum.inr i)) = if c then 1 else 0) →
      ∃ M : (Fin s → Fin 2) → ℕ → Matrix I I ℂ,
      ∃ R' : Matrix I (EndIndex s d) ℂ, ∃ L' : Matrix (EndIndex s d) I ℂ,
      (∀ u i, f (entries k (position ((groupLegs s d t).symm u) i)) =
        (L' * gaugeProduct (M (fun j => u (.inr j) i)) s * R')
          (u (.inl 1) i) (u (.inl 0) i)) ∧
      φ b (chainOutput M R' L') ≤ exp (base * log 2 / diam) := by
  intro entries b k f hf
  let z : σ → ℂ := fun a => f (X (.inr a))
  refine ⟨fun w i => (D k w i).map z + (P k w i).map z * (Q k w i).map z,
    (R k).map z, (L k).map z, ?_, upper b k z hf⟩
  intro u i
  let j := position ((groupLegs s d t).symm u) i
  obtain ⟨hx,hy,hw⟩ := hpos u i
  refine (maskedPathMap (fun k j => D k (word j)) (fun k j => P k (word j))
    (fun k j => Q k (word j)) R L x y k j s mask i₀ i₁ h₀ h₁ f hf).trans ?_
  dsimp only
  change x j = _ at hx
  change y j = _ at hy
  change word j = _ at hw
  rw [hx, hy, hw]

end Q484.Criterion
