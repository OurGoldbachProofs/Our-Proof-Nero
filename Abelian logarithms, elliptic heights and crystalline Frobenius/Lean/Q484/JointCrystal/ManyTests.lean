import Q484.JointCrystal.StabilityPrimes
namespace Q484.JointCrystal
open Q484.Crystal
variable {ι κ H : Type} [Fintype (Col ι κ)]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}

structure ManyTests (W : Submodule ℂ (FrameTensor ι κ k))
    (P : FrameTensor ι κ k →L[ℂ] H) (s : Finset (Fin 5 → ℤ)) where
  J : Type
  D : Type
  S : Finset ℕ
  hp : ∀ p ∈ S, Nat.Prime p
  v : J → (Fin k → Col ι κ) → ℤ
  a : D → (Fin k → Col ι κ) → ℤ
  gen : W ⊓ LinearMap.ker P.toLinearMap =
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ)))
  eqs : ∀ y, y ∈ W ⊓ LinearMap.ker P.toLinearMap ↔
      ∀ d, ∑ i, (a d i : ℂ) * y i = 0
  stable : ∀ b ∈ s, ∀ p ∈ S, ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (shearTensorInt b i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p)
  small : ∀ b ∈ s, ∀ d j, |∑ i, a d i * (∑ l, shearTensorInt b i l * v j l)| <
    (2 : ℤ)^S.card

theorem ManyTests.tests {W : Submodule ℂ (FrameTensor ι κ k)}
    {P : FrameTensor ι κ k →L[ℂ] H} {s : Finset (Fin 5 → ℤ)}
    (M : ManyTests W P s) :
    ∀ b ∈ s, ∀ y ∈ W ⊓ LinearMap.ker P.toLinearMap,
      tensorOp k (shearColMatrix (fun i => (b i : ℂ))) y ∈ W ⊓ LinearMap.ker P.toLinearMap := by
  intro b hb y hy
  have h := stable_of_many_primes M.S M.hp _ M.v M.a (shearTensorInt b) M.gen M.eqs
    (M.stable b hb) (M.small b hb) y hy
  simp only [shearTensorInt_cast] at h
  exact h

end Q484.JointCrystal
