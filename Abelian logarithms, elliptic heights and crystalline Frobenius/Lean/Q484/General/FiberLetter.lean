import Q484.Upper.OrbitFiber

namespace Q484.General
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A fixed fiber supplies one pair of comparison maps for every finite
selection of bounded letters, including selections with repeated labels. -/
theorem fiber_letter {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ}
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (Y A I : Type) [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (U r₁ : ℕ) (x bound B₁ b₁ α : ℝ)
    (fiber : OrbitFiber (m₂ := m₂) Z ψ encode Y A I U r₁ x bound B₁ b₁ α) :
    let n := k₁ * (3 * 2^k₁)
    ∃ (U₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix Y Y ℂ)
      (i : Matrix ((Y × A) × I) X ℂ) (p : Matrix X ((Y × A) × I) ℂ)
      (err fee : ℕ),
      p * i = 1 ∧ (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
      (∀ j a u v, ‖M j a u v‖ ≤ B₁) ∧
      n * (err + fee) ≤ 2^(U^2) ∧
      ((r₁ + (waveIndices x).card * (n * (err + fee)) : ℕ):ℝ) ≤
        (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹ ∧
      ∀ {J V : Type} (a : V → K) (op : J → Matrix X X (MvPolynomial V K))
        (index : J → Ξ) (S : Finset J),
        (∀ j ∈ S, ∃ t l, boundedLetter m₂ l ∧ encode t l = index j) →
        (∀ j ∈ S, (op j).map (eval a) = Z (index j)) →
        (∀ j ∈ S, ∃ L E : Matrix X X ℂ,
          ((op j).map (eval a)).map ψ = U₀ (index j) + L + E ∧
          L.rank ≤ err ∧ ∀ u v, ‖E u v‖ ≤ α) ∧
        (∀ j ∈ S, (i * U₀ (index j) * p -
          repeatedBlock I (Matrix.blockDiagonal (M (index j)))).rank ≤ fee) ∧
        (∀ j ∈ S, ∀ u v, ‖U₀ (index j) u v‖ ≤ b₁) := by
  intro n
  obtain ⟨U₀,M,cost,rankCost,err,fee,approx,⟨i,p,hpi,hi,hp,words⟩,
    hM,charge,hn,ht⟩ := fiber
  refine ⟨U₀,M,i,p,err,fee,hpi,hi,hp,hM,hn,ht,?_⟩
  intro J V a op index S allowed hop
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨t,l,hl,he⟩ := allowed j hj
    obtain ⟨L,E,eq,hr,_,hE⟩ := approx t l hl
    rw [hop j hj, ← he]
    exact ⟨L,E,eq,hr.trans (charge t l hl).1,hE⟩
  · intro j hj
    obtain ⟨t,l,hl,he⟩ := allowed j hj
    rw [← he]
    refine le_trans ?_ (charge t l hl).2
    simpa using words [encode t l]
  · intro j hj
    obtain ⟨t,l,hl,he⟩ := allowed j hj
    obtain ⟨_,_,_,_,hb,_⟩ := approx t l hl
    rw [← he]
    exact hb

end Q484.General
