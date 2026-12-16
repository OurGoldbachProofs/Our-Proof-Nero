import Q484.General.PermutedProduct
import Q484.Upper.OrbitFiber

namespace Q484.General
open Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem permuted_fiber {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) {m₂ k₁ s : ℕ}
    {Z : Ξ → Matrix X X K} {ψ : K →+* ℂ}
    {encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ}
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    {U r₁ : ℕ} {x bound B₁ b₁ α : ℝ}
    (fiber : OrbitFiber (m₂ := m₂) Z ψ encode Y A I U r₁ x bound B₁ b₁ α) :
    OrbitFiber (m₂ := m₂) (fun j => waveShear π (Z j)) ψ encode Y A I U r₁ x bound B₁ b₁ α := by
  obtain ⟨U₀,M,cost,rankCost,err,fee,approx,⟨i,p,hpi,hi,hp,words⟩,
    hM,charge,hn,ht⟩ := fiber
  refine ⟨fun j => waveShear π (U₀ j),M,cost,rankCost,err,fee,?_,?_,hM,charge,hn,ht⟩
  · intro t l hl
    obtain ⟨L,E,he,hr,hu,hE⟩ := approx t l hl
    exact ⟨waveShear π L,waveShear π E,congrArg (waveShear π) he,
      (Matrix.rank_submatrix_le _ _ _).trans hr,fun a b => hu (π a) (π b),
      fun a b => hE (π a) (π b)⟩
  · refine ⟨i.submatrix id π,p.submatrix π id,?_,fun a b => hi a (π b),
      fun a b => hp (π a) b,?_⟩
    · ext a b : 1
      change (p * i) (π a) (π b) = _
      rw [hpi]
      simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
    · intro w
      have hleft (T : Matrix X X ℂ) :
          i.submatrix id π * waveShear π T = (i * T).submatrix id π := by
        ext a b : 1
        exact Equiv.sum_comp π (fun q => i a q * T q (π b))
      have hright (T : Matrix ((Y × A) × I) X ℂ) :
          T.submatrix id π * p.submatrix π id = T * p := by
        ext a b : 1
        exact Equiv.sum_comp π (fun q => T a q * p q b)
      rw [permuted_product, hleft, hright]
      exact words w

end Q484.General
