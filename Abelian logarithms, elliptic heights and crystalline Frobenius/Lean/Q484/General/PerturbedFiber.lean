import Q484.General.PermutedProduct
import Q484.Upper.OrbitFiber

namespace Q484.General
open Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem perturbed_fiber {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    (B : Ξ → Matrix X X K) (loss : ℕ) {m₂ k₁ s : ℕ}
    {Z : Ξ → Matrix X X K} {ψ : K →+* ℂ}
    {encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ}
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    {U r₁ : ℕ} {x bound B₁ b₁ α : ℝ}
    (hpert : ∀ j, ((B j).map ψ - (Z j).map ψ).rank ≤ loss)
    (hw : 0 < (waveIndices x).card)
    (hvol : (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹ ≤ ((2^(U^2):ℕ):ℝ))
    (fiber : OrbitFiber (m₂ := m₂) Z ψ encode Y A I U
      (r₁ + (waveIndices x).card * (k₁ * (3 * 2^k₁) * loss)) x bound B₁ b₁ α) :
    OrbitFiber (m₂ := m₂) B ψ encode Y A I U r₁ x bound B₁ b₁ α := by
  obtain ⟨U₀,M,cost,rankCost,err,fee,approx,grid,hM,charge,_,ht⟩ := fiber
  let n := k₁ * (3 * 2^k₁)
  have hnew : ((r₁ + (waveIndices x).card * (n * (loss + err + fee)) : ℕ):ℝ) ≤
        (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹ := by
    rw [show r₁ + (waveIndices x).card * (n * (loss + err + fee)) =
      r₁ + (waveIndices x).card * (n * loss) + (waveIndices x).card * (n * (err + fee)) by ring]
    exact ht
  refine ⟨U₀,M,cost,fun j => loss + rankCost j,loss+err,fee,?_,grid,hM,?_,?_,hnew⟩
  · intro t l hl
    obtain ⟨L,E,he,hr,hu,hE⟩ := approx t l hl
    let j := encode t l
    let D := (B j).map ψ - (Z j).map ψ
    refine ⟨D + L,E,?_,(Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add (hpert j) hr),hu,hE⟩
    change (B j).map ψ = U₀ j + ((B j).map ψ - (Z j).map ψ + L) + E
    change (Z j).map ψ = U₀ j + L + E at he
    rw [he]
    abel
  · intro t l hl
    exact ⟨Nat.add_le_add_left (charge t l hl).1 _, (charge t l hl).2⟩
  · have h : r₁ + (waveIndices x).card * (n * (loss + err + fee)) ≤ 2^(U^2) := by
      exact_mod_cast hnew.trans hvol
    exact (Nat.le_mul_of_pos_left _ hw).trans ((Nat.le_add_left _ _).trans h)
end Q484.General

