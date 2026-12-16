import Q484.Upper.OrbitFiber
import Q484.Compression.AssembleWeighted
import Q484.Tensor.UniformGrid

namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem weightedFiber {K Ξ X σ D κ W : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J d₀ N s n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : WeightedInputs Ξ X D κ W k₃ m J d₀ N full q)
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {U r₁ a r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : u.bound ≤ bound) (hM : ∀ j a i l, ‖u.M j a i l‖ ≤ B₁)
    (err fee : ℕ)
    (split : ∀ t l, boundedLetter m l →
      let j := encode t l
      ∃ L E : Matrix X X ℂ, (Z j).map ψ = u.U₀ j + L + E ∧
        L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α)
    (hc : ∀ t l, boundedLetter m l → u.cost (encode t l) ≤ fee) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let charge := k * (3 * 2^k) * (err + (fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a →
    charge ≤ 2^(U^2) →
    ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ →
    OrbitFiber (m₂:=m) Z ψ encode Y (Fin a) (Fin r) U r₁ x bound B₁ b₁ α := by
  intro A I Y gap charge ha hcharge hrank
  obtain ⟨M,grid,hM'⟩ := uniform_grid (I:=I) a r u.U₀ u.M u.cost bound B₁ hr ha
    hbound hB (u.grid hb) hM
  exact ⟨u.U₀,M,fun j => u.cost j + gap,fun _ => err,err,fee+gap,
    split,grid,hM',fun t l hl => ⟨le_rfl,Nat.add_le_add_right (hc t l hl) gap⟩,
    hcharge,hrank⟩

end Q484.Upper

