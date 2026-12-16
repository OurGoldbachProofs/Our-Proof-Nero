import Q484.Upper.RegisterCoset
import Q484.Upper.GlobalFiber
namespace Q484.General
open Q484.Upper MvPolynomial
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem coset_node_fiber {K Ξ X σ D κ W V : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J d₀ N s n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : CosetInputs Ξ X D κ W k₃ m J d₀ N full q)
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {U r₁ a r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : u.bound ≤ bound) (hM : ∀ j a i l, ‖u.M j a i l‖ ≤ B₁)
        (node : V → K) (err : ℕ) (R : ℝ) (hR : 0 < R)
    (herr : (err : ℝ) * R^3 ≤ Fintype.card X)
    (split : ∀ t l, boundedLetter m l →
      let j := encode t l
      ∃ L E : Matrix X X ℂ, (Z j).map ψ = u.U₀ j + L + E ∧
        L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α)
    (hc : ∀ j, u.cost j ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let fee := ⌊(Fintype.card X : ℝ) / R^3⌋₊
    let charge := k * (3 * 2^k) * (fee + (fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a →
    charge ≤ 2^(U^2) →
    ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ →
    OrbitFiber (m₂:=m) (fun j => ((Z j).map C).map (eval node)) ψ encode Y (Fin a) (Fin r) U r₁ x bound B₁ b₁ α := by
  intro A I Y gap fee charge ha hcharge hrank
  have he : err ≤ fee := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < R^3)).mpr herr)
  refine globalFiber (registerCoset u) (fun j => ((Z j).map C).map (eval node)) ψ encode
    hr hbound hB hb hM fee fee ?_ (fun t l _ => hc (encode t l)) ha hcharge hrank
  intro t l hl
  obtain ⟨L,E,heq,hL,hU,hE⟩ := split t l hl
  refine ⟨L,E,?_,hL.trans he,hU,hE⟩
  have h (j : Ξ) : ((Z j).map C).map (eval node) = Z j := by
    ext i k : 1
    simp
  rw [h]
  exact heq

end Q484.General
