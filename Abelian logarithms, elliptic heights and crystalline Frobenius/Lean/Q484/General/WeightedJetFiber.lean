import Q484.General.WeightedCosetFiber
import Q484.General.JetSplit
namespace Q484.General
open Q484.Arch Q484.Upper MvPolynomial
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem weighted_jet_fiber {I₀ Ω ι K Ξ X σ D κ W V : Type} [Field K] [DecidableEq I₀] [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J d₀ N s n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : CosetInputs Ξ X D κ W k₃ m J d₀ N full q)
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ω)
    (f : Ω → ι → Ξ) (weight : Ω → ι → MvPolynomial V K) (S : Finset ι)
    {U r₁ a r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : u.bound ≤ bound) (hM : ∀ j a i l, ‖u.M j a i l‖ ≤ B₁)
        (node : V → K) (err : ℕ) (R : ℝ) (hR : 0 < R)
    {d M : ℕ} (T : Finset (Fin d → ℕ)) (idx : X ≃ I₀ × ↥T)
    (bad : Finset I₀) (b : Ξ → I₀ → (Fin d → ℕ) → ℂ)
    (hZ : ∀ j, ∃ M₀ E₀ : Matrix X X ℂ, (Z j).map ψ = shiftedJet T idx 1 (b j) + M₀ + E₀ ∧
      M₀.rank ≤ bad.card * T.card ∧ ∀ i y, ‖E₀ i y‖ ≤ (1/2 : ℝ)^(M/4))
    (herr : ((err + bad.card * T.card : ℕ) : ℝ) * R^3 ≤ Fintype.card X)
    {mass : ℝ} (hm : 0 ≤ mass) (hb₁ : 0 ≤ b₁) (hα : 0 ≤ α)
    (hw : ∀ l, ∑ j ∈ S, ‖ψ (eval node (weight l j))‖ ≤ mass)
    (split : ∀ t l, boundedLetter m l →
      ∀ p ∈ S, let j := f (encode t l) p
      ∃ L E : Matrix X X ℂ, (shiftedJet T idx 1 (b j)).map (RingHom.id ℂ) = u.U₀ j + L + E ∧
        L.rank ≤ err ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α)
    (hc : ∀ j, u.cost j ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let fee := ⌊(Fintype.card X : ℝ) / R^3⌋₊
    let charge := k * (3 * 2^k) * (S.card * fee + (S.card * fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a →
    charge ≤ 2^(U^2) →
    ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹ →
    OrbitFiber (m₂:=m) (fun j => (∑ p ∈ S, weight j p • (Z (f j p)).map C).map (eval node)) ψ encode Y (Fin a) (Fin r) U r₁ x bound (mass * B₁) (mass * b₁) (mass * (α + (1/2 : ℝ)^(M/4))) := by
  intro A I Y gap fee charge ha hcharge hrank
  refine weighted_coset_fiber u Z ψ encode f weight S hr hbound hB hb hM node
    (err + bad.card * T.card) R hR herr hm hb₁
    (add_nonneg hα (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^(M/4))) hw ?_ hc ha hcharge hrank
  intro t l hl p hp
  let j := f (encode t l) p
  exact jet_split T idx 1 (b j) bad ψ (Z j) (u.U₀ j) (M := M) (hZ j) (split t l hl p hp)
end Q484.General
