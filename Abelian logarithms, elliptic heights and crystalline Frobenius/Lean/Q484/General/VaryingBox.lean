import Q484.General.WeightedRegisterFiber
import Q484.General.ParameterGrid
namespace Q484.General
open Q484.Upper MvPolynomial
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem varying_box_fiber {Ω ι L K Ξ X σ κ W V : Type} [Field L] [Field K] [NumberField L] [NumberField K]
    [Algebra L K] [Algebra L ℂ] {size d : ℕ} [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] {D : (K →ₐ[L] ℂ) → Type}
    [∀ φ, Fintype (D φ)] [∀ φ, DecidableEq (D φ)]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J N s n₀ : ℕ} {d₀ : (K →ₐ[L] ℂ) → ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : ∀ φ : K →ₐ[L] ℂ, BoxInputs Ξ X (D φ) κ W k₃ m J (d₀ φ) N full q)
    (Z : Ξ → Matrix X X K)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ω)
    (f : Ω → ι → Ξ) (weight : Ω → ι → MvPolynomial V K) (S : Finset ι)
    (letters : Ω → Matrix X X (MvPolynomial V K))
    (hletters : letters = fun l => ∑ j ∈ S, weight l j • (Z (f l j)).map C)
    {U r₁ a r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : ∀ φ, (u φ).bound ≤ bound) (hM : ∀ φ j a i l, ‖(u φ).M j a i l‖ ≤ B₁)
    (err : ℕ) (R : ℝ) (hR : 0 < R)
    (herr : (err : ℝ) * R^3 ≤ Fintype.card X)
    {μ : ℝ} (hmass : 0 ≤ μ) (hb₁ : 0 ≤ b₁) (hα : 0 ≤ α)
    (hd : ∀ l j, j ∈ S → (weight l j).totalDegree ≤ d)
    (hm : ∀ (φ : K →ₐ[L] ℂ) l,
      (∑ j ∈ S, ∑ e ∈ (weight l j).support, ‖φ ((weight l j).coeff e)‖) ≤ μ)
    (split : ∀ (φ : K →ₐ[L] ℂ) t l, boundedLetter m l →
      ∀ p ∈ S, let j := f (encode t l) p
      ∃ L E : Matrix X X ℂ, (Z j).map φ.toRingHom = (u φ).U₀ j + L + E ∧
        L.rank ≤ err ∧ (∀ a b, ‖(u φ).U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α)
    (hc : ∀ φ j, (u φ).cost j ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊)
    (hpadding : ∀ φ : K →ₐ[L] ℂ,
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D φ)
    let I := ↥full → Fin (tileRows (d₀ φ) (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let gap := Fintype.card ((Y × Fin a) × Fin r) - Fintype.card ((Y × A) × I)
    let fee := ⌊(Fintype.card X : ℝ) / R^3⌋₊
    let charge := k * (3 * 2^k) * (S.card * fee + (S.card * fee + gap))
    Fintype.card A * ((Fintype.card I + r - 1) / r) ≤ a ∧
    charge ≤ 2^(U^2) ∧
    ((r₁ + (waveIndices x).card * charge : ℕ) : ℝ) ≤
      (Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((U:ℝ)^500)⁻¹) :
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m) (fun l => (letters l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y (Fin a) (Fin r) U r₁ x bound
        (μ * (max 1 (size : ℝ))^d * B₁) (μ * (max 1 (size : ℝ))^d * b₁)
        (μ * (max 1 (size : ℝ))^d * α) := by
  subst letters
  intro Y node φ
  have hw := parameter_weight_grid φ.toRingHom S weight node hd (hm φ)
  exact weighted_register_fiber (U:=U) (r₁:=r₁) (x:=x) (a:=a)
    (registerBox (u φ)) Z φ.toRingHom encode f weight S hr hbound hB (hb φ) (hM φ)
    (fun i => ((node i).val : K)) err R hR herr
    (mul_nonneg hmass (by positivity : 0 ≤ (max 1 (size : ℝ))^d))
    hb₁ hα hw (split φ) (hc φ) (hpadding φ).1 (hpadding φ).2.1 (hpadding φ).2.2

end Q484.General

