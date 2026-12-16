import Q484.MovingCompare.OrbitSplit
import Q484.Compression.AssembleCoset

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

theorem orbit_letters_of_coset {Ξ σ D κ W : Type}
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {j k M J d₀ N n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : CosetInputs Ξ X D κ W k M J d₀ N full q) (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (encode : Fin (m*s) × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ encode t l = a)
    (bound B δ C : ℝ) (hb : u.bound ≤ bound) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (r cost : ℕ)
    (hsplit : ∀ t l, boundedLetter M l → let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (orbitEmbedding τ g) = u.U₀ a + L + E ∧
      L.rank ≤ r ∧ (∀ j y, ‖u.U₀ a j y‖ ≤ B) ∧ ∀ j y, ‖E j y‖ ≤ δ)
    (hblock : ∀ t l, boundedLetter M l → ∀ b j y, ‖u.M (encode t l) b j y‖ ≤ C)
    (hcost : ∀ t l, boundedLetter M l → u.cost (encode t l) ≤ cost) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let H := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    ∃ v : OrbitLetters τ g x Z digits, Fintype.card v.A = Fintype.card A ∧
      Fintype.card v.I = Fintype.card I ∧ Fintype.card v.H = Fintype.card H ∧
      v.U = bound ∧ v.V = bound ∧ v.digitSize = B+δ ∧ v.digitError = δ ∧ v.matrixSize = C ∧
      (∀ t l, boundedLetter M l → (v.error (encode t l)).rank ≤ r) ∧
      (∀ a, v.cost a = cost) := by
  intro A I H
  have hrows : 0 < tileRows d₀ (∏ i, q i) := by
    have hc := tileRows_cover d₀ (∏ i, q i) (Finset.prod_pos fun i _ => u.hq i)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hc
    omega
  letI : Nonempty I := ⟨fun _ => ⟨0, hrows⟩⟩
  obtain ⟨i,p,hip,hi,hp,hgrid⟩ := u.grid hb
  refine orbit_letters_of_split (A := A) (I := I) (H := H) τ g x Z digits encode ha
    i p hip bound bound B δ C hi hp hB hδ u.U₀ u.M r cost hsplit ?_ hblock
  intro t l hl
  exact le_trans (by simpa using hgrid [encode t l]) (hcost t l hl)

end Q484.MovingCompare
