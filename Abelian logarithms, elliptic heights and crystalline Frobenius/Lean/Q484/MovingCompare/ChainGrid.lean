import Q484.MovingCompare.ChainTransport

namespace Q484.MovingCompare
open Q484.Upper Q484.Smooth

set_option maxHeartbeats 2000000 in
theorem shifted_transport {K I J : Type} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    {m s d : ℕ} {x : ℝ}
    (e : (∀ j, X j) ≃ I)
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t k, k ∈ waveIndices x → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (U : Fin (m*s) × Bool → ℤ → ∀ j, Matrix (X j) (X j) K)
    (h : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ a b, Z t z (e a) (e b) = ∏ j, U t z j (a j) (b j))
    (terms : Fin (m*s) × Bool → List (K × List ((Fin (m*s) × Bool) × ↥(waveIndices x))))
    (C : Fin (m*s) × Bool → Matrix I I K) (word : (Fin (m*s) → Fin 2) → List (Fin (m*s) × Bool))
    (out : Matrix (ChainEnd (m*s) d) I K) (input : Matrix I (ChainEnd (m*s) d) K)
    (τ : K →ₐ[ℚ] ℂ) (scale : ℕ) (W : ℝ) :
    let letters := fun a : (Fin (m*s) × Bool) × ↥(waveIndices x) => Z a.1 (u a.1 a.2)
    let factors := fun a : (Fin (m*s) × Bool) × ↥(waveIndices x) => U a.1 (u a.1 a.2)
    let base := fieldArray letters terms C word out input
    let product := fieldArray (fun a => fieldProduct (factors a)) terms
      (fun a => (C a).submatrix e e) word (out.submatrix id e) (input.submatrix e id)
    base = product ∧ (Nonempty (GridInput τ base scale W) ↔
      Nonempty (GridInput τ product scale W)) := by
  intro letters factors base product
  have eq : base = product := fieldArray_transport e letters factors
    (fun a => h a.1 _ (hu a.1 a.2 a.2.property)) terms C word out input
  exact ⟨eq, by rw [eq]⟩

end Q484.MovingCompare

