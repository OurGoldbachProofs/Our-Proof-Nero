import Q484.Compression.AssembleGrid
import Q484.Compression.SignedBoundary
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

def coordinateFee (D κ W : Type) (k m J d₀ N : ℕ) (full : Finset σ)
    (q : Fin n₀ → ℕ) [Fintype D] [Fintype κ] [Fintype W]
    [∀ i, NeZero (N * q i)] (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ) : ℕ :=
  let n := fun i => N * q i
  let r := tileRows d₀ (∏ i, q i)
  let size := Fintype.card (Fin r × AddChar (faceBox n) ℂ)
  (∑ j : ↥full, (Fintype.card (faceBox n) +
      r * ∑ i, Fintype.card (Fin k → κ) * ((∏ t, (N - 1 + U t)) * V j i) *
        Fintype.card (faceBox n) / n i) * ∏ _t ∈ Finset.univ.erase j, size) *
    Fintype.card (JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N))))

namespace CoordinateInputs
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CoordinateInputs Ξ X D κ W k m J d₀ N full q)

theorem cost_le (l : Ξ) (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
    (hU : ∀ w j a, (u.offset l w j a).natAbs ≤ U j)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i) :
    u.cost l ≤ coordinateFee D κ W k m J d₀ N full q U V := by
  let G := fun (_ : W) (a : Fin k → κ) (j : Fin k) =>
    if a j = u.p l j then (1 : ℤ) else 0
  let B := fun (w : W) (a : Fin k → κ) (j : Fin k) => u.offset l w j (a j)
  have h : ∀ w a j, (N - 1) * (G w a j).natAbs + (B w a j).natAbs ≤ N - 1 + U j := by
    intro w a j
    refine Nat.add_le_add ?_ (hU w j (a j))
    unfold G
    split <;> simp
  let z := gridLabelB full u.B₀
  let b := fun w a => atomLinear full z (u.Δ w a) (u.proper w a)
  let x := signedFrequency (N := N) G B
  let r := fun s (t : W × (Fin k → Fin N)) i => ∑ a, (x s t.2 t.1 a : ℂ) * b t.1 a i
  let η := (↥full → D) × (W × (Fin k → Fin N))
  let Z := fun b : Fin k → ℤ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
    ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ blockShiftLetter N W b)
  let Q := fun s (p : η) => properTaylor full J
    (phaseCoupling (J + full.card*(m-1)) expWeight
      (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ)
        (identityMatrix σ) (r s p.2) i) * MvPolynomial.X i))
  exact signed_boundary G B u.Δ (fun i => N * q i) (tileRows d₀ (∏ i, q i))
    (Fintype.card (Fin (tileRows d₀ (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ))
    (fun t => N - 1 + U t) V h hV u.p₀ Z Q (fun i => NeZero.pos (N * q i)) (u.letter l)

end CoordinateInputs
end Q484.Compression
