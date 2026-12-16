import Q484.Compression.AssembleWeighted
import Q484.Compression.CoordinateRatio
import Q484.Compression.SignedBoundary
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

def weightedFee (D κ W : Type) (k m J d₀ N : ℕ) (full : Finset σ)
    (q : Fin n₀ → ℕ) [Fintype D] [Fintype κ] [Fintype W]
    [∀ i, NeZero (N * q i)] (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ) : ℕ :=
  let n := fun i => N * q i
  let r := tileRows d₀ (∏ i, q i)
  let size := Fintype.card (Fin r × AddChar (faceBox n) ℂ)
  (∑ j : ↥full, (Fintype.card (faceBox n) +
      r * ∑ i, Fintype.card (Fin k → κ) * ((∏ t, U t) * V j i) *
        Fintype.card (faceBox n) / n i) * ∏ _t ∈ Finset.univ.erase j, size) *
    Fintype.card (JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N))))

namespace WeightedInputs
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : WeightedInputs Ξ X D κ W k m J d₀ N full q)

theorem cost_le (l : Ξ) (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
    (hU : ∀ s i w a, (u.x l s i w a).natAbs ≤ ∏ t, U t)
    (hV : ∀ w a j i, (u.Δ w a j i).natAbs ≤ V j i) :
    u.cost l ≤ weightedFee D κ W k m J d₀ N full q U V := by
  let z := gridLabelB full u.B₀
  let b := fun w a => atomLinear full z (u.Δ w a) (u.proper w a)
  let x := u.x l
  let r := fun s (t : W × (Fin k → Fin N)) i => ∑ a, (x s t.2 t.1 a : ℂ) * b t.1 a i
  let η := (↥full → D) × (W × (Fin k → Fin N))
  let Z := fun b : Fin k → ℤ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
    ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ blockShiftLetter N W b)
  let Q := fun s (p : η) => properTaylor full J
    (phaseCoupling (J + full.card*(m-1)) expWeight
      (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ)
        (identityMatrix σ) (r s p.2) i) * MvPolynomial.X i))
  let δ := fun s (p : η) j => ∑ a, x s p.2.2 p.2.1 a • u.Δ p.2.1 a j
  refine alphabet_boundary (fun i => N * q i) (tileRows d₀ (∏ i, q i))
    (Fintype.card (Fin (tileRows d₀ (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ))
    (fun j i => Fintype.card (Fin k → κ) * ((∏ t, U t) * V j i)) u.p₀ Z Q δ
    (fun i => NeZero.pos (N * q i)) (u.letter l) ?_
  intro s _ p j i
  simp only [δ, Finset.sum_apply, zsmul_eq_mul]
  suffices h : ∀ t : Finset (Fin k → κ),
      (∑ a ∈ t, x s p.2.2 p.2.1 a * u.Δ p.2.1 a j i).natAbs ≤
        t.card * ((∏ t, U t) * V j i) from h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm (t.card * _)]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hU s p.2.2 p.2.1 a) (hV p.2.1 a j i)

end WeightedInputs

theorem weightedFee_ratio (D κ W : Type) (k m J d₀ N : ℕ) (full : Finset σ)
    (q : Fin n₀ → ℕ) [Fintype D] [Fintype κ] [Fintype W]
    [∀ i, NeZero (N * q i)] (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ) (R L : ℕ)
    (hL : 2 * R^3 * full.card * (1 + n₀) ≤ L)
    (hr : L ≤ tileRows d₀ (∏ i, q i))
    (hs : ∀ j i, L * (Fintype.card (Fin k → κ) * ((∏ t, U t) * V j i)) ≤ N * q i) :
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    2 * weightedFee D κ W k m J d₀ N full q U V * R^3 ≤ Fintype.card Y' := by
  intro Y'
  let n := fun i => N * q i
  let r := tileRows d₀ (∏ i, q i)
  let size := Fintype.card (Fin r × AddChar (faceBox n) ℂ)
  let Y := JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))
  have he : Fintype.card Y' = size ^ Fintype.card ↥full * Fintype.card Y := by
    unfold Y' size Y r n
    simp only [Fintype.card_prod, Fintype.card_fun, mul_pow]
    ac_rfl
  rw [he]
  unfold weightedFee
  apply fee_slots
  intro j
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, AddChar.card_eq]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n₀)
  rw [show n₀.succ = 1 + n₀ by omega, ← Nat.mul_assoc, Nat.mul_comm (1+n₀)]
  refine (Nat.mul_le_mul_right _ hL).trans ?_
  exact fee_direction n (fun i => Fintype.card (Fin k → κ) *
    ((∏ t, U t) * V j i)) r L _ (fun i => NeZero.pos (N * q i)) hr (hs j)

end Q484.Compression
