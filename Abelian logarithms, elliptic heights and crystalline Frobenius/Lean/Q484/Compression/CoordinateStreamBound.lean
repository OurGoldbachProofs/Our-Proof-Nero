import Q484.Compression.OrbitExactBound
import Q484.Compression.PhysicalOrbit
import Q484.Compression.FreeAtomInput
import Q484.Smooth.CoordinateInput
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical

variable {σ Λ D κ W : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D]
    {k n₀ N : ℕ} [Fintype W] [DecidableEq W] [NeZero N]
    (H : AddSubgroup (Fin n₀ → ZMod N)) [Fintype H]
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

theorem coordinate_stream_bound {Y Ξ : Type} [Fintype Y] [DecidableEq Y] {d₀ : ℕ}
    (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (p₀ : (↥full → D) × (W × (Fin k → Fin N))) (j₀ : ↥full)
    (p : Ξ → (Fin k → κ)) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (offset : Ξ → W → Fin k → κ → ℤ)
    (v₀ : ↥full → Λ → Fin n₀ → ZMod N) (B₀ : ↥full → Fin n₀ → ℂ)
    (rep : ↥full → D → Fin n₀ → ZMod N)
    (he : ∀ j t, v₀ j t = rep j (e t).1 + (e t).2.val)
    (Δ : W → (Fin k → κ) → ↥full → Fin n₀ → ℤ)
    (proper : W → (Fin k → κ) → σ → ℂ) (scalar : W → (Fin k → κ) → ℂ)
    (q : Fin n₀ → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (Fin n₀ → ZMod N) = N ^ Fintype.card (Fin n₀))
    (hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin n₀))
    (base : ↥full → Fin (tileRows d₀ (∏ i, q i)) → Fin n₀ → ℤ)
    (L₀ ε : ℝ) (hL : 1 ≤ L₀) (hε : 0 < ε)
    (hbnd : ∀ j, ∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖gridLabelB full B₀ j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin n₀) N) hsize hm (φ,k)).val)‖ ≤ L₀)
    (hgap : ∀ j, ∀ φ : AddChar H ℂ, ∀ a b : Fin m, a ≠ b →
      ε ≤ ‖gridLabelB full B₀ j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin n₀) N) hsize hm (φ,b)).val) -
        gridLabelB full B₀ j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin n₀) N) hsize hm (φ,a)).val)‖)
    (C : Matrix Y (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) ℂ)
    (R : Matrix (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)) Y ℂ)
    (hrc : R * C = 1) (hcr : C * R = 1)
    (a₁ b₁ : ℝ) (hc₁ : ∀ x y, ‖C x y‖ ≤ a₁) (hr₁ : ∀ x y, ‖R x y‖ ≤ b₁) :
    let z := gridLabelB full B₀
    let V := fun w a => atomPhase full (gridLabelA full v₀) z (Δ w a) (proper w a) (scalar w a)
    let v := V
    let b := fun w a => atomLinear full z (Δ w a) (proper w a)
    let d := fun w a (p : ↥full → D) => Complex.exp (scalar w a) *
      ∏ j, gridCharacter (fun i => (Δ w a j i : ZMod N)) (rep j (p j))
    let b₀ := fun u w j i => (offset u w j i : ℂ)
    let G := fun u (_ : W) (a : Fin k → κ) (j : Fin k) => if a j = p u j then (1 : ℤ) else 0
    let B := fun u (w : W) (a : Fin k → κ) (j : Fin k) => offset u w j (a j)
    let x := fun u => signedFrequency (N := N) (G u) (B u)
    let r := fun u l (k : W × (Fin k → Fin N)) i => ∑ a, (x u l k.2 k.1 a : ℂ) * b k.1 a i
    let c := fun u l (k : W × (Fin k → Fin N)) p => absorbPhase j₀
      (∏ a, d k.1 a p ^ x u l k.2 k.1 a) (fun _ => 1)
    let δ := fun u l (k : W × (Fin k → Fin N)) j => ∑ a, x u l k.2 k.1 a • Δ k.1 a j
    let η := (↥full → D) × (W × (Fin k → Fin N))
    let A := fun u => selectionAlphabet N Finset.univ (coordinatePhase v (b₀ u) (p u)) (spectatorAction W (labelAction full m J)) (letter u)
    let Z := fun b : Fin k → ℤ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
      ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ blockShiftLetter N W b)
    let Q := fun u l (p : η) => markedBlock (properTaylor full J
      (phaseCoupling (J + full.card*(m-1)) expWeight
        (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ) (identityMatrix σ) (r u l p.2) i) * MvPolynomial.X i))) p
    let shifts := fun u => Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : ↥full => (0 : Fin n₀ → ℤ))
      (fun l (p : η) => δ u l p.2) (letter u)
    let weights := fun u => Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : ↥full => (1 : ℂ))
      (fun l (p : η) => c u l p.2 p.1) (letter u)
    let indices := fun u => Sum.elim (fun _ : Fin k → ℤ => ({p₀} : Finset η)) (fun _ : Finset (Fin k) => Finset.univ) (letter u)
    let passive := fun u => Sum.elim (fun b => fun _ : η => Z b) (Q u) (letter u)
    let I := Fin (tileRows d₀ (∏ i, q i))
    let F := AddChar (faceBox (fun i => N * q i)) ℂ
    let wave := fun l p j (φ : F) =>
      weights l p j * φ (-(signedFaceShift (fun i => N * q i) (shifts l p j)))
    let boundary := fun l p j =>
      (paddedExceptions (fun i => N * q i) (shifts l p j) (tileRows d₀ (∏ i, q i))).card
    let cost := fun l => ∑ p ∈ indices l, (∑ j, boundary l p j *
      ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × F)) * (passive l p).rank
    let M := fun l (φ : ↥full → F) => ∑ p ∈ indices l, (∏ j, wave l p j (φ j)) • passive l p
    let Y' := (((JetIndex (fullᶜ).card J × η) × (↥full → F)) × (↥full → I))
    ∃ i : Matrix Y' Y ℂ, ∃ p : Matrix Y Y' ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((↥full → H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        ((∏ _j : ↥full, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * b₁)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((↥full → H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        (a₁ * ∏ _j : ↥full, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List Ξ, (i * (w.map fun l => C * A l * R).prod * p -
        repeatedBlock (↥full → I) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => M l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card Y else 0) + (w.map cost).sum := by
  intro z V v b d b₀ G B x r c δ η A Z Q shifts weights indices passive
  let X := RetainedBox full m J × (↥full → Λ)
  let a := (Equiv.prodAssoc X W (Fin k → Fin N)).trans (labelEquiv H full m J e (W × (Fin k → Fin N)))
  refine orbit_exact_bound H q hq hsize hm base z L₀ ε hL hε hbnd hgap shifts weights indices passive a C R hrc hcr a₁ b₁ hc₁ hr₁ A ?_
  intro u
  have ha := free_atom_input H full v₀ B₀ e rep he Δ proper scalar
  have hi := coordinateInput v (offset u) (p u)
  exact physical_grid H full m J e p₀ j₀ (coordinateProjection W) (b₀ u)
    (fun _ j => Pi.single (p u j) 1) (G u) (B u) hi.1 hi.2.1 v b d Δ z
      ha.1 ha.2.1 ha.2.2 (letter u)

end Q484.Compression

