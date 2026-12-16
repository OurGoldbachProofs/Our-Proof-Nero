import Q484.Compression.CoordinateStreamBound
import Q484.Compression.PassiveCoset
import Q484.Compression.CosetReindex
import Q484.Compression.ReindexRank
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical

variable {σ Λ D κ W : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D]
    {k n₀ N : ℕ} [Fintype W] [DecidableEq W] [NeZero N]
    (H : AddSubgroup (Fin n₀ → ZMod N)) [Fintype H]
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4500000

theorem coordinate_coset_stream_bound {Y Ξ : Type} [Fintype Y] [DecidableEq Y] {d₀ : ℕ}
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
    let M' := cosetLetter M
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) × ((↥full → F) × (↥full → D))) × (↥full → I))
    ∃ i : Matrix Y' Y ℂ, ∃ p : Matrix Y Y' ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((↥full → H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        ((∏ _j : ↥full, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * b₁)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((↥full → H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        (a₁ * ∏ _j : ↥full, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List Ξ, (i * (w.map fun l => C * A l * R).prod * p -
        repeatedBlock (↥full → I) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => M' l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card Y else 0) + (w.map cost).sum := by
  intro z V v b d b₀ G B x r c δ η A Z Q shifts weights indices passive I F wave boundary cost M M' Y'
  have hpv : ∀ u t, cosetPreserving (passive u t) := by
    intro u t
    unfold passive
    cases letter u with
    | inl a => exact coset_shift _ _ (blockShiftLetter N W a)
    | inr l =>
      simp only [Sum.elim_inr, Q]
      exact coset_marked _ _
  have hM : ∀ u φ, cosetPreserving (M u φ) :=
    fun u φ => coset_weighted_sum (indices u) (fun t => ∏ j, wave u t j (φ j))
      (passive u) (hpv u)
  obtain ⟨i, π, hπi, hi, hπ, hw⟩ := coordinate_stream_bound H full m J e p₀ j₀ p
    letter offset v₀ B₀ rep he Δ proper scalar q hq hsize hm base L₀ ε
    hL hε hbnd hgap C R hrc hcr a₁ b₁ hc₁ hr₁
  let E := cosetEquiv (↥full → I) (↥full → F) (JetIndex (fullᶜ).card J)
    (↥full → D) (W × (Fin k → Fin N))
  refine ⟨i.submatrix E id, π.submatrix id E, reindex_retraction E i π hπi,
    fun x y => hi (E x) y, fun x y => hπ x (E y), ?_⟩
  intro w
  dsimp only [M']
  rw [← coset_reindex (↥full → I) M hM w]
  refine (reindex_transport_rank E i π _ _).trans ?_
  rw [show Fintype.card Y' = _ from Fintype.card_congr E]
  exact hw w

end Q484.Compression
