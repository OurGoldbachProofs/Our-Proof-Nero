import Q484.Compression.PhysicalGrid
import Q484.Compression.OrbitExact
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor
open scoped Kronecker Classical

variable {σ Λ D A₀ τ E W : Type*} [Fintype σ] [DecidableEq σ] [Fintype A₀]
    [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D]
    [AddCommGroup E] [Module ℂ E] {k : ℕ} [Fintype W] [DecidableEq W]
    [Fintype τ] [DecidableEq τ] {N n : ℕ} [NeZero N] [NeZero n]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

theorem physical_orbit {Y : Type*} [Fintype Y] [DecidableEq Y] {d₀ : ℕ} (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (p₀ : (↥full → D) × (W × (Fin k → Fin n)))
    (j₀ : ↥full)
    (l : W → A₀ → Fin k → (E →ₗ[ℂ] ℂ)) (b₀ g : W → Fin k → E)
    (G B : W → A₀ → Fin k → ℤ)
    (hg : ∀ w a j, l w a j (g w j) = (G w a j : ℂ))
    (hb₀ : ∀ w a j, l w a j (b₀ w j) = (B w a j : ℂ))
    (v : W → A₀ → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → A₀ → σ → ℂ) (d : W → A₀ → (↥full → D) → ℂ)
    (Δ : W → A₀ → ↥full → τ → ℤ) (z : ↥full → ((τ → ℤ) →+ ℂ))
    (hb : ∀ w a t, (v w a t).2 = b w a)
    (hd : ∀ w a t, Complex.exp (v w a t).1 =
      d w a (fun j => (e (t j)).1) * ∏ j, gridLabel H (Δ w a j) (e (t j)).2)
    (hz : ∀ w a (j : ↥full), b w a j.val = z j (Δ w a j))
    (q : τ → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (τ → ZMod N) = N ^ Fintype.card τ)
    (hm : m * Nat.card H = d₀ * N ^ Fintype.card τ)
    (base : ↥full → Fin (tileRows d₀ (∏ i, q i)) → τ → ℤ)
    (sep : ∀ j, ∀ φ : AddChar H ℂ, Function.Injective (fun a : Fin m =>
      z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid τ N) hsize hm (φ,a)).val)))
    (C : Matrix Y (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin n)) ℂ)
    (R : Matrix (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin n)) Y ℂ)
    (hrc : R * C = 1) (hcr : C * R = 1) :
    let x := signedFrequency (N := n) G B
    let r := fun l (k : W × (Fin k → Fin n)) i => ∑ a, (x l k.2 k.1 a : ℂ) * b k.1 a i
    let c := fun l (k : W × (Fin k → Fin n)) p => absorbPhase j₀
      (∏ a, d k.1 a p ^ x l k.2 k.1 a) (fun _ => 1)
    let δ := fun l (k : W × (Fin k → Fin n)) j => ∑ a, x l k.2 k.1 a • Δ k.1 a j
    let η := (↥full → D) × (W × (Fin k → Fin n))
    let X := RetainedBox full m J × (↥full → Λ)
    let a := (Equiv.prodAssoc X W (Fin k → Fin n)).trans (labelEquiv H full m J e (W × (Fin k → Fin n)))
    let A := selectionAlphabet n Finset.univ (physicalCoefficient l v b₀ g) (spectatorAction W (labelAction full m J))
    let Z := fun b : Fin k → ℤ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
      ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ blockShiftLetter n W b)
    let Q := fun l (p : η) => markedBlock (properTaylor full J
      (phaseCoupling (J + full.card*(m-1)) expWeight
        (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ) (identityMatrix σ) (r l p.2) i) * MvPolynomial.X i))) p
    let shifts := Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : ↥full => (0 : τ → ℤ))
      (fun l (p : η) => δ l p.2)
    let weights := Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : ↥full => (1 : ℂ))
      (fun l (p : η) => c l p.2 p.1)
    let indices := Sum.elim (fun _ : Fin k → ℤ => ({p₀} : Finset η)) (fun _ : Finset (Fin k) => Finset.univ)
    let passive := Sum.elim (fun b => fun _ : η => Z b) Q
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
      ∀ w : List ((Fin k → ℤ) ⊕ Finset (Fin k)), (i * (w.map fun l => C * A l * R).prod * p -
        repeatedBlock (↥full → I) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => M l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card Y else 0) + (w.map cost).sum := by
  intro x r c δ η X a A Z Q shifts weights indices passive
  exact orbit_exact H q hq hsize hm base z sep shifts weights indices passive a C R hrc hcr A
    (physical_grid H full m J e p₀ j₀ l b₀ g G B hg hb₀ v b d Δ z hb hd hz)

end Q484.Compression
