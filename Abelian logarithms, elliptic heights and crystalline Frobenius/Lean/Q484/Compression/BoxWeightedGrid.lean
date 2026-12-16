import Q484.Compression.BoxAlphabetGrid
import Q484.Compression.PhaseWitness
noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker Classical

variable {σ Λ D A₀ τ R W L : Type*} [Fintype σ] [DecidableEq σ] [Fintype A₀]
    [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    [Fintype τ] [DecidableEq τ] {N n : ℕ} [NeZero N] [NeZero n]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem box_weighted_grid (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (p₀ : (↥full → D) × (W × (R → Fin n)))
    (j₀ : ↥full)
    (x : L → (R → Fin n) → W → A₀ → ℤ)
    (v : W → A₀ → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → A₀ → σ → ℂ) (d : W → A₀ → (↥full → D) → ℂ)
    (Δ : W → A₀ → ↥full → τ → ℤ) (z : ↥full → ((τ → ℤ) →+ ℂ))
    (hb : ∀ w a t, (v w a t).2 = b w a)
    (hd : ∀ w a t, Complex.exp (v w a t).1 =
      d w a (fun j => (e (t j)).1) * ∏ j, gridLabel H (Δ w a j) (e (t j)).2)
    (hz : ∀ w a (j : ↥full), b w a j.val = z j (Δ w a j)) :
    let u := fun l i w => ∑ a, (x l i w a : ℂ) • v w a
    let r := fun l (k : W × (R → Fin n)) i => ∑ a, (x l k.2 k.1 a : ℂ) * b k.1 a i
    let c := fun l (k : W × (R → Fin n)) p => absorbPhase j₀
      (∏ a, d k.1 a p ^ x l k.2 k.1 a) (fun _ => 1)
    let δ := fun l (k : W × (R → Fin n)) j => ∑ a, x l k.2 k.1 a • Δ k.1 a j
    let η := (↥full → D) × (W × (R → Fin n))
    let X := RetainedBox full m J × (↥full → Λ)
    let a := (Equiv.prodAssoc X W (R → Fin n)).trans (labelEquiv H full m J e (W × (R → Fin n)))
    let A := boxAlphabet n (fun l i => spectatorAction W (labelAction full m J) (u l i))
    let Z := fun b : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
      ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ b)
    let Q := fun l (p : η) => markedBlock (properTaylor full J
      (phaseCoupling (J + full.card*(m-1)) expWeight
        (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ) (identityMatrix σ) (r l p.2) i) * MvPolynomial.X i))) p
    let shifts := Sum.elim (fun _ : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => fun _ : η => fun _ : ↥full => (0 : τ → ℤ))
      (fun l (p : η) => δ l p.2)
    let weights := Sum.elim (fun _ : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => fun _ : η => fun _ : ↥full => (1 : ℂ))
      (fun l (p : η) => c l p.2 p.1)
    let indices := Sum.elim (fun _ : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => ({p₀} : Finset η)) (fun _ : L => Finset.univ)
    let passive := Sum.elim (fun b => fun _ : η => Z b) Q
    ∀ l, ((A l).submatrix a.symm a.symm - ∑ p ∈ indices l, piMatrix (fun j =>
      truncatedProductMatrix (m := m) (fun g i => weights l p j * gridLabel H (shifts l p j) g *
        z j (shifts l p j) ^ i.val / (i.val.factorial : ℂ))) ⊗ₖ passive l p).rank = 0 := by
  intro u r c δ
  have h := fun l (k : W × (R → Fin n)) => phase_witness H full j₀ e (x l k.2 k.1)
    (v k.1) (b k.1) (d k.1) (Δ k.1) z (hb k.1) (hd k.1) (hz k.1)
  exact box_alphabet_grid H full m J e p₀ u (identitySelections σ) (identityMatrix σ) r c δ z
    (fun l k => (h l k).1) (fun l k => (h l k).2.1) (fun l k => (h l k).2.2)

end Q484.Compression

