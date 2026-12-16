import Q484.Compression.BoxAlphabet
import Q484.Compression.LabelGrid
import Q484.Compression.LabelPassive
import Q484.Compression.SpectatorLetters
import Q484.Compression.GridLetters

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker Classical

variable {σ Λ D ι τ R W L : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
    [Fintype τ] [DecidableEq τ] {N n : ℕ} [NeZero N] [NeZero n]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem box_alphabet_grid (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (p₀ : (↥full → D) × (W × (R → Fin n)))
    (u : L → (R → Fin n) → W → (↥full → Λ) → ℂ × (σ → ℂ))
    (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ)
    (r : L → W × (R → Fin n) → ι → ℂ)
    (c : L → W × (R → Fin n) → (↥full → D) → ↥full → ℂ)
    (δ : L → W × (R → Fin n) → ↥full → τ → ℤ)
    (z : ↥full → ((τ → ℤ) →+ ℂ))
    (h : ∀ l (k : W × (R → Fin n)) a, (u l k.2 k.1 a).2 = phaseCoordinates S E (r l k))
    (hc : ∀ l (k : W × (R → Fin n)) a, Complex.exp (u l k.2 k.1 a).1 =
      ∏ j, c l k (fun j => (e (a j)).1) j * gridLabel H (δ l k j) (e (a j)).2)
    (hv : ∀ l k (j : ↥full), phaseCoordinates S E (r l k) j.val = z j (δ l k j)) :
    let η := (↥full → D) × (W × (R → Fin n))
    let X := RetainedBox full m J × (↥full → Λ)
    let a := (Equiv.prodAssoc X W (R → Fin n)).trans (labelEquiv H full m J e (W × (R → Fin n)))
    let A := boxAlphabet n (fun l i => spectatorAction W (labelAction full m J) (u l i))
    let Z := fun b : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
      ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ b)
    let Q := fun l (p : η) => markedBlock (properTaylor full J
      (phaseCoupling (J + full.card*(m-1)) expWeight
        (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates S E (r l p.2) i) * MvPolynomial.X i))) p
    let shifts := Sum.elim (fun _ : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => fun _ : η => fun _ : ↥full => (0 : τ → ℤ))
      (fun l (p : η) => δ l p.2)
    let weights := Sum.elim (fun _ : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => fun _ : η => fun _ : ↥full => (1 : ℂ))
      (fun l (p : η) => c l p.2 p.1)
    let indices := Sum.elim (fun _ : Matrix (W × (R → Fin n)) (W × (R → Fin n)) ℂ => ({p₀} : Finset η)) (fun _ : L => Finset.univ)
    let passive := Sum.elim (fun b => fun _ : η => Z b) Q
    ∀ l, ((A l).submatrix a.symm a.symm - ∑ p ∈ indices l, piMatrix (fun j =>
      truncatedProductMatrix (m := m) (fun g i => weights l p j * gridLabel H (shifts l p j) g *
        z j (shifts l p j) ^ i.val / (i.val.factorial : ℂ))) ⊗ₖ passive l p).rank = 0 := by
  intro η X a A Z Q shifts weights indices passive
  let f := labelEquiv H full m J e (W × (R → Fin n))
  refine grid_letters H m z p₀ (fun l => (A l).submatrix a.symm a.symm) Z Q
    (fun l p => δ l p.2) (fun l p => c l p.2 p.1) ?_ ?_
  · intro b
    exact (box_passive f (labelAction full m J) u b).trans
      (label_passive H full m J e (b))
  · intro l
    have ht : (A (.inr l)).submatrix a.symm a.symm =
        (Matrix.blockDiagonal (fun k : W × (R → Fin n) =>
          labelAction full m J (u l k.2 k.1))).submatrix f.symm f.symm :=
      box_active f (labelAction full m J) u l
    rw [ht]
    exact label_grid H full m J e (fun k : W × (R → Fin n) => u l k.2 k.1)
      S E (r l) (c l) (δ l) (h l) (hc l) z (hv l)

end Q484.Compression



