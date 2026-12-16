import Q484.Compression.LabelEquiv
import Q484.Compression.LabelBlocks
import Q484.Compression.LabelPhase
import Q484.Compression.LabelSplit
import Q484.Compression.ProductBlocks
import Q484.Compression.MarkedGrid

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker Classical

variable {σ Λ D ι τ η : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
  [DecidableEq Λ] [DecidableEq D] [DecidableEq η] [Fintype τ] [DecidableEq τ]
  {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

theorem label_grid [Fintype D] [Fintype η] (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (u : η → (↥full → Λ) → ℂ × (σ → ℂ))
    (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ) (r : η → ι → ℂ)
    (c : η → (↥full → D) → ↥full → ℂ) (δ : η → ↥full → τ → ℤ)
    (h : ∀ k l, (u k l).2 = phaseCoordinates S E (r k))
    (hc : ∀ k l, Complex.exp (u k l).1 =
      ∏ j, c k (fun j => (e (l j)).1) j * gridLabel H (δ k j) (e (l j)).2)
    (z : ↥full → ((τ → ℤ) →+ ℂ))
    (hv : ∀ k (j : ↥full), phaseCoordinates S E (r k) j.val = z j (δ k j)) :
    let K := J + full.card*(m-1)
    let Q := fun k => phaseCoupling K expWeight
      (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates S E (r k) i) * MvPolynomial.X i)
    let B := fun (p : (↥full → D) × η) (j : ↥full) => truncatedProductMatrix (m := m)
      (fun g i => c p.2 p.1 j * gridLabel H (δ p.2 j) g *
        z j (δ p.2 j) ^ i.val / (i.val.factorial : ℂ))
    let T := Matrix.blockDiagonal (fun k => labelAction full m J (u k))
    let a := labelEquiv H full m J e η
    (T.submatrix a.symm a.symm - ∑ p, piMatrix (B p) ⊗ₖ
      markedBlock (properTaylor full J (Q p.2)) p).rank = 0 := by
  intro K Q B T a
  let f := ((labelSplit full m J e).prodCongr (Equiv.refl η)).trans
    (Equiv.prodAssoc _ _ η)
  let g := ((taylorReindex H full m J).prodCongr (Equiv.refl ((↥full → D) × η))).trans
    (Equiv.prodAssoc _ _ _)
  have hr := marked_reverse f T _ (label_blocks H full m J e u S E r c δ h hc)
  have ht : T.submatrix a.symm a.symm =
      (T.submatrix f.symm f.symm).submatrix g.symm g.symm := rfl
  rw [ht,hr]
  exact marked_grid H S E (fun p : (↥full → D) × η => r p.2) full m J
    (fun p => c p.2 p.1) (fun p => δ p.2) z (fun p => hv p.2)

end Q484.Compression
