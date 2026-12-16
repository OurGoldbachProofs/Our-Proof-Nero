import Q484.Compression.GridPassive

noncomputable section
namespace Q484.Compression
open scoped Kronecker Classical

variable {R L J P η τ : Type*} [Fintype J] [DecidableEq J] [Fintype P]
    [Fintype η] [DecidableEq η] [Fintype τ] [DecidableEq τ]
    {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]

theorem grid_letters (m : ℕ) (z : J → ((τ → ℤ) →+ ℂ)) (p₀ : η)
    (A : R ⊕ L → Matrix ((J → H × Fin m) × P) ((J → H × Fin m) × P) ℂ)
    (Z : R → Matrix P P ℂ) (Q : L → η → Matrix P P ℂ)
    (δ : L → η → J → τ → ℤ) (c : L → η → J → ℂ)
    (hZ : ∀ r, A (.inl r) = (1 : Matrix (J → H × Fin m) (J → H × Fin m) ℂ) ⊗ₖ Z r)
    (hQ : ∀ l, (A (.inr l) - ∑ p, piMatrix (fun j => truncatedProductMatrix (m := m)
      (fun g i => c l p j * gridLabel H (δ l p j) g *
        z j (δ l p j) ^ i.val / (i.val.factorial : ℂ))) ⊗ₖ Q l p).rank = 0) :
    let shifts := Sum.elim (fun _ : R => fun _ : η => fun _ : J => (0 : τ → ℤ)) δ
    let weights := Sum.elim (fun _ : R => fun _ : η => fun _ : J => (1 : ℂ)) c
    let indices := Sum.elim (fun _ : R => ({p₀} : Finset η)) (fun _ : L => Finset.univ)
    let passive := Sum.elim (fun r => fun _ : η => Z r) Q
    ∀ l, (A l - ∑ p ∈ indices l, piMatrix (fun j => truncatedProductMatrix (m := m)
      (fun g i => weights l p j * gridLabel H (shifts l p j) g *
        z j (shifts l p j) ^ i.val / (i.val.factorial : ℂ))) ⊗ₖ passive l p).rank = 0 := by
  intro shifts weights indices passive l
  cases l with
  | inl r =>
    rw [hZ]
    simp only [indices, Sum.elim_inl, Finset.sum_singleton]
    exact grid_passive H m z (Z r)
  | inr l => exact hQ l

end Q484.Compression
