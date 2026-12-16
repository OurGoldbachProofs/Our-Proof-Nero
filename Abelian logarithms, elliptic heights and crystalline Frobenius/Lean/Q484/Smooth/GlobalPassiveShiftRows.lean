import Q484.Smooth.GlobalPassiveShift
namespace Q484.Smooth
open Q484.Compression Q484.Upper
open scoped Kronecker
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000

variable {A L Q Λ X F W I P Y : Type} {H : ℕ}

theorem globalPassiveShift_rows {X₀ : Type} [Fintype X₀] [DecidableEq X₀] {K : Type} [Field K] (τ : K →+* ℂ) {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (rows : X₀ ≃ RetainedBox full m J × X) (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (u : Fin k → ℤ)
    (Z : Λ → Matrix (RetainedBox full m J × X) (RetainedBox full m J × X) K) {r : ℕ}
    (hr : ∀ l, ((Z l).map τ - globalShiftBlock (RetainedBox full m J) fr M D u).rank ≤ r) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    (((globalBlocks Z).map τ).submatrix ((Equiv.refl Λ).prodCongr rows) ((Equiv.refl Λ).prodCongr rows) -
    passiveTransport (((Equiv.refl Λ).prodCongr rows).trans E) R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inl u) *
      passiveTransport R (((Equiv.refl Λ).prodCongr rows).trans E) (globalPassiveCore fr row idx D.transpose).transpose).rank ≤ Fintype.card Λ * r := by
  intro E R
  let p := (Equiv.refl Λ).prodCongr rows
  have h := globalPassiveShift_rank τ full m J lab fr orb row idx M D S q u Z hr
  have hh := (Matrix.rank_submatrix_le _ p p).trans h
  have hs (A B : Matrix (Λ × RetainedBox full m J × X) (Λ × RetainedBox full m J × X) ℂ) :
      (A - B).submatrix p p = A.submatrix p p - B.submatrix p p := rfl
  rw [hs, Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _,
    Spectral.gaugeSubmatrixMul _ (Equiv.refl _) _] at hh
  exact hh

end
end Q484.Smooth

