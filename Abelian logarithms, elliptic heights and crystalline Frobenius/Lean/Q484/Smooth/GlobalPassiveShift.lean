import Q484.Smooth.GlobalPassiveAction
namespace Q484.Smooth
open Q484.Compression Q484.Upper
open scoped Kronecker
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000

variable {A L Q Λ X F W I P Y : Type} {H : ℕ}

def globalShiftFrequency {k n : ℕ} [NeZero n] [DecidableEq W]
    (fr : W × (Fin k → Fin n) ≃ F) (u : Fin k → ℤ) :=
  (blockShiftLetter n W u).submatrix fr.symm fr.symm

def globalShiftBlock {k n : ℕ} [NeZero n] [DecidableEq W] [Fintype F]
    (A' : Type) [Fintype A'] [DecidableEq A']
    (fr : W × (Fin k → Fin n) ≃ F) (M : Matrix X F ℂ) (D : Matrix F X ℂ) (u : Fin k → ℤ) :=
  ((1 : Matrix A' A' ℂ) ⊗ₖ M) * ((1 : Matrix A' A' ℂ) ⊗ₖ globalShiftFrequency fr u) *
    ((1 : Matrix A' A' ℂ) ⊗ₖ D)

theorem globalPassiveShift {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (u : Fin k → ℤ) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    passiveTransport E R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inl u) *
      passiveTransport R E (globalPassiveCore fr row idx D.transpose).transpose =
      globalBlocks (fun _ : Λ => globalShiftBlock (RetainedBox full m J) fr M D u) := by
  intro E R
  let A := RetainedBox full m J
  let c := globalPassiveCol lab fr A
  let b := c.trans (globalBlocksIndex Λ A F)
  have hmid : (Matrix.blockDiagonal (fun _ : Λ =>
      ((1 : Matrix A A ℂ) ⊗ₖ globalShiftFrequency fr u))).submatrix b b =
      blockShiftLetter n ((A × (↥full → T)) × (Q × W)) u := by
    ext ⟨⟨⟨x,l⟩,q₁,w⟩,i⟩ ⟨⟨⟨y,h⟩,q₂,v⟩,j⟩ : 1
    simp only [b,c,Equiv.trans_apply,globalPassiveCol,globalBlocksIndex,Equiv.coe_fn_mk,
      Matrix.submatrix_apply,Matrix.blockDiagonal_apply,Matrix.kronecker_apply,
      globalShiftFrequency,blockShiftLetter,Equiv.symm_apply_apply,lab.symm.injective.eq_iff,
      Matrix.one_apply,Prod.map, id_eq,Prod.mk.injEq]
    split_ifs <;> (try simp only [mul_one,mul_zero]) <;> first | rfl | exfalso; tauto
  dsimp only [E,R]
  rw [← globalPassiveTransport lab orb fr row idx M, ← globalPassiveTransportD lab orb fr row idx D]
  unfold globalBlocks globalShiftBlock
  rw [Matrix.blockDiagonal_mul (fun _ : Λ => ((1 : Matrix A A ℂ) ⊗ₖ M) *
        ((1 : Matrix A A ℂ) ⊗ₖ globalShiftFrequency fr u)) (fun _ => ((1 : Matrix A A ℂ) ⊗ₖ D)),
    Matrix.blockDiagonal_mul (fun _ : Λ => ((1 : Matrix A A ℂ) ⊗ₖ M))
      (fun _ => ((1 : Matrix A A ℂ) ⊗ₖ globalShiftFrequency fr u)),
    Spectral.gaugeSubmatrixMul Prod.swap b Prod.swap,
    Spectral.gaugeSubmatrixMul Prod.swap b b, hmid]
  rfl

theorem globalPassiveShift_rank {K : Type} [Field K] (τ : K →+* ℂ) {σ T : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype Λ] [DecidableEq Λ] [Fintype F] [DecidableEq F]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq P] {k n : ℕ} [NeZero n]
    (full : Finset σ) (m J : ℕ)
    (lab : Λ ≃ (↥full → T) × Q) (fr : W × (Fin k → Fin n) ≃ F)
    (orb : RetainedBox full m J × (↥full → T) ≃ P × Y)
    (row : (Q × X) × P ≃ Fin H) (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (M : Matrix X F ℂ) (D : Matrix F X ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (u : Fin k → ℤ)
    (Z : Λ → Matrix (RetainedBox full m J × X) (RetainedBox full m J × X) K) {r : ℕ}
    (hr : ∀ l, ((Z l).map τ - globalShiftBlock (RetainedBox full m J) fr M D u).rank ≤ r) :
    let E := globalPassiveRow lab orb row
    let R := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    ((globalBlocks Z).map τ -
    passiveTransport E R (globalPassiveCore fr row idx M) *
      selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J)) (Sum.inl u) *
      passiveTransport R E (globalPassiveCore fr row idx D.transpose).transpose).rank ≤ Fintype.card Λ * r := by
  intro E R
  dsimp only [E,R]
  rw [globalPassiveShift full m J lab fr orb row idx M D S q u]
  let B := fun _ : Λ => globalShiftBlock (RetainedBox full m J) fr M D u
  have he : (globalBlocks Z).map τ - globalBlocks B =
      (Matrix.blockDiagonal (fun l => (Z l).map τ) - Matrix.blockDiagonal B).submatrix
        Prod.swap Prod.swap := by
    ext ⟨l,x⟩ ⟨h,y⟩ : 1
    by_cases hl : l = h <;> simp [globalBlocks, Matrix.blockDiagonal_apply, hl]
  rw [he]
  refine (Matrix.rank_submatrix_le _ _ _).trans
    ((Compression.rank_blockDiagonal_sub_le _ _).trans ?_)
  simpa [B] using (Finset.sum_le_sum (s := Finset.univ) (fun l _ => hr l))

end
end Q484.Smooth
