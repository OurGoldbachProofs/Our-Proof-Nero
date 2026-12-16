import Q484.Smooth.GlobalShiftLift
import Q484.Smooth.GlobalPassiveShiftRows
import Q484.Tensor.Rank

namespace Q484.Smooth
open Q484.Compression Q484.Upper Q484.Tensor
open scoped Kronecker
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096

variable {R G K Λ : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Fintype Λ] [DecidableEq Λ] [Field K] {d J s : ℕ} {B ε : ℝ}

theorem globalShift_main_split (A : Type) [Fintype A] [DecidableEq A]
    (τ : K →+* ℂ) (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hz : ∀ r i j, ‖Z r i j‖ ≤ B)
    (h : ∀ r, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U r).map τ = Z r + L + E ∧ L.rank ≤ s ∧ ∀ i j, ‖E i j‖ ≤ ε)
    {t : ℕ} :
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    ∀ P : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJoint A Z) - P).rank ≤ t →
      ∃ L E : Matrix X X ℂ, (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
        P + L + E ∧
      L.rank ≤ Fintype.card Λ * (Fintype.card A * (Fintype.card R * s *
        Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1))) + t ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card R : ℝ) * ε * (B + ε)^(Fintype.card R - 1) := by
  intro X P hP
  obtain ⟨L,E,he,hL,hE⟩ := globalShift_lift Λ A τ U Z hB hε hz h
  refine ⟨L + (globalBlocks (fun _ : Λ => globalShiftJoint A Z) - P), E, ?_,
    (rankSumBound _ _).trans (Nat.add_le_add hL hP), hE⟩
  rw [he]
  abel

theorem globalShift_main_transport {Q W T σ P Y : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq T] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [DecidableEq P]
    {k n H : ℕ} [NeZero n]
    (full : Finset σ) (m J₀ : ℕ)
    (lab : Λ ≃ (↥full → T) × Q)
    (fr : W × (Fin k → Fin n) ≃ (R → JetIndex d J × G))
    (orb : RetainedBox full m J₀ × (↥full → T) ≃ P × Y)
    (row : (Q × (R → JetIndex d J × G)) × P ≃ Fin H)
    (idx : (Fin k → Fin n) × ((Q × W) × P) ≃ Fin H)
    (M D : Matrix (R → JetIndex d J × G) (R → JetIndex d J × G) ℂ)
    (S : Finset (Finset (Fin k))) (q : ↥S → Q × W → (↥full → T) → ℂ × (σ → ℂ))
    (u : Fin k → ℤ)
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) {r : ℕ}
    (hr : (((1 : Matrix (RetainedBox full m J₀) (RetainedBox full m J₀) ℂ) ⊗ₖ jointMatrix Z) -
      globalShiftBlock (RetainedBox full m J₀) fr M D u).rank ≤ r) :
    let rows := multiJointRows (RetainedBox full m J₀) R G d J
    let E := ((Equiv.refl Λ).prodCongr rows).trans (globalPassiveRow lab orb row)
    let F := passiveEquiv (spectatorEquiv orb (Q × W)) idx
    (globalBlocks (fun _ : Λ => globalShiftJoint (RetainedBox full m J₀) Z) -
      passiveTransport E F (globalPassiveCore fr row idx M) *
        selectionAlphabet n S q (spectatorAction (Q × W) (labelAction full m J₀)) (Sum.inl u) *
        passiveTransport F E (globalPassiveCore fr row idx D.transpose).transpose).rank ≤
      Fintype.card Λ * r := by
  intro rows E F
  let A := RetainedBox full m J₀
  let B := (1 : Matrix A A ℂ) ⊗ₖ jointMatrix Z
  let f := (Equiv.refl Λ).prodCongr rows
  have he : globalBlocks (fun _ : Λ => globalShiftJoint A Z) =
      ((globalBlocks (fun _ : Λ => B)).map (RingHom.id ℂ)).submatrix f f := by
    ext ⟨l,i⟩ ⟨k,j⟩ : 1
    by_cases hl : l = k <;>
      simp [globalBlocks, Matrix.blockDiagonal_apply, hl, f, B, globalShiftJoint, rows, A] <;> rfl
  rw [he]
  exact globalPassiveShift_rows (RingHom.id ℂ) full m J₀ lab fr orb row idx rows M D S q u
    (fun _ => B) (r := r) (fun _ => hr)

end Q484.Smooth

