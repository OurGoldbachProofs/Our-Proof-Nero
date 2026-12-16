import Q484.Smooth.SelectionPhaseBound
import Q484.Compression.SpectatorBlocks

namespace Q484.Upper
open Q484.Smooth Q484.Compression

def rightIndex (A L W I : Type) : A × (L × (W × I)) ≃ ((A × L) × W) × I :=
  (Equiv.prodAssoc A L (W × I)).symm.trans (Equiv.prodAssoc (A × L) W I).symm

theorem rightAlphabet {σ Λ W : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq Λ] [DecidableEq W] {k N : ℕ} [NeZero N]
    (full : Finset σ) (m L : ℕ) (S : Finset (Finset (Fin k)))
    (q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ)) (s : Finset (Fin k)) :
    let z := fun i : Fin k → Fin N => signedPhase
      (fun x => ∑ c : ↥S, (∏ j ∈ c.val, x j) • q c) s (fun r => (i r).val)
    let e := rightIndex (RetainedBox full m L) (↥full → Λ) W (Fin k → Fin N)
    (selectionAlphabet N S q (spectatorAction W (labelAction full m L))
      (Sum.inr s)).submatrix e e =
      Matrix.blockDiagonal (fun p : (↥full → Λ) × W × (Fin k → Fin N) =>
        phaseAction full m L (z p.2.2 p.2.1 p.1)) := by
  intro z e
  let A := fun i w l => phaseAction full m L (z i w l)
  have h := spectator_blocks (fun i w => Matrix.blockDiagonal (A i w))
  have h' := spectator_blocks (fun p : W × (Fin k → Fin N) => A p.2 p.1)
  rw [← h', ← h]
  rfl

theorem rightTransport {X Y A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (u : X → Y) (C : Matrix Y B ℂ) (P : Matrix B B ℂ)
    (D : Matrix B Y ℂ) :
    C.submatrix u e * P.submatrix e e * D.submatrix e u =
      (C * P * D).submatrix u u := by
  have h : C.submatrix u e * P.submatrix e e = (C * P).submatrix u e := by
    ext i j
    exact Fintype.sum_equiv e (fun k => C (u i) (e k) * P (e k) (e j))
      (fun k => C (u i) k * P k (e j)) (fun _ => rfl)
  rw [h]
  ext i j
  exact Fintype.sum_equiv e (fun k => (C * P) (u i) (e k) * D (e k) (u j))
    (fun k => (C * P) (u i) k * D k (u j)) (fun _ => rfl)

end Q484.Upper
