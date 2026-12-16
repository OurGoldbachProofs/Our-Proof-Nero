import Q484.Tensor.AssignedBlocks
import Q484.Upper.Chain
import Q484.Smooth.RankFactor
import Q484.Compression.CorrectionBounds

namespace Q484.Tensor
open Q484.Upper Q484.Spectral Q484.Compression Q484.Smooth

variable {X H A I L S : Type}
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

/-- At the original stations the rank loss is charged before reindexing.
The maximum-minor factors are then chosen once per station. -/
theorem assigned_compressed_factors {s d ρ : ℕ}
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : S → List (ℂ × List L)) (C : S → Matrix X X ℂ)
    (out : Matrix (ChainEnd s d) X ℂ) (input : Matrix X (ChainEnd s d) ℂ)
    (word : (Fin s → Fin 2) → List S)
    (U V R T : ℝ) (hi : ∀ x y, ‖i x y‖ ≤ U) (hq : ∀ x y, ‖p x y‖ ≤ V)
    (hb : ∀ a x y, ‖(station B (terms a) + C a) x y‖ ≤ R)
    (ht : ∀ a x y, ‖(repeatedBlock I (Matrix.blockDiagonal
      (fun b => station (fun l => M l b) (terms a)))) x y‖ ≤ T)
    (hr : ∀ a, (C a).rank + (((terms a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
      ((terms a).map fun t => (t.2.map fun l =>
        (i * B l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum) ≤ ρ) :
    let J := inclusion (assignedEquiv H A I).toEmbedding
    ∃ (P : S → Matrix (Fin (Fintype.card A) × (I × H)) (Fin ρ) ℂ)
      (Q : S → Matrix (Fin ρ) (Fin (Fintype.card A) × (I × H)) ℂ),
      (∀ a x k, ‖P a x k‖ ≤ 1) ∧
      (∀ a k y, ‖Q a k y‖ ≤ (Fintype.card X : ℝ)^2 * U * R * V + T) ∧
      orbitSlice (fun a => station B (terms a) + C a) word out input =
        orbitSlice (fun a => assignedBlocks (repeatedInput I
          (fun b => station (fun l => M l ((Fintype.equivFin A).symm b)) (terms a))) + P a * Q a)
          word (out * p * J.transpose) (J * (i * input)) := by
  intro J
  let e := assignedEquiv H A I
  let main := fun a => repeatedBlock I (Matrix.blockDiagonal
    (fun b => station (fun l => M l b) (terms a)))
  let D := fun a => i * (station B (terms a) + C a) * p - main a
  have rank (a : S) : (J * D a * J.transpose).rank ≤ ρ := by
    have h := station_compression i p hp B M (terms a) (C a)
    rw [rank_projection_sub_one i p hp] at h
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      (h.trans (hr a)))
  have bound (a : S) (x y : Fin (Fintype.card A) × (I × H)) :
      ‖(J * D a * J.transpose) x y‖ ≤ (Fintype.card X : ℝ)^2 * U * R * V + T := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    have h := inclusion_conjugate_entry e.toEmbedding (D a) x y
    exact (congrArg norm h).le.trans (correction_entry_bound i _ p _ hi (hb a) hq (ht a) x y)
  choose P Q he hu hv using fun a => boundedRankFactor _ (rank a) (bound a)
  refine ⟨P,Q,hu,hv,?_⟩
  have key (a : S) : assignedBlocks (repeatedInput I
        (fun b => station (fun l => M l ((Fintype.equivFin A).symm b)) (terms a))) + P a * Q a =
      J * (i * (station B (terms a) + C a) * p) * J.transpose := by
    rw [he, ← repeatedBlock_assigned_add I (fun b => station (fun l => M l b) (terms a)) (D a)]
    have hc : main a + D a = i * (station B (terms a) + C a) * p := by
      unfold D
      rw [add_comm, sub_add_cancel]
    exact congrArg (fun m => J * m * J.transpose) hc
  simp_rw [key]
  rw [orbitSlice_relabel e (fun a => i * (station B (terms a) + C a) * p) word (out * p) (i * input)]
  funext j
  exact congrArg (fun m : Matrix (ChainEnd s d) (ChainEnd s d) ℂ =>
    m (sliceIndex s d j).2.1 (sliceIndex s d j).2.2)
    (padded_chain i p hp (fun a => station B (terms a) + C a)
      (word (sliceIndex s d j).1) out input).symm

end Q484.Tensor
