import Q484.Tensor.CompressedFactors
import Q484.Tensor.CompressedMain
import Q484.Tensor.CompressedEndpoints
import Q484.Tensor.AssignedOrder

namespace Q484.Tensor
open Q484.Upper Q484.Spectral Q484.Compression Q484.Smooth

variable {X H A I Λ : Type}
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

/-- Produce the five bounded matrices used by the signed rounding for one
embedding. All words use the same correction for a given bit and position. -/
theorem compressed_sample {s d ρ : ℕ}
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (B : Λ → Matrix X X ℂ) (M : Λ → A → Matrix H H ℂ)
    (terms : Fin s × Bool → List (ℂ × List Λ)) (C : Fin s × Bool → Matrix X X ℂ)
    (out : Matrix (ChainEnd s d) X ℂ) (input : Matrix X (ChainEnd s d) ℂ)
    (k : ℕ) (U V R T Y Z : ℝ)
    (hi : ∀ x y, ‖i x y‖ ≤ U) (hq : ∀ x y, ‖p x y‖ ≤ V)
    (ho : ∀ x y, ‖out x y‖ ≤ R) (hx : ∀ x y, ‖input x y‖ ≤ R)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hb : ∀ l x y, ‖B l x y‖ ≤ Y) (hm : ∀ l a x y, ‖M l a x y‖ ≤ Z)
    (hs : ∀ a x y, stationCost (Fintype.card X) Y (terms a) * Y + ‖C a x y‖ ≤ R)
    (ht : ∀ a, stationCost (Fintype.card H) Z (terms a) * Z ≤ T)
    (hk : T ≤ 2^k) (hd : (Fintype.card X : ℝ)^2 * U * R * V + T ≤ 2^k)
    (hl : (Fintype.card X : ℝ) * R * V ≤ 2^k)
    (hr : (Fintype.card X : ℝ) * R * U ≤ 2^k)
    (rank : ∀ a, (C a).rank + (((terms a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
      ((terms a).map fun t => (t.2.map fun l =>
        (i * B l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum) ≤ ρ) :
    ∃ (c : Fin s × Bool → Fin (Fintype.card A) → Matrix H H ℂ)
      (P : Fin s × Bool → Matrix (Fin (Fintype.card A) × (I × H)) (Fin ρ) ℂ)
      (Q : Fin s × Bool → Matrix (Fin ρ) (Fin (Fintype.card A) × (I × H)) ℂ)
      (L : Matrix (EndIndex s d) (Fin (Fintype.card A) × (I × H)) ℂ)
      (R' : Matrix (Fin (Fintype.card A) × (I × H)) (EndIndex s d) ℂ),
      (∀ j u x y, ‖c j u x y‖ ≤ 2^k) ∧ (∀ j x y, ‖P j x y‖ ≤ 2^k) ∧
      (∀ j x y, ‖Q j x y‖ ≤ 2^k) ∧ (∀ x y, ‖L x y‖ ≤ 2^k) ∧
      (∀ x y, ‖R' x y‖ ≤ 2^k) ∧
      orbitSlice (fun a => station B (terms a) + C a) (fun w => word (reversedBits s w)) out input =
        orbitSlice (fun u => assignedBlocks (repeatedInput I (c u)) + P u * Q u)
          (fun w => word (reversedBits s w)) L R' := by
  obtain ⟨hc,ht'⟩ := compressedMain I M terms hZ hm ht
  obtain ⟨hl',hr'⟩ := assigned_compressed_endpoints i p out input hi hq ho hx
  have h (a : Fin s × Bool) (x y : X) : ‖(station B (terms a) + C a) x y‖ ≤ R := by
    rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add
      (selected_station_norm B Y hY hb (terms a) x y) le_rfl).trans (hs a x y))
  obtain ⟨P,Q,hP,hQ,he⟩ := assigned_compressed_factors i p hp B M terms C out input
    (fun w => word (reversedBits s w)) U V R T hi hq h ht' rank
  let J := inclusion (assignedEquiv H A I).toEmbedding
  exact ⟨fun a j => station (fun l => M l ((Fintype.equivFin A).symm j)) (terms a),
    P,Q,out * p * J.transpose,J * (i * input),
    fun a j x y => (hc a _ x y).trans hk,
    fun a x y => (hP a x y).trans (one_le_pow₀ (by norm_num)),
    fun a x y => (hQ a x y).trans hd,
    fun x y => (hl' x y).trans hl, fun x y => (hr' x y).trans hr,he⟩

end Q484.Tensor
