import Q484.MovingCompare.Grid
import Q484.Upper.GridIndex
import Q484.HeightGrid.StationMultiplier
import Q484.Tensor.SliceStream

namespace Q484.HeightGrid
open Q484.Tensor Q484.Criterion Q484.Smooth Q484.Spectral
noncomputable section

def stationTarget (H m N s t : ℕ) : SlicePaths H m N s t → ℝ :=
  identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ sliceEntries H m N s t

variable {H m N s t : ℕ}

theorem stationTarget_identity (H m N s t : ℕ) :
    stationTarget H m N s t ∘ (sliceEntries H m N s t).symm =
      identityPower (m*s) (Fintype.card (sliceData H m N s)) t := by
  funext x
  simp only [stationTarget, Function.comp_apply, Equiv.apply_symm_apply]

theorem stationTarget_one (t : ℕ) (hd : 0 < Fintype.card (sliceData H m N s)) :
    ∃ j, stationTarget H m N s t j = 1 := by
  let x : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t :=
    fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  refine ⟨(sliceEntries H m N s t).symm x, ?_⟩
  simp only [stationTarget, Function.comp_apply, Equiv.apply_symm_apply]
  exact (identityPower_slice _ _ _ x).mpr fun _ => ⟨rfl,rfl,rfl⟩

theorem stationTarget_coeff (x : SlicePaths H m N s t) :
    (stationTarget H m N s t x : ℂ) =
      ∏ k, exactTest N s m H ((x.1 k).1, (x.1 k).2, x.2 k) := by
  have he : streamEntries _ _ t (sliceStreams H m N s t x) = sliceEntries H m N s t x :=
    (streamEntries _ _ t).apply_symm_apply _
  unfold stationTarget
  rw [Function.comp_apply, ← he, stream_identity_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  let p := ((x.1 k).1, (x.1 k).2, x.2 k)
  let q := (sliceCoords H m N s).symm p
  change stationIdentity q.1 q.2 = exactTest N s m H p
  rw [← sliceIdentity (H := H) (m := m) (N := N) (s := s), Prod.mk.eta]
  exact congrArg (exactTest N s m H) ((sliceCoords H m N s).apply_symm_apply p)

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]

open Q484.Upper Q484.MovingCompare

private theorem station_target_norm {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (a : EuclideanSpace ℂ X) (b : EuclideanSpace ℂ Y)
    (h : ∀ x, a x = b (e x)) : ‖a‖ = ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv e _ _ fun x => by rw [h]

theorem stationTarget_norm (H m N s t : ℕ) :
    ‖traceVector (stationTarget H m N s t)‖ =
      arrayNorm (identityEntry (m*s) (Fintype.card (sliceData H m N s))) ^ t := by
  refine Eq.trans ?_ (tracePower_norm (identityEntry (m*s) (Fintype.card (sliceData H m N s))) t)
  change _ = ‖powerVector (identityEntry (m*s) (Fintype.card (sliceData H m N s))) t‖
  rw [identityEntry_power]
  exact station_target_norm (sliceEntries H m N s t) _ _ fun _ => rfl

theorem stationTarget_clears {d u : ℕ} {W : ℝ}
    (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F)
    (τ : F →ₐ[ℚ] ℂ) (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (grid : GridInput τ (sliceK ops word out input ∘ gridIndex w e) u W) :
    ∀ i j, IdealClears grid.G (sliceMatrix ops word out input i j) := by
  intro i j
  rw [sliceMatrix_sliceK]
  obtain ⟨x,hx⟩ := (gridIndex w e).surjective (i.1,i.2,j)
  rw [← hx]
  exact grid.clears x

private theorem station_grid_transfer {X : Type} [Fintype X] {d u : ℕ} {W : ℝ}
    (τ : F →ₐ[ℚ] ℂ) (base : Entry s d → F) (grid : GridInput τ base u W)
    (hu : 0 < u) (E : X ≃ ChainEntries s d t) (Y : X → ℝ) (Z : X → F)
    (hY : ∀ x, (Y x : ℂ) = (identityPower s d t (E x) : ℂ))
    (hZ : ∀ x, Z x = powerArray base t (E x)) :
    ‖traceVector Y - traceVector (fun j => (τ (Z j)).re)‖ ≤
      (t : ℝ) * ((2 : ℝ)^((u : ℝ)+1))^(t-1) * (2 : ℝ)^((u : ℝ)-(u : ℝ)^400) ∧
    ∀ σ, ‖embeddedArray Z σ‖ ≤ ((2 : ℝ)^W)^t := by
  obtain ⟨_,hall,hτ,hI,herr⟩ := grid.control hu
  constructor
  · refine le_trans (le_of_eq (station_target_norm E _ _ ?_))
      (realPower_error base t τ hτ hI herr)
    intro x
    change (Y x : ℂ) - ((τ (Z x)).re : ℂ) =
      (identityPower s d t (E x) : ℂ) - ((τ (powerArray base t (E x))).re : ℂ)
    rw [hY, hZ]
  · intro σ
    have hb : arrayNorm (fun j => σ (base j)) ≤ (2 : ℝ)^W :=
      (le_add_of_nonneg_right zero_le_one).trans (hall σ)
    refine le_trans (le_of_eq (station_target_norm E _ _ ?_))
      (embeddedPower_bound base t σ hb)
    intro x
    exact congrArg σ (hZ x)

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
theorem stationTarget_grid {d u : ℕ} {W : ℝ} (t : ℕ)
    (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F)
    (τ : F →ₐ[ℚ] ℂ) (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (grid : GridInput τ (sliceK ops word out input ∘ gridIndex w e) u W)
    (hu : 0 < u) {c : F} (hc : c ≠ 0) :
    let A := c • sliceMatrix ops word out input
    let Z := fun x : SlicePaths H m N s t => (c ^ t)⁻¹ * pathTensor A x.1 x.2
    0 < Fintype.card (sliceData H m N s) ∧
    ‖traceVector (stationTarget H m N s t) - traceVector (fun j => (τ (Z j)).re)‖ ≤
      (t : ℝ) * ((2 : ℝ)^((u : ℝ)+1))^(t-1) * (2 : ℝ)^((u : ℝ)-(u : ℝ)^400) ∧
    ∀ σ, ‖embeddedArray Z σ‖ ≤ ((2 : ℝ)^W)^t := by
  intro A Z
  let base := sliceK ops word out input ∘ gridIndex w e
  let E : SlicePaths H m N s t ≃ ChainEntries (m*s) d t :=
    stationEntries t ((Equiv.prodAssoc _ _ _).trans (gridIndex w e).symm)
  have hZ (x : SlicePaths H m N s t) : Z x = powerArray base t (E x) := by
    unfold Z A
    rw [station_path_cancel t _ c hc]
    simp only [pathTensor, Matrix.of_apply, powerArray]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [sliceMatrix_sliceK]
    let p := ((x.1 k).1, (x.1 k).2, x.2 k)
    exact congrArg (sliceK ops word out input) ((gridIndex w e).apply_symm_apply p).symm
  have hY (x : SlicePaths H m N s t) :
      (stationTarget H m N s t x : ℂ) = (identityPower (m*s) d t (E x) : ℂ) := by
    rw [stationTarget_coeff]
    change _ = traceVector (identityPower (m*s) d t) (E x)
    rw [← identityEntry_power]
    change _ = ∏ k, identityEntry (m*s) d (E x k)
    rw [← gridIndex_exact w e]
    refine Finset.prod_congr rfl fun k _ => ?_
    let p := ((x.1 k).1, (x.1 k).2, x.2 k)
    exact congrArg (exactTest N s m H) ((gridIndex w e).apply_symm_apply p).symm
  refine ⟨?_, station_grid_transfer τ base grid hu E (stationTarget H m N s t) Z hY hZ⟩
  rw [← Fintype.card_congr e, Fintype.card_fin]
  exact grid.hd

end
end Q484.HeightGrid
