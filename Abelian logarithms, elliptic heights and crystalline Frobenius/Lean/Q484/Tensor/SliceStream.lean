import Q484.Tensor.SliceReal

namespace Q484.Tensor
open Q484.Criterion Q484.Smooth Q484.Spectral
noncomputable section

abbrev SlicePaths (H m N s t : ℕ) :=
  (Fin t → sliceWords m s × sliceEndpoint H m N s) ×
    (Fin t → sliceEndpoint H m N s)

def sliceEntries (H m N s t : ℕ) : SlicePaths H m N s t ≃
    ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t :=
  stationEntries t ((Equiv.prodAssoc _ _ _).trans (sliceCoords H m N s).symm)

def sliceStreams (H m N s t : ℕ) : SlicePaths H m N s t ≃
    StationStreams (m*s) (Fintype.card (sliceData H m N s)) t :=
  (sliceEntries H m N s t).trans (streamEntries _ _ t).symm

private theorem slice_norm_reindex {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (a : EuclideanSpace ℂ X) (b : EuclideanSpace ℂ Y)
    (h : ∀ x, a x = b (e x)) : ‖a‖ = ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv e _ _ fun x => by rw [h]

variable {H m N s t : ℕ} {I F : Type} [Fintype I] [DecidableEq I]
  [Field F] [NumberField F]

theorem slice_path_eq (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F) (x : SlicePaths H m N s t) :
    pathTensor (sliceMatrix ops word out input) x.1 x.2 =
      pathTensor (sliceStation ops out input) (sliceStreams H m N s t x).1
        (sliceStreams H m N s t x).2 := by
  simp only [pathTensor, Matrix.of_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  let p := ((x.1 k).1, (x.1 k).2, x.2 k)
  let q := (sliceCoords H m N s).symm p
  change _ = sliceStation ops out input q.1 q.2
  rw [sliceStation_eq, Prod.mk.eta, show sliceCoords H m N s q = p from
    (sliceCoords H m N s).apply_symm_apply p, sliceMatrix_sliceK]

set_option maxHeartbeats 1200000 in
theorem slice_stream_bounds (t : ℕ) (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F)
    (σ₀ : F →ₐ[ℚ] ℂ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hb : ∀ (σ : F →+* ℂ) i j, ‖σ (sliceMatrix ops word out input i j)‖ ≤ B)
    (he : Real.sqrt (∑ a, ‖σ₀ (sliceK ops word out input a) - exactTest N s m H a‖^2) ≤ ε) :
    let A := fun x : SlicePaths H m N s t => pathTensor (sliceMatrix ops word out input) x.1 x.2
    let Y := identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ sliceEntries H m N s t
    ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤
      Real.sqrt (Fintype.card (SlicePaths H m N s t)) * (t * ε * (1 + ε) ^ t) ∧
    ∀ σ, ‖embeddedArray A σ‖ ≤ Real.sqrt (Fintype.card (SlicePaths H m N s t)) * B ^ t := by
  intro A Y
  obtain ⟨hs,hr⟩ := sliceStation_bounds ops out input σ₀.toRingHom hb he
  obtain ⟨h₁,h₂⟩ := stream_real_bounds t (sliceStation ops out input) σ₀ hB hε
    (fun σ => hs σ.toRingHom) hr
  let e := sliceStreams H m N s t
  rw [Fintype.card_congr e]
  constructor
  · refine le_trans (le_of_eq (slice_norm_reindex e _ _ ?_)) h₁
    intro x
    have hy : streamEntries _ _ t (e x) = sliceEntries H m N s t x :=
      (streamEntries _ _ t).apply_symm_apply _
    change (Y x : ℂ) - ((σ₀ (A x)).re : ℂ) =
      (identityPower _ _ t (streamEntries _ _ t (e x)) : ℂ) -
        ((σ₀ (pathTensor (sliceStation ops out input) (e x).1 (e x).2)).re : ℂ)
    rw [hy]
    unfold A
    rw [slice_path_eq]
    rfl
  · intro σ
    refine le_trans (le_of_eq (slice_norm_reindex e _ _ ?_)) (h₂ σ)
    intro x
    exact congrArg σ (slice_path_eq ops out input x)

end
end Q484.Tensor
