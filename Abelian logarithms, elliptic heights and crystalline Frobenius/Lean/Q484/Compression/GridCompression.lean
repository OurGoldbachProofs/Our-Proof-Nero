import Q484.Compression.GridLabels
import Q484.Compression.Rectangle

noncomputable section
namespace Q484.Compression
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1200000 in
theorem grid_compression
    (base : Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : (ι → ℤ) →+ ℂ)
    (sep : ∀ φ : AddChar H ℂ, Function.Injective (fun k : Fin m =>
      z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val))) :
    let Y := Fin (tileRows d (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ
    ∃ i : Matrix Y (H × Fin m) ℂ, ∃ p : Matrix (H × Fin m) Y ℂ, p * i = 1 ∧
      ∀ (δ : ι → ℤ) (c : ℂ),
      (i * truncatedProductMatrix (m := m)
        (fun t k => c * gridLabel H δ t * z δ ^ k.val / (k.val.factorial : ℂ)) * p -
        Matrix.diagonal (fun y : Y => c * y.2 (-(signedFaceShift (fun i => N * q i) δ)))).rank ≤
        (paddedExceptions (fun i => N * q i) δ (tileRows d (∏ i, q i))).card := by
  intro Y
  let e := tileGrouping H q hq (finDualGrid ι N) hsize hm
  let b := fun r i => (N : ℤ) * base r i
  let nodes := fun φ k => z (frequency (fun i => N * q i) b (e (φ,k)).val)
  let emb := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨i,p,hp,h⟩ := compress_rectangle nodes sep emb
  refine ⟨i,p,hp,?_⟩
  intro δ c
  refine h _ _ _ _ _ ?_
  exact interior_labels (fun i => N * q i) b _ (tile_before_last N d q hq)
    e (fun v t => gridLabel H v t) z (gridLabel_add H)
    (gridLabel_grouped H q hq hsize hm base) δ

end Q484.Compression
