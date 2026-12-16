import Q484.Compression.GridLabels
import Q484.Compression.BoundedRectangle

noncomputable section
namespace Q484.Compression
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1200000 in
theorem bounded_grid
    (base : Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : (ι → ℤ) →+ ℂ)
    (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 < ε) :
    let values := fun (φ : AddChar H ℂ) (k : Fin m) =>
      z (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)
    (∀ φ k, ‖values φ k‖ ≤ R) →
    (∀ φ i j, i ≠ j → ε ≤ ‖values φ j - values φ i‖) →
    let Y := Fin (tileRows d (∏ i, q i)) × AddChar (faceBox (fun i => N * q i)) ℂ
    ∃ i : Matrix Y (H × Fin m) ℂ, ∃ p : Matrix (H × Fin m) Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ Fintype.card (AddChar H ℂ × Fin m) *
        (1 * (((R+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) ∧
      (∀ x y, ‖p x y‖ ≤ Fintype.card (AddChar H ℂ × Fin m) * (R ^ m * 1)) ∧
      ∀ (δ : ι → ℤ) (c : ℂ),
      (i * truncatedProductMatrix (m := m)
        (fun t k => c * gridLabel H δ t * z δ ^ k.val / (k.val.factorial : ℂ)) * p -
        Matrix.diagonal (fun y : Y => c * y.2 (-(signedFaceShift (fun i => N * q i) δ)))).rank ≤
        (paddedExceptions (fun i => N * q i) δ (tileRows d (∏ i, q i))).card := by
  intro values hs hg Y
  let e := tileGrouping H q hq (finDualGrid ι N) hsize hm
  let b := fun r i => (N : ℤ) * base r i
  let nodes := fun φ k => z (frequency (fun i => N * q i) b (e (φ,k)).val)
  let emb := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨i,p,hp,hi,hp1,h⟩ := bounded_rectangle nodes R ε hR hε hs hg emb
  refine ⟨i,p,hp,hi,hp1,?_⟩
  intro δ c
  refine h _ _ _ _ _ ?_
  exact interior_labels (fun i => N * q i) b _ (tile_before_last N d q hq)
    e (fun v t => gridLabel H v t) z (gridLabel_add H)
    (gridLabel_grouped H q hq hsize hm base) δ

end Q484.Compression

