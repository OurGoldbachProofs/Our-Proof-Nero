import Q484.Readout.LabelGrid
import Q484.Compression.TangentTiles

namespace Q484.Compression
open Q484.Readout
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

theorem global_tangent {σ : Type} [Fintype σ] [DecidableEq σ] {n N d m : ℕ} [NeZero N]
    (full : Finset σ) (H : AddSubgroup (Fin n → ZMod N)) [Fintype H]
    (q : Fin n → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (Fin n → ZMod N) = N ^ Fintype.card (Fin n))
    (hm : m * Nat.card H = d * N ^ Fintype.card (Fin n))
    (a : Fin n) (u : ↥full → Fin n → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    let s := gridFrequencySet N d q a
    let err := fun x : Fin n → ℤ => (s.card : ℝ)^2 * (3*ε) *
      (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(x i : ℂ)‖
    let node := fun (φ : AddChar H ℂ) (k : Fin m) =>
      frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid (Fin n) N) hsize hm (φ,k)).val
    ∃ v : ↥full → Fin n → ℂ,
      (∀ j x, ‖gridLabelB full v j x - gridLabelB full u j x‖ ≤ err x) ∧
      (∀ L : ℝ, (∀ j, ∀ x ∈ s, ‖gridLabelB full u j x‖ + err x ≤ L) →
        ∀ j φ k, ‖gridLabelB full v j (node φ k)‖ ≤ L) ∧
      (∀ j φ i k, i ≠ k →
        ε ≤ ‖gridLabelB full v j (node φ k) - gridLabelB full v j (node φ i)‖) ∧
      ∃ L : ℝ, 1 ≤ L ∧ ∀ j φ k, ‖gridLabelB full v j (node φ k)‖ ≤ L := by
  intro s err node
  choose v he hb hg using fun j : ↥full =>
    tangent_tiles H q hq hsize hm a (u j) M hw (3*ε) (by positivity)
  refine ⟨v, he, fun L h j => hb j L (h j), ?_, ?_⟩
  · intro j φ i k hik
    exact (show ε ≤ 3*ε/3 by linarith).trans (hg j φ i k hik)
  · let f := fun p : ↥full × AddChar H ℂ × Fin m =>
      ‖gridLabelB full v p.1 (node p.2.1 p.2.2)‖
    refine ⟨max 1 (∑ p, f p), le_max_left _ _, ?_⟩
    intro j φ k
    exact (Finset.single_le_sum (f := f) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (j, φ, k))).trans (le_max_right _ _)

end Q484.Compression

