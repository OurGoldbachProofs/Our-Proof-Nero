import Q484.Compression.SeparatedGrid
import Q484.Readout.GridPhase

namespace Q484.Compression
open Q484.Readout
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

theorem tangent_expansion (z : (ι → ℤ) →+ ℂ) :
    tangentPairing (fun i => z (Pi.single i 1)) = z := by
  apply AddMonoidHom.ext
  intro x
  have h : (∑ i, x i • (Pi.single i 1 : ι → ℤ)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  change (∑ i, (x i : ℂ) * z (Pi.single i 1)) = z x
  conv_rhs => rw [← h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul]

set_option maxHeartbeats 900000 in
theorem tangent_tiles (a : ι) (u : ι → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    let s := gridFrequencySet N d q a
    let err := fun x : ι → ℤ => (s.card : ℝ)^2 * ε *
      (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖
    let node := fun (φ : AddChar H ℂ) (k : Fin m) =>
      frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val
    ∃ v : ι → ℂ, (∀ x, ‖tangentPairing v x - tangentPairing u x‖ ≤ err x) ∧
      (∀ R : ℝ, (∀ x ∈ s, ‖tangentPairing u x‖ + err x ≤ R) →
        ∀ φ k, ‖tangentPairing v (node φ k)‖ ≤ R) ∧
      ∀ φ i j, i ≠ j → ε / 3 ≤ ‖tangentPairing v (node φ j) - tangentPairing v (node φ i)‖ := by
  intro s err node
  obtain ⟨z,he,sep,_⟩ := separated_grid H q hq hsize hm a (tangentPairing u) M hw ε hε
  refine ⟨fun i => z (Pi.single i 1), ?_⟩
  rw [tangent_expansion]
  let e := tileGrouping H q hq (finDualGrid ι N) hsize hm
  let f := fun y => distinctFrequency N q a (e y).val
  have hf (y) : f y ∈ s := Finset.mem_image.mpr ⟨(e y).val, Finset.mem_univ _, rfl⟩
  have inj : Function.Injective f :=
    (distinctFrequency_injective N q a).comp (Subtype.val_injective.comp e.injective)
  refine ⟨he,?_,?_⟩
  · intro R hu φ k
    let x := f (φ,k)
    change ‖z x‖ ≤ R
    exact (show ‖z x‖ ≤ ‖tangentPairing u x‖ + ‖z x - tangentPairing u x‖ by
      simpa only [sub_add_cancel] using
        (norm_add_le (z x - tangentPairing u x) (tangentPairing u x)).trans_eq
          (add_comm _ _)).trans ((add_le_add le_rfl (he x)).trans (hu x (hf _)))
  · intro φ i j hij
    exact sep _ (hf (φ,j)) _ (hf (φ,i)) (fun h => hij (congrArg Prod.snd (inj h)).symm)

end Q484.Compression
