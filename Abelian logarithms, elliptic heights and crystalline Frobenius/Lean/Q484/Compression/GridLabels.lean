import Q484.Compression.TileGrouping
import Q484.Compression.TileLabels
import Q484.Compression.TileResidue
import Q484.Compression.DualGrid

noncomputable section
namespace Q484.Compression
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i)
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

def gridLabel (v : ι → ℤ) : AddChar H ℂ :=
  complexAddCharRestriction H (dualGrid ι N (fun i => (v i : ZMod N)))

theorem gridLabel_add (u v : ι → ℤ) (t : H) :
    gridLabel H (u + v) t = gridLabel H u t * gridLabel H v t := by
  have h : (fun i => ((u + v) i : ZMod N)) =
      (fun i => (u i : ZMod N)) + (fun i => (v i : ZMod N)) := by
    funext i
    simp
  unfold gridLabel
  rw [h,dualGrid_add]
  rfl

include hq in
theorem tile_coordinate (j : {j // tileRetained N d q j})
    (base : ι → ℤ) (i : ι) :
    (((N : ℤ) * base i + (j.val.2 i).val : ℤ) : ZMod N) =
      (((tileIndex N _ q j.val).2 i).val : ZMod N) := by
  obtain ⟨⟨u,x⟩,rfl⟩ := (tileEquiv N d q hq).surjective j
  have hx : (tileIndex N _ q (tileEquiv N d q hq (u,x)).val).2 = x :=
    congrArg Prod.snd ((tileEquiv N d q hq).symm_apply_apply (u,x))
  rw [hx]
  exact tileEquiv_frequency_zmod N d q hq u x base i

theorem gridLabel_grouped
    (base : Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (x : AddChar H ℂ × Fin m) (t : H) :
    gridLabel H (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base r i)
      (tileGrouping H q hq (finDualGrid ι N) hsize hm x).val) t = x.1 t := by
  let j := tileGrouping H q hq (finDualGrid ι N) hsize hm x
  have hf : (fun i => (frequency (fun i => N * q i)
      (fun r i => (N : ℤ) * base r i) j.val i : ZMod N)) =
      finGridEquiv ι N (tileIndex N _ q j.val).2 := by
    funext i
    exact tile_coordinate q hq j (base j.val.1) i
  unfold gridLabel
  rw [hf]
  exact tileGrouping_apply H q hq (finDualGrid ι N) hsize hm x t

end Q484.Compression
