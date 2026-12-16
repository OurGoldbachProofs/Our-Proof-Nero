import Q484.Compression.Tile
import Q484.Compression.Regroup

noncomputable section
namespace Q484.Compression

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    [Fintype G] [Fintype (AddChar G ℂ)] (H : AddSubgroup G)
    {N d m w : ℕ} (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (chars : (ι → Fin N) ≃ AddChar G ℂ)
    (hsize : Nat.card G = N ^ w) (hm : m * Nat.card H = d * N ^ w)

include hq hsize hm in
theorem exists_tileGrouping :
    ∃ e : (AddChar H ℂ × Fin m) ≃ {j // tileRetained N d q j},
      ∀ y, complexAddCharRestriction H
        (chars (tileIndex N _ q (e y).val).2) = y.1 := by
  obtain ⟨r, hr⟩ := exists_characterGrouping H hsize hm
  let a := Equiv.prodCongr (Equiv.refl (Fin d)) chars.symm
  let t := tileEquiv N d q hq
  refine ⟨r.symm.trans (a.trans t), ?_⟩
  intro y
  have h : (tileIndex N _ q (t (a (r.symm y))).val).2 = chars.symm (r.symm y).2 :=
    congrArg Prod.snd (t.symm_apply_apply (a (r.symm y)))
  change complexAddCharRestriction H
    (chars (tileIndex N _ q (t (a (r.symm y))).val).2) = y.1
  rw [h, chars.apply_symm_apply, ← hr, r.apply_symm_apply]

def tileGrouping : (AddChar H ℂ × Fin m) ≃ {j // tileRetained N d q j} :=
  Classical.choose (exists_tileGrouping H q hq chars hsize hm)

theorem tileGrouping_restrict (y : AddChar H ℂ × Fin m) :
    complexAddCharRestriction H
      (chars (tileIndex N _ q (tileGrouping H q hq chars hsize hm y).val).2) = y.1 :=
  Classical.choose_spec (exists_tileGrouping H q hq chars hsize hm) y

theorem tileGrouping_apply (y : AddChar H ℂ × Fin m) (x : H) :
    chars (tileIndex N _ q (tileGrouping H q hq chars hsize hm y).val).2 x.val =
      y.1 x :=
  congrArg (fun χ : AddChar H ℂ => χ x) (tileGrouping_restrict H q hq chars hsize hm y)

end Q484.Compression
