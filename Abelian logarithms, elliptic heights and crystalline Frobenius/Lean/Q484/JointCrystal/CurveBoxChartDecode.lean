import Q484.JointCrystal.CurveBoxChartPoints
import Q484.JointCrystal.CurveModelSection

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {Y A D I : Type} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup D]
    [LinearOrder I] {N d : ℕ} [NeZero N]
    (P Q : Y) (hQ : N • Q = P)

theorem curveModelMarked_coordinates (a : ZMod N) (z : killedBy N Y) :
    curveModelMarked N P ((markedCoordinates N P Q hQ).symm (a,z)) =
      a.val • Q + z.val := by
  have hz : N • (z.val + (a.val : ℤ) • Q) = (a.val : ℤ) • P := by
    rw [smul_add, show N • z.val = 0 from z.property, zero_add, smul_comm N (a.val : ℤ), hQ]
  let t : DivisionRep N P := ⟨a.val,z.val + (a.val : ℤ) • Q,hz⟩
  have he : (markedCoordinates N P Q hQ).symm (a,z) = Quotient.mk (divisionSetoid N P) t := by
    apply (markedCoordinates N P Q hQ).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · change a = ((a.val : ℤ) : ZMod N)
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    · exact Subtype.ext (add_sub_cancel_right z.val ((a.val : ℤ) • Q)).symm
  rw [he]
  change z.val + (a.val : ℤ) • Q - ((a.val : ℤ) / (N : ℤ)) • P = _
  rw [Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt a),
    zero_smul,sub_zero,natCast_zsmul,add_comm]

variable (h : Fin d ≃ Col I (PairIndex I))
    (b : killedBy N Y ≃+ TorsionCoords I N)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (π : I → Y →+ A)
    (proj : ∀ (z : killedBy N Y) (i : I), π i z.val = (β.symm ((b z).1 i)).val)

include proj in
theorem curveBoxDecode_marked (x : Fin d → ZMod N) (i : I) :
    π i (curveModelMarked N P (curveModelDecode N P Q hQ b β₀ β (x ∘ h.symm)).1) =
      curveBoxMarkedPoint β (fun j => π j Q) i (x (h.symm .scalar)) (curveBoxPair h (.inl i) x) := by
  let t := (columnSplit I N (x ∘ h.symm)).1
  change π i (curveModelMarked N P ((markedCoordinates N P Q hQ).symm (t.1,b.symm t.2))) = _
  rw [curveModelMarked_coordinates,map_add,map_nsmul,proj,AddEquiv.apply_symm_apply]
  rfl

include proj in
theorem curveBoxDecode_keep [Fintype I] (p : I → A) (x : Fin d → ZMod N) :
    let y := curveModelDecode N P Q hQ b β₀ β (x ∘ h.symm)
    curveBoxPointKeep h β₀ β (fun i => π i Q) p x ↔
      (∀ i, π i (curveModelMarked N P y.1) ∉ curveBoxPoles p i) ∧
      (∀ j, (y.2.2 j).val ≠ 0) ∧ (∀ j, (y.2.1 j).val ≠ 0) := by
  intro y
  simp only [y,curveBoxDecode_marked P Q hQ h b β₀ β π proj]
  rfl

end
end Q484.JointCrystal
