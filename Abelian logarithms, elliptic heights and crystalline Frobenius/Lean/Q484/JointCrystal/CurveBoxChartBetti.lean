import Q484.JointCrystal.CurveBoxChartDecode
import Q484.JointCrystal.CurveBoxChartAux
import Q484.Height.PureTorsion

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I Y A E D : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup Y] [AddCommGroup A] [AddCommGroup E] [AddCommGroup D]
    {N d : ℕ} [NeZero N] (h : Fin d ≃ Col I (PairIndex I))
    (P Q : Y) (hQ : N • Q = P)
    (b : killedBy N Y ≃+ TorsionCoords I N)
    (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (basis : killedBy N E ≃+ ZMod N × ZMod N)
    (π : Y →+ (I → E))
    (hb : ∀ z, (b z).1 = coordinateKilledBy N I basis (torsionProjection N π z))

include hb in
theorem curveBoxBetti_marked (x : Fin d → ZMod N) (i : I) :
    π (curveModelMarked N P (curveModelDecode N P Q hQ b β₀ β (x ∘ h.symm)).1) i =
      curveBoxMarkedPoint basis (π Q) i (x (h.symm .scalar)) (curveBoxPair h (.inl i) x) := by
  let t := (columnSplit I N (x ∘ h.symm)).1
  have proj (z : killedBy N Y) : π z.val i = (basis.symm ((b z).1 i)).val := by
    rw [hb]
    have hz := (coordinateKilledBy N I basis).symm_apply_apply (torsionProjection N π z)
    exact congrArg (fun w : killedBy N (I → E) => w.val i) hz.symm
  change π (curveModelMarked N P ((markedCoordinates N P Q hQ).symm (t.1,b.symm t.2))) i = _
  rw [curveModelMarked_coordinates,map_add,map_nsmul,Pi.add_apply,proj,AddEquiv.apply_symm_apply]
  rfl

include hb in
theorem curveBoxBetti_keep (p : I → E) (x : Fin d → ZMod N) :
    let y := curveModelDecode N P Q hQ b β₀ β (x ∘ h.symm)
    curveBoxPointKeep h β₀ basis (π Q) p x ↔
      (∀ i, π (curveModelMarked N P y.1) i ∉ curveBoxPoles p i) ∧
      (∀ j, (y.2.2 j).val ≠ 0) ∧ (∀ j, (y.2.1 j).val ≠ 0) := by
  intro y
  simp only [y,curveBoxBetti_marked h P Q hQ b β₀ β basis π hb]
  unfold curveBoxPointKeep
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  refine forall_congr' fun j => ?_
  change curveBoxTorsion basis (curveBoxPair h (.inr (.inl j)) x) ≠ 0 ↔
    curveBoxTorsion β (curveBoxPair h (.inr (.inl j)) x) ≠ 0
  simp only [ne_eq,curveBoxTorsion_zero]

end
end Q484.JointCrystal
