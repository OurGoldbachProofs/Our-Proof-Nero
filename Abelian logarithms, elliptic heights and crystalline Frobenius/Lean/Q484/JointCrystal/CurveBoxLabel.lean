import Q484.JointCrystal.CurveBoxMatrix
import Q484.Readout.ShiftUnitSet
import Q484.Smooth.GlobalLabelEquiv

namespace Q484.JointCrystal
open Q484.Smooth Q484.Corners Q484.Readout
set_option maxHeartbeats 2500000

variable {d N k : ℕ} [NeZero N] (β : Type) [Fintype β] [DecidableEq β]
    (M : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (κ : (ZMod N)ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))

theorem curveBoxLabelSet :
    globalFullLabel (α := Fin k) κ M.val '' (S : Set ((Fin k → Fin d) → ZMod N)) =
      (S.map (curveBoxAction k M).toAddEquiv.toAddMonoidHom :
        Set ((Fin k → Fin d) → ZMod N)) := by
  have hs (x : (Fin k → Fin d) → ZMod N) :
      globalFullLabel κ M.val x = fun j =>
        (κ * κ⁻¹ ^ k : (ZMod N)ˣ).val * curveBoxAction k M x j := by
    funext j
    rw [globalFullLabel, Fintype.card_fin, Units.val_mul, Units.val_pow_eq_pow_val,
      curveBoxAction_apply, Matrix.mulVec, dotProduct] <;> rfl
  refine Eq.trans ?_ (shiftUnitSet (S.map (curveBoxAction k M).toAddEquiv.toAddMonoidHom)
    (κ * κ⁻¹ ^ k))
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨curveBoxAction k M x, ⟨x,hx,rfl⟩, (hs x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,hs x⟩

theorem curveBoxLabelEquiv :
    ∃ p : Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))) ≃
          Subtype (allowedLabels β (S.map (curveBoxAction k M).toAddEquiv.toAddMonoidHom :
            Set ((Fin k → Fin d) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ M.val l.val := by
  rw [← curveBoxLabelSet M κ S]
  exact ⟨globalLabelEquiv β _ κ M.val M.inv M.inv_val, fun _ => rfl⟩

theorem curveBoxLabelEquiv_of_eq (Sg : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (h : Sg = S.map (curveBoxAction k M).toAddEquiv.toAddMonoidHom) :
    ∃ p : Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))) ≃
          Subtype (allowedLabels β (Sg : Set ((Fin k → Fin d) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ M.val l.val := by
  subst Sg
  exact curveBoxLabelEquiv β M κ S



open Q484.Height Q484.Stopping Q484.Upper Q484.Crystal

theorem curveBoxWordLabelEquiv {I J Γ : Type} [Group Γ]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (e : Fin d ≃ Col I J)
    (ρ : Γ →* CoordinateAut (Col I J) N) (g : Γ) (κ : (ZMod N)ˣ)
    (S₀ : AddSubgroup (MarkWord I J k → ZMod N)) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k)) e)).toAddMonoidHom
    let a := (wordRepresentation k ρ g).toAddEquiv.toAddMonoidHom
    ∃ p : Subtype (allowedLabels β (S₀.map e₀ : Set ((Fin k → Fin d) → ZMod N))) ≃
          Subtype (allowedLabels β ((S₀.map a).map e₀ : Set ((Fin k → Fin d) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ (curveBoxMatrix e ρ g).val l.val := by
  intro e₀ a
  refine curveBoxLabelEquiv_of_eq β (curveBoxMatrix e ρ g) κ (S₀.map e₀) ((S₀.map a).map e₀) ?_
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨e₀ x,⟨x,hx,rfl⟩,(curveBoxWord k e ρ g x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨a x,⟨x,hx,rfl⟩,curveBoxWord k e ρ g x⟩

end Q484.JointCrystal

