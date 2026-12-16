import Q484.Readout.ShiftGlobal
import Q484.Readout.ShiftUnitSet
import Q484.Readout.GlobalOrdered
import Q484.Stopping.TargetSample
import Q484.Stopping.TargetReindex
import Q484.Smooth.GlobalLabelEquiv

namespace Q484.Readout
open Q484.Stopping Q484.Main Q484.Smooth Matrix
noncomputable section
set_option maxHeartbeats 2600000

variable {n N d k : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (κ : (ZMod N)ˣ)

theorem shiftFullLabel (x : (Fin k → Letter (Fin n)) → ZMod N) :
    globalFullLabel (α := Fin k) κ (shiftGridMatrix label hi ho Q hf g h) (targetEquiv N (targetWord k h) x) =
      fun j => (κ * κ⁻¹ ^ k : (ZMod N)ˣ).val *
        targetEquiv N (targetWord k h) (globalOrdered label hi ho Q hf k g x) j := by
  funext j
  rw [globalFullLabel, Fintype.card_fin, Units.val_mul, Units.val_pow_eq_pow_val]
  apply congrArg (fun z : ZMod N => κ.val * (κ⁻¹).val ^ k * z)
  change _ = (orderedTensor (ZMod N) (Letter (Fin n)) k
    (globalLetter label hi ho Q hf g) x) (targetWord k h j)
  rw [orderedTensor_apply, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (targetWord k h)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.of_apply, LinearMap.toMatrix'_apply, shiftGridMatrix_global] <;> rfl

theorem shiftLabelSet (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)) :
    let e := (targetEquiv N (targetWord k h)).toAddMonoidHom
    let a := (globalOrdered label hi ho Q hf k g).toAddEquiv.toAddMonoidHom
    globalFullLabel (α := Fin k) κ (shiftGridMatrix label hi ho Q hf g h) '' (S.map e : Set ((Fin k → Fin d) → ZMod N)) =
      ((S.map a).map e : Set ((Fin k → Fin d) → ZMod N)) := by
  intro e a
  have he : globalFullLabel (α := Fin k) κ (shiftGridMatrix label hi ho Q hf g h) '' (S.map e : Set ((Fin k → Fin d) → ZMod N)) =
      (fun y : (Fin k → Fin d) → ZMod N => fun j =>
        (κ * κ⁻¹ ^ k : (ZMod N)ˣ).val * y j) '' ((S.map a).map e : Set ((Fin k → Fin d) → ZMod N)) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨e (a x), ⟨a x,⟨x,hx,rfl⟩,rfl⟩,
        (shiftFullLabel label hi ho Q hf g h κ x).symm⟩
    · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      exact ⟨e x, ⟨x,hx,rfl⟩, shiftFullLabel label hi ho Q hf g h κ x⟩
  exact he.trans (shiftUnitSet _ _)

end
end Q484.Readout

