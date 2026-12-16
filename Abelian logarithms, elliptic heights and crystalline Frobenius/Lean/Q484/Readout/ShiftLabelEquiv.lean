import Q484.Readout.ShiftLabelSet
import Q484.Readout.ShiftGridInverse

namespace Q484.Readout
open Q484.Stopping Q484.Main Q484.Smooth Q484.Corners Q484.Compression

set_option maxHeartbeats 3000000 in
theorem shiftLabelEquiv {n N d k : ℕ} [NeZero N] {G E : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E] (β : Type) [Fintype β] [DecidableEq β]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q) (g : G)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) (κ : (ZMod N)ˣ)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)) :
    let e := (targetEquiv N (targetWord k h)).toAddMonoidHom
    let a := (globalOrdered label hi ho Q hf k g).toAddEquiv.toAddMonoidHom
    ∃ p : Subtype (allowedLabels β (S.map e : Set ((Fin k → Fin d) → ZMod N))) ≃
          Subtype (allowedLabels β ((S.map a).map e : Set ((Fin k → Fin d) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ (shiftGridMatrix label hi ho Q hf g h) l.val := by
  intro e a
  obtain ⟨D,hD,_⟩ := shiftGridMatrix_inverse label hi ho Q hf g h
  have he : globalFullLabel (α := Fin k) κ (shiftGridMatrix label hi ho Q hf g h) '' (S.map e : Set ((Fin k → Fin d) → ZMod N)) =
      ((S.map a).map e : Set ((Fin k → Fin d) → ZMod N)) := shiftLabelSet label hi ho Q hf g h κ S
  rw [← he]
  exact ⟨globalLabelEquiv β _ κ _ D hD, fun _ => rfl⟩

end Q484.Readout

