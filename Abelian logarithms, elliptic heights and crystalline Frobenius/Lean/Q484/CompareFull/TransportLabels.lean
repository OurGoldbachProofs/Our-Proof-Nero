import Q484.Smooth.GlobalSubgroup
import Q484.Smooth.GlobalFrequencies
import Q484.Tensor.Relabel

namespace Q484.CompareFull
open Q484.Smooth Q484.Corners Q484.Compression Q484.Tensor Matrix
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

variable {k d N : ℕ} [NeZero N] (κ : (ZMod N)ˣ)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))

theorem transport_image :
    globalFullLabel κ g.val '' (S : Set ((Fin k → Fin d) → ZMod N)) =
      (relabelGroup g S : Set ((Fin k → Fin d) → ZMod N)) := by
  rw [globalFullLabel_image]
  have he : globalFullLabel (α := Fin k) 1 g.val = ⇑(tensorRelabel k g) := by
    funext l t
    simp only [globalFullLabel, inv_one, Units.val_one, one_pow, one_mul]
    rfl
  rw [he]
  rfl

theorem transport_index {m : ℕ} (hs : S.index = m) : (relabelGroup g S).index = m :=
  (relabelGroup_index g S).trans hs

variable (β : Type) [Fintype β] [DecidableEq β]

theorem transport_labels :
    ∃ p : Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))) ≃
      Subtype (allowedLabels β (relabelGroup g S : Set ((Fin k → Fin d) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ g.val l.val := by
  rw [← transport_image κ g S]
  exact ⟨globalLabelEquiv β _ κ g.val (↑g⁻¹) g.inv_mul, fun _ => rfl⟩

#print axioms transport_labels
end
end Q484.CompareFull
