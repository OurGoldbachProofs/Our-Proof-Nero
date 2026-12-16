import Q473Plus.Volume.FramePowers
import Q473Plus.Volume.ClopenCut

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)] [∀ o, IsDomain (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o)
    (l a u : ∀ o, (T o)ˣ)

def active (p : I → Prop) := {o : O // p (left o) ∧ p (right o)}

noncomputable def cutCoord (p : I → Prop) (y : ∀ i, R i) (i : I) :=
  cutEquation (p i) (y i)

/-- The source and all auxiliary sections are taken on the full
cover. Only the overlaps of charts meeting the selected part contribute
to the equalizer of the boundary sections. -/
noncomputable def markedAtlas (q k : ℕ) (p : I → Prop) (y : ∀ i, R i)
    (hne : ∀ o, F o (y (left o)) ≠ 0)
    (heq : ∀ o, F o (y (left o)) = ↑(u o) * G o (y (right o)))
    (gen : ∀ i (P : Ideal (R i)), P.IsPrime → ∀ t ≤ q,
      ∃ s : frameSections left right F G (twistFrame l a u t), s.val i ∉ P) :
    BoundaryAtlas (frameEval left right F G (fun o => l o ^ k)) (cutCoord p y) (k*q) := by
  have h (o : active left right p) :
      F o.val (cutCoord p y (left o.val)) =
        ↑(u o.val) * G o.val (cutCoord p y (right o.val)) := by
    simpa [cutCoord, cutEquation, o.property.1, o.property.2] using heq o.val
  refine {
    O := active left right p
    left := fun o => left o.val
    right := fun o => right o.val
    D := fun o => T o.val ⧸ Ideal.span ({G o.val (cutCoord p y (right o.val))} : Set (T o.val))
    T := fun o => T o.val
    f := fun o => fibreMap (F o.val) _ _ (by rw [h o]; exact dvd_mul_left _ _)
    g := fun o => fibreMap (G o.val) _ _ dvd_rfl
    F := fun o => (F o.val).toRingHom
    G := fun o => (G o.val).toRingHom
    π := fun o => Ideal.Quotient.mk _
    hf := fun _ _ => rfl
    hg := fun _ _ => rfl
    u := fun o => ↑(u o.val)
    l := fun o => ↑(l o.val ^ k)
    ample := fun o => ↑(a o.val ^ k)
    hne := ?_
    heq := h
    hchart := fun o s => s.property o.val
    twists := fun j => ↥(frameSections left right F G
      (twistFrame (fun o => l o ^ k) (fun o => a o ^ k) u j))
    localValue := fun j => frameEval left right F G
      (twistFrame (fun o => l o ^ k) (fun o => a o ^ k) u j)
    hb := fun j _ s o => twist_transition left right F G
      (fun h => l h ^ k) (fun h => a h ^ k) u j s o.val
    generated := ?_ }
  · intro o
    change F o.val (cutCoord p y (left o.val)) ≠ 0
    simpa [cutCoord, cutEquation, o.property.1] using hne o.val
  · intro j hj i P hP
    let π := Ideal.Quotient.mk (Ideal.span ({cutCoord p y i} : Set (R i)))
    have hprime : (P.comap π).IsPrime := hP.1.comap π
    exact frame_generated_powers left right F G l a u i (P.comap π) q
      (gen i _ hprime) k j hj.le

end Q473Plus.Volume.Cartier
