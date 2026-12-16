import Q473Plus.Volume.Frames

namespace Q473Plus.Volume.Cartier

variable {I O : Type} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)] [∀ o, IsDomain (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o)

noncomputable def boundaryOfFrames (l a u : ∀ o, (T o)ˣ) (x : ∀ i, R i)
    (m : ℕ) (hne : ∀ o, F o (x (left o)) ≠ 0)
    (heq : ∀ o, F o (x (left o)) = ↑(u o) * G o (x (right o)))
    (gen : ∀ j, j < m → ∀ i (p : Ideal (Fibre x i)),
      p ∈ associatedPrimes (Fibre x i) (Fibre x i) →
      ∃ s : frameSections left right F G (twistFrame l a u j),
        Ideal.Quotient.mk (Ideal.span ({x i} : Set _)) (s.val i) ∉ p) :
    BoundaryAtlas (frameEval left right F G l) x m where
  O := O
  left := left
  right := right
  D := fun o => T o ⧸ Ideal.span ({G o (x (right o))} : Set (T o))
  T := T
  f := fun o => fibreMap (F o) (x (left o)) (G o (x (right o))) (by
    rw [heq o]; exact dvd_mul_left _ _)
  g := fun o => fibreMap (G o) (x (right o)) (G o (x (right o))) dvd_rfl
  F := fun o => (F o).toRingHom
  G := fun o => (G o).toRingHom
  π := fun o => Ideal.Quotient.mk (Ideal.span ({G o (x (right o))} : Set (T o)))
  hf := fun _ _ => rfl
  hg := fun _ _ => rfl
  u := fun o => ↑(u o)
  l := fun o => ↑(l o)
  ample := fun o => ↑(a o)
  hne := hne
  heq := heq
  hchart := fun o s => s.property o
  twists := fun j => ↥(frameSections left right F G (twistFrame l a u j))
  localValue := fun j => frameEval left right F G (twistFrame l a u j)
  hb := fun j _ s o => twist_transition left right F G l a u j s o
  generated := gen

end Q473Plus.Volume.Cartier
