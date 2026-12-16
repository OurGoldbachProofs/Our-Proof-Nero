import Q484.Local.WaveShear




namespace Q484.Mixed
open Q484.Local

noncomputable section
variable {J I U X : Type} {N : ℕ}

/-- The offset in markingGridShear is subtracted. The received marked
row adds its displacement, so the offset here carries the negative sign. -/
def markPermutation (index : X ≃ J × (I → ZMod N) × U)
    (row : J → ℕ) (b : I → ZMod N) : Equiv.Perm X :=
  (index.trans (markingGridShear (fun j => -(row j • b)))).trans index.symm

theorem markPermutation_apply (index : X ≃ J × (I → ZMod N) × U)
    (row : J → ℕ) (b : I → ZMod N) (x : X) :
    index (markPermutation index row b x) =
      ((index x).1,(index x).2.1 + row (index x).1 • b,(index x).2.2) := by
  simp [markPermutation, markingGridShear]

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem markPermutation_receive (index : X ≃ J × (I → ZMod N) × U)
    (row : J → ℕ) (b : I → ZMod N) (emb : G →+ H) (Q : G) (z : H)
    (label : (I → ZMod N) →+ G)
    (shift : ∀ j : ℕ, ∀ w, emb (j • Q + label w) = j • z + emb (label (w + j • b)))
    (x : X) :
    emb (row (index x).1 • Q + label (index x).2.1) =
      row (index (markPermutation index row b x)).1 • z +
        emb (label (index (markPermutation index row b x)).2.1) := by
  rw [markPermutation_apply]
  exact shift _ _

theorem markPermutation_series {L : Type} [NormedField L]
    (index : X ≃ J × (I → ZMod N) × U)
    (row : J → ℕ) (b : I → ZMod N) (emb : G →+ H) (Q : G) (z : H)
    (label : (I → ZMod N) →+ G)
    (shift : ∀ j : ℕ, ∀ w, emb (j • Q + label w) = j • z + emb (label (w + j • b)))
    (entry : J → U → H → J → U → H → L)
    (layer : X → X → ℕ → L)
    (series : ∀ i j, HasSum (layer i j)
      (entry (index i).1 (index i).2.2 (row (index i).1 • z + emb (label (index i).2.1))
        (index j).1 (index j).2.2 (row (index j).1 • z + emb (label (index j).2.1))))
    (i j : X) :
    HasSum (layer (markPermutation index row b i) (markPermutation index row b j))
      (entry (index i).1 (index i).2.2 (emb (row (index i).1 • Q + label (index i).2.1))
        (index j).1 (index j).2.2 (emb (row (index j).1 • Q + label (index j).2.1))) := by
  have h := series (markPermutation index row b i) (markPermutation index row b j)
  rw [markPermutation_apply,markPermutation_apply] at h
  rw [shift,shift]
  exact h

end
end Q484.Mixed

