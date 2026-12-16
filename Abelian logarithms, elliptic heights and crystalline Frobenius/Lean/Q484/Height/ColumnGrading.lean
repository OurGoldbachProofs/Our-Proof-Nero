import Q484.Height.ColumnReduction

namespace Q484.Height

variable {I E A : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A] {N p : ℕ}

theorem column_grading (h : p ∣ N) (j : E →+ A)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (d d₀ : killedBy p A ≃+ TorsionCoords I p)
    (surj : Function.Surjective (columnTorsion h j))
    (hd : ∀ z, d (columnTorsion h j z) =
      (fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2),
       fun a => ZMod.castHom h (ZMod p) ((b z).2 a)))
    (base : ∀ z, (d₀ (columnTorsion h j z)).1 =
      fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2))
    (torus : ∀ z, (b z).1 = 0 → (d₀ (columnTorsion h j z)).2 =
      fun a => ZMod.castHom h (ZMod p) ((b z).2 a)) :
    (∀ t, (d t).1 = (d₀ t).1) ∧ (∀ t, (d₀ t).1 = 0 → (d t).2 = (d₀ t).2) := by
  have hb : ∀ t, (d t).1 = (d₀ t).1 := by
    intro t
    obtain ⟨z,rfl⟩ := surj t
    rw [hd,base]
  refine ⟨hb,?_⟩
  intro t ht
  obtain ⟨z,rfl⟩ := surj t
  let w := b.symm (0,(b z).2)
  have hw : b w = (0,(b z).2) := b.apply_symm_apply _
  have he : columnTorsion h j w = columnTorsion h j z := by
    apply d.injective
    apply Prod.ext
    · rw [hb,hb,ht,base,hw]
      funext i
      simp
    · rw [hd,hd,hw]
  rw [← he,hd,torus w (congrArg Prod.fst hw)]

end Q484.Height
