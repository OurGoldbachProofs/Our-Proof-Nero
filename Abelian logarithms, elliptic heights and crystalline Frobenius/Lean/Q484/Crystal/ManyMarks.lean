import Q484.Height.Fine

namespace Q484.Crystal

variable {I F L : Type*} {ι : I → Type*} [Field F] [Field L] [Algebra F L]

private def blockIndex (z : Σ i, ι i ⊕ Sym2 (ι i)) :
    (Σ i, ι i) ⊕ Sym2 (Σ i, ι i) :=
  Sum.elim (fun a => Sum.inl ⟨z.1,a⟩)
    (fun b => Sum.inr (Sym2.map (Sigma.mk z.1) b)) z.2

private theorem blockIndex_injective : Function.Injective (blockIndex (ι := ι)) := by
  rintro ⟨i,a|a⟩ ⟨j,b|b⟩ h
  · have he : (⟨i,a⟩ : Σ k, ι k) = ⟨j,b⟩ := Sum.inl.inj h
    cases he
    rfl
  · cases h
  · cases h
  · have he : Sym2.map (Sigma.mk i) a = Sym2.map (Sigma.mk j) b := Sum.inr.inj h
    have hij : i = j := by
      have hh := congrArg (Sym2.map (Sigma.fst : (Σ k, ι k) → I)) he
      induction a using Sym2.inductionOn
      induction b using Sym2.inductionOn
      simpa [Sym2.map_mk, Sym2.eq_iff] using hh
    subst j
    have hi : Function.Injective (Sigma.mk i : ι i → Σ k, ι k) := by
      intro x y hxy
      simpa using hxy
    rw [Sym2.map.injective hi he]

/-- Restrict a joint family on the auxiliary curve to the pairs lying in a
single block. The index set of blocks need not be finite. -/
theorem many_marks (q : (Σ i, ι i) → L) (H : Sym2 (Σ i, ι i) → L)
    (hx : AlgebraicIndependent F (Sum.elim q H)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q ∘ Sigma.mk z.1) (H ∘ Sym2.map (Sigma.mk z.1)) z.2) := by
  convert hx.comp _ (blockIndex_injective (ι := ι)) using 1
  funext z
  rcases z with ⟨i,a|a⟩ <;> rfl

theorem many_marks_corrected (q t : (Σ i, ι i) → L) (g H : Sym2 (Σ i, ι i) → L)
    (i j : Sym2 (Σ k, ι k) → (Σ k, ι k)) (b : F)
    (formula : ∀ z, H z = g z - t (i z) * q (j z) -
      algebraMap F L b * q (i z) * q (j z))
    (marked : AlgebraicIndependent F (Sum.elim (Sum.elim q t) g)) :
    AlgebraicIndependent F (fun z : Σ k, ι k ⊕ Sym2 (ι k) =>
      Sum.elim (q ∘ Sigma.mk z.1) (H ∘ Sym2.map (Sigma.mk z.1)) z.2) :=
  many_marks q H (Height.fine_joint q t g H i j b formula marked)

end Q484.Crystal
