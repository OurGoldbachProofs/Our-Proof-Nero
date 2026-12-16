import Mathlib

namespace Q484.Height
open MvPolynomial

variable {L : Type} [Field L] [Algebra L ℂ]

/-- A transcendental coordinate has infinitely many conjugates even if
the ambient extension has finite transcendence degree. -/
theorem translateTranscendental {z : ℂ} (hz : Transcendental L z) (n : ℕ) :
    ∃ σ : ℂ →ₐ[L] ℂ, σ z = z + n := by
  have hs : AlgebraicIndepOn L id ({z} : Set ℂ) := by
    apply (algebraicIndependent_singleton_iff (ι := ({z} : Set ℂ)) ⟨z, rfl⟩).2
    exact hz
  obtain ⟨s, hzs, hb⟩ := exists_isTranscendenceBasis_superset hs
  let x : s → ℂ := fun i => i.val
  have hx : AlgebraicIndependent L x := hb.1
  have ht : AlgebraicIndependent L (fun i : s => (X i : MvPolynomial s L) + n) := by
    apply AlgebraicIndependent.of_aeval (x := fun i : s => (X i : MvPolynomial s L) - n)
    simpa using (show AlgebraicIndependent L (fun i : s => (X i : MvPolynomial s L))
      from MvPolynomial.algebraicIndependent_X s L)
  have hy : AlgebraicIndependent L (fun i => x i + n) := by
    simpa using hx.aeval_of_algebraicIndependent ht
  let F := IntermediateField.adjoin L (Set.range x)
  let G := IntermediateField.adjoin L (Set.range (fun i => x i + n))
  let f : F →ₐ[L] ℂ := G.val.comp
    (hx.aevalEquivField.symm.trans hy.aevalEquivField).toAlgHom
  let : Algebra.IsAlgebraic F ℂ := hb.isAlgebraic_field
  obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := ℂ) (M := ℂ) f
  let i : s := ⟨z, hzs rfl⟩
  let a := algebraMap (MvPolynomial s L) (FractionRing (MvPolynomial s L)) (X i)
  have he := DFunLike.congr_fun hσ (hx.aevalEquivField a)
  change σ (hx.aevalEquivField a : ℂ) =
    (hy.aevalEquivField (hx.aevalEquivField.symm (hx.aevalEquivField a)) : ℂ) at he
  rw [AlgEquiv.symm_apply_apply] at he
  unfold a at he
  rw [hx.aevalEquivField_algebraMap_apply_coe, hy.aevalEquivField_algebraMap_apply_coe,
    aeval_X, aeval_X] at he
  exact ⟨σ, he⟩

theorem descendFiniteCoordinate [IsAlgClosed L] {T : Type*} [Finite T]
    (q : (ℂ →ₐ[L] ℂ) → T) (z : ℂ)
    (h : ∀ σ τ, q σ = q τ → σ z = τ z) : ∃ a : L, algebraMap L ℂ a = z := by
  have hz : IsAlgebraic L z := by
    by_contra hn
    choose σ hσ using translateTranscendental (L := L) (z := z) hn
    have hi : Function.Injective (fun n => q (σ n)) := by
      intro n m he
      have e := h _ _ he
      rw [hσ, hσ] at e
      exact Nat.cast_injective (add_left_cancel e)
    let : Finite ℕ := Finite.of_injective _ hi
    exact not_finite ℕ
  have hm : z ∈ algebraicClosure L ℂ := mem_algebraicClosure_iff.mpr hz
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L ℂ)] at hm
  exact IntermediateField.mem_bot.mp hm

end Q484.Height

