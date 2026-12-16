import Mathlib

namespace Q484.Projection
open MvPolynomial

theorem polynomialGenerators_surjective {F B σ : Type*} [Field F] [CommRing B]
    [Algebra F B] (x : σ → B) (h : Function.Surjective (aeval (R := F) x))
    (ι : Type*) :
    Function.Surjective (aeval (R := F)
      (Sum.elim (fun i => (C (x i) : MvPolynomial ι B)) (fun j => X j))) := by
  let y : σ ⊕ ι → MvPolynomial ι B := Sum.elim (fun i => C (x i)) (fun j => X j)
  let φ := aeval (R := F) y
  have hc : (aeval (R := F) (y ∘ Sum.inl)) =
      (IsScalarTower.toAlgHom F B (MvPolynomial ι B)).comp (aeval x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.comp_apply, aeval_X]
    rfl
  intro p
  change ∃ q, φ q = p
  induction p using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨q,rfl⟩ := h b
    refine ⟨rename Sum.inl q, ?_⟩
    unfold φ
    rw [aeval_rename, hc]
    rfl
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u + v, map_add φ _ _⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    refine ⟨u * X (.inr i), ?_⟩
    rw [map_mul φ]
    exact congrArg (φ u * ·) (aeval_X y (.inr i))

end Q484.Projection
