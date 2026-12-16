import Q484.Signed.LocalLengthExact

namespace Q484.Signed
open scoped TensorProduct ENat
open LocalizedModule

variable {R : Type*} [CommRing R] (S : Submonoid R)

private theorem signedLengthCancel {a : ℕ∞} {r : ℕ} (h : (r : ℕ∞) = a + r) : a = 0 := by
  cases a with
  | top => simp at h
  | coe n =>
    have h' : r = n + r := by exact_mod_cast h
    rw [show n = 0 by omega, Nat.cast_zero]

theorem localSurjEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    {r : ℕ} (hm : Module.length (Localization S) (LocalizedModule S M) = (r : ℕ∞))
    (hn : Module.length (Localization S) (LocalizedModule S N) = (r : ℕ∞)) :
    Nonempty ((Localization S ⊗[R] M) ≃ₗ[Localization S] (Localization S ⊗[R] N)) := by
  have hs : Function.Surjective (signedLocalMap S f) :=
    IsLocalizedModule.map_surjective S (mkLinearMap S M) (mkLinearMap S N) f hf
  let g := signedLocalMap S f
  have hex : Function.Exact (LinearMap.ker g).subtype g := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have he := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    Subtype.val_injective hs hex
  rw [hm, hn] at he
  have hsub : Subsingleton (LinearMap.ker g) :=
    Module.length_eq_zero_iff.mp (signedLengthCancel he)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker g) 0)
  exact ⟨((LocalizedModule.isBaseChange S M).equiv.trans
    (LinearEquiv.ofBijective g ⟨hi, hs⟩)).trans (LocalizedModule.isBaseChange S N).equiv.symm⟩

theorem localSurjResidue {M : Type*} [AddCommGroup M] [Module R M] {r : ℕ} (x : R)
    (f : M →ₗ[R] (Fin r → R ⧸ Ideal.span {x})) (hf : Function.Surjective f)
    (hm : Module.length (Localization S) (LocalizedModule S M) = (r : ℕ∞))
    (hn : Module.length (Localization S)
      (LocalizedModule S (Fin r → R ⧸ Ideal.span {x})) = (r : ℕ∞)) :
    Nonempty ((Localization S ⊗[R] M) ≃ₗ[Localization S]
      (Fin r → Localization S ⧸ Ideal.span {algebraMap R (Localization S) x})) := by
  obtain ⟨e⟩ := localSurjEquiv S f hf hm hn
  have h : Ideal.span {algebraMap R (Localization S) x} =
      (Ideal.span {x}).map (algebraMap R (Localization S)) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [h]
  exact ⟨(e.trans (TensorProduct.piRight R (Localization S) (Localization S)
    (fun _ : Fin r => R ⧸ Ideal.span {x}))).trans
      (LinearEquiv.piCongrRight fun _ =>
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization S)
          (Ideal.span {x})).symm.toLinearEquiv)⟩

end Q484.Signed
