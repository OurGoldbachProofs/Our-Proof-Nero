import Q484.Projection.PolynomialGenerators

namespace Q484.Projection
open MvPolynomial
noncomputable section

variable {F R B σ ι : Type} [Field F] [CommRing R] [CommRing B]
    [Algebra F R] [Algebra F B] (e : R ≃ₐ[F] MvPolynomial ι B) (x : σ → B)

def totalVars : σ ⊕ ι → R :=
  fun k => e.symm (Sum.elim (fun i => C (x i)) (fun j => X j) k)

theorem totalVars_surjective (h : Function.Surjective (aeval (R := F) x)) :
    Function.Surjective (aeval (R := F) (totalVars e x)) := by
  have he : e.toAlgHom.comp (aeval (R := F) (totalVars e x)) =
      aeval (R := F) (Sum.elim (fun i => (C (x i) : MvPolynomial ι B)) (fun j => X j)) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact e.apply_symm_apply _
  intro r
  obtain ⟨p,hp⟩ := polynomialGenerators_surjective x h ι (e r)
  refine ⟨p, e.injective ?_⟩
  exact (DFunLike.congr_fun he p).trans hp

variable {L : Type} [CommRing L] [Algebra F L] (φ : R →ₐ[F] L)

def totalBase : B →ₐ[F] L :=
  (φ.comp e.symm.toAlgHom).comp (IsScalarTower.toAlgHom F B (MvPolynomial ι B))

theorem totalVars_inl (i : σ) :
    φ (totalVars e x (.inl i)) = φ (e.symm (C (x i))) := rfl

theorem totalVars_inr (j : ι) :
    φ (totalVars e x (.inr j)) = φ (e.symm (X j)) := rfl

theorem totalVars_eval :
    (fun k => φ (totalVars e x k)) =
      Sum.elim (fun i => totalBase e φ (x i)) (fun j => φ (e.symm (X j))) := by
  funext k
  cases k <;> rfl

end
end Q484.Projection
