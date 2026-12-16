import Q484.Compression.SubstitutionInverse

noncomputable section
namespace Q484.Compression
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

def quotientSubHom (I : Ideal A) (e : A ≃ₐ[R] A) (h : ∀ x ∈ I, e x ∈ I) :
    (A ⧸ I) →ₐ[R] (A ⧸ I) :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R I).comp e.toAlgHom)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx))

/-- Lines 662–668. Only the full variables have been truncated here. -/
def quotientSubstitution (I : Ideal A) (e : A ≃ₐ[R] A) (h : ∀ x ∈ I, e x ∈ I)
    (hi : ∀ x ∈ I, e.symm x ∈ I) : (A ⧸ I) ≃ₐ[R] (A ⧸ I) where
  toFun := quotientSubHom I e h
  invFun := quotientSubHom I e.symm hi
  left_inv := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (e.symm (e a)) = Ideal.Quotient.mk I a
    rw [e.symm_apply_apply]
  right_inv := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (e (e.symm a)) = Ideal.Quotient.mk I a
    rw [e.apply_symm_apply]
  map_mul' := map_mul (quotientSubHom I e h)
  map_add' := map_add (quotientSubHom I e h)
  commutes' := (quotientSubHom I e h).commutes

theorem quotientSubstitution_conj (I : Ideal A) (e : A ≃ₐ[R] A)
    (h : ∀ x ∈ I, e x ∈ I) (hi : ∀ x ∈ I, e.symm x ∈ I) (p : A) (x : A ⧸ I) :
    quotientSubstitution I e h hi
      (Ideal.Quotient.mk I p * (quotientSubstitution I e h hi).symm x) =
      Ideal.Quotient.mk I (e p) * x := by
  rw [map_mul, AlgEquiv.apply_symm_apply]
  rfl

open MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def fullTaylorSubstitution (U V : Matrix σ σ ℂ) (hu : U * V = 1) (hv : V * U = 1)
    (full : Set σ) (m : ℕ) (fu : ∀ i ∈ full, linearFormSub U i = X i)
    (fv : ∀ i ∈ full, linearFormSub V i = X i) :
    (MvPolynomial σ ℂ ⧸ fullPowerIdeal full m) ≃ₐ[ℂ]
      (MvPolynomial σ ℂ ⧸ fullPowerIdeal full m) :=
  quotientSubstitution (fullPowerIdeal full m) (linearSubEquiv U V hu hv)
    (linearSubIdeal U full m fu) (linearSubIdeal V full m fv)

theorem fullTaylorSubstitution_conj (U V : Matrix σ σ ℂ) (hu : U * V = 1)
    (hv : V * U = 1) (full : Set σ) (m : ℕ)
    (fu : ∀ i ∈ full, linearFormSub U i = X i)
    (fv : ∀ i ∈ full, linearFormSub V i = X i) (p : MvPolynomial σ ℂ)
    (x : MvPolynomial σ ℂ ⧸ fullPowerIdeal full m) :
    fullTaylorSubstitution U V hu hv full m fu fv
      (Ideal.Quotient.mk (fullPowerIdeal full m) p *
        (fullTaylorSubstitution U V hu hv full m fu fv).symm x) =
      Ideal.Quotient.mk (fullPowerIdeal full m) (aeval (linearFormSub U) p) * x :=
  quotientSubstitution_conj (fullPowerIdeal full m) (linearSubEquiv U V hu hv)
    (linearSubIdeal U full m fu) (linearSubIdeal V full m fv) p x

end Q484.Compression
