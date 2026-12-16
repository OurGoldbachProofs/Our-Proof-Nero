import Mathlib

namespace Q484.Readout

/-! Lines 1304–1317. Use coordinates separating points (for instance,
the chart indicator and normalized projective coordinates). The geometric
inputs are base change of these coordinates and their Galois equivariance.
Normality alone suffices for restriction, so this applies in particular
to the finite Galois splitting field at line 217. -/

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K L]
  {A B I : Type*} [AddCommGroup A] [AddCommGroup B]
  [DistribMulAction (L ≃ₐ[K] L) A] [DistribMulAction (Ω ≃ₐ[K] Ω) B]

theorem restrictPointAction (j : A →+ B)
    (coord : A → I → L) (geom : B → I → Ω)
    (separates : Function.Injective geom)
    (base : ∀ a i, geom (j a) i = algebraMap L Ω (coord a i))
    (localAct : ∀ (τ : L ≃ₐ[K] L) a i, coord (τ • a) i = τ (coord a i))
    (globalAct : ∀ (σ : Ω ≃ₐ[K] Ω) b i, geom (σ • b) i = σ (geom b i))
    (σ : Ω ≃ₐ[K] Ω) (a : A) :
    j (σ.restrictNormal L • a) = σ • j a := by
  apply separates
  funext i
  rw [base, localAct, globalAct, base]
  exact σ.restrictNormal_commutes L (coord a i)

/-- For Kummer reduction take V = (ι → ZMod N), U = (ι → ZMod ℓ)
and reduce coordinatewise. Only torsion in the image of j is needed. -/
theorem restrictShearWitnesses {U V : Type*} (N : ℕ)
    (Q : A) (label : V → A) (reduce : V → U)
    (j : A →+ B) (inj : Function.Injective j)
    (coord : A → I → L) (geom : B → I → Ω)
    (separates : Function.Injective geom)
    (base : ∀ a i, geom (j a) i = algebraMap L Ω (coord a i))
    (localAct : ∀ (τ : L ≃ₐ[K] L) a i, coord (τ • a) i = τ (coord a i))
    (globalAct : ∀ (σ : Ω ≃ₐ[K] Ω) b i, geom (σ • b) i = σ (geom b i))
    (witness : ∀ u : U, ∃ σ : Ω ≃ₐ[K] Ω,
      (∀ t : B, N • t = 0 → σ • t = t) ∧
        ∃ v : V, σ • j Q - j Q = j (label v) ∧ reduce v = u) :
    ∀ u : U, ∃ τ : L ≃ₐ[K] L,
      (∀ t : A, N • t = 0 → τ • t = t) ∧
        ∃ v : V, τ • Q - Q = label v ∧ reduce v = u := by
  intro u
  obtain ⟨σ, fixed, v, shift, red⟩ := witness u
  have act := restrictPointAction (K := K) j coord geom separates base localAct globalAct σ
  refine ⟨σ.restrictNormal L, ?_, v, ?_, red⟩
  · intro t ht
    apply inj
    rw [act]
    apply fixed
    rw [← map_nsmul, ht, map_zero]
  · apply inj
    rw [map_sub, act, shift]

end Q484.Readout
