import Q484.Geometry.Lie
import Q484.Local.InvariantDerivative
import Q484.Local.SeparateSections

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

variable {K : Type*} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}

/-- The tangent vector lives in the derivations of the actual local ring.
The realization of all chart characters by points is needed only to
separate regular functions. -/
theorem chartLieDerivative {R σ T : Type*} [CommRing R] [Algebra K R]
    [IsReduced R] [IsAlgClosed K] [Algebra.FiniteType K R]
    (X : σ → R) (gen : ∀ f : R, ∃ P : MvPolynomial σ K, MvPolynomial.aeval X P = f)
    (ev : T → R →ₐ[K] K) (cover : Function.Surjective ev)
    (pull : T → R →+* Lie.localRing A e)
    (hc : ∀ t a, pull t (algebraMap K R a) = Lie.constants A e a)
    (he : ∀ t f, Lie.augmentation A e (pull t f) = ev t f)
    (v : lieSpace A e)
    (reg : ∀ i, ∃ g : R, ∀ t, ev t g = Lie.eval A e v (pull t (X i))) :
    ∃ D : R →+ R, (∀ a : K, D (algebraMap K R a) = 0) ∧
      (∀ a b, D (a*b) = D a * b + a * D b) ∧
      ∀ f t, ev t (D f) = Lie.eval A e v (pull t f) := by
  have sep (a b : R) (h : ∀ t, ev t a = ev t b) : a = b := by
    apply separateSections (K := K)
    intro φ
    obtain ⟨t, rfl⟩ := cover φ
    exact h t
  let d : Derivation K (Lie.localRing A e) K := v
  refine invariantDerivative X gen ev sep pull (Lie.augmentation A e) hc he
    d.toLinearMap.toAddMonoidHom (fun a => d.map_algebraMap a) ?_ reg
  intro a b
  change d (a * b) = d a * Lie.augmentation A e b + Lie.augmentation A e a * d b
  rw [d.leibniz]
  change Lie.augmentation A e a * d b + Lie.augmentation A e b * d a = _
  rw [add_comm, mul_comm (Lie.augmentation A e b)]

end Q484.Local
