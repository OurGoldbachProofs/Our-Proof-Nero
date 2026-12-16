import Q484.Projection.Compact

namespace Q484.Geometry
noncomputable section
open MvPolynomial

variable {K σ B : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B]
    (q : MvPolynomial σ K →ₐ[K] B)

abbrev boundedSpec := {x : B → ℂ // (∃ φ : B →ₐ[K] ℂ, ⇑φ = x) ∧
    ∀ i, ‖x (q (X i))‖ ≤ 1}

def boundedEval (x : boundedSpec q) : B →ₐ[K] ℂ :=
  x.property.1.choose

theorem boundedEval_apply (x : boundedSpec q) (b : B) :
    boundedEval q x b = x.val b :=
  congrFun x.property.1.choose_spec b

theorem boundedEval_continuous (b : B) : Continuous (fun x : boundedSpec q => boundedEval q x b) := by
  simp only [boundedEval_apply]
  exact (continuous_apply b).comp continuous_subtype_val

theorem boundedSpec_compact (hq : Function.Surjective q) : CompactSpace (boundedSpec q) := by
  letI : Algebra (MvPolynomial σ K) B := q.toRingHom.toAlgebra
  letI : IsScalarTower K (MvPolynomial σ K) B :=
    IsScalarTower.of_algebraMap_eq fun x => (q.commutes x).symm
  letI : Module.Finite (MvPolynomial σ K) B :=
    Module.Finite.of_surjective (Algebra.linearMap (MvPolynomial σ K) B) hq
  exact isCompact_iff_compactSpace.mp (Q484.Projection.compactPoints (F := K) (σ := σ) B)

theorem boundedSpec_of_eval (φ : B →ₐ[K] ℂ) (h : ∀ i, ‖φ (q (X i))‖ ≤ 1) :
    ∃ x : boundedSpec q, boundedEval q x = φ := by
  refine ⟨⟨φ, ⟨φ,rfl⟩, h⟩, ?_⟩
  apply AlgHom.ext
  intro b
  exact boundedEval_apply q _ b

end
end Q484.Geometry
