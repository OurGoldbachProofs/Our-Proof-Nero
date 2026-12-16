import Q484.Projection.FibrePoint

namespace Q484.Projection
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section

variable {R B K L : Type} [CommRing R] [CommRing B] [Algebra R B]
  [Module.Finite R B] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra B L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [IsScalarTower R B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

private def conjugateIntegral {E : Type} [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] (s : L →ₐ[K] E) : B →ₐ[R] integralClosure R E :=
  let g := (s.restrictScalars R).comp (IsScalarTower.toAlgHom R B L)
  g.codRestrict (integralClosure R E) fun b =>
    (Algebra.IsIntegral.isIntegral (R := R) b).map g

private theorem mapTotal {A ι : Type} [CommRing A] [Fintype ι]
    (q : A →+* ℂ) (x : ι → A) : q (∑ i, x i) = ∑ i, q (x i) :=
  map_sum q x Finset.univ

theorem fibreTraceDecomposition (p : R →+* ℂ) :
    ∃ ev : (L →ₐ[K] AlgebraicClosure K) → (B →+* ℂ),
      (∀ s x, ev s (algebraMap R B x) = p x) ∧
      ∀ (y : B) (f : R), algebraMap R K f = Algebra.trace K L (algebraMap B L y) →
        p f = ∑ s, ev s y := by
  classical
  let E := AlgebraicClosure K
  let A := integralClosure R E
  have hinj : Function.Injective (algebraMap R A) := by
    intro x y h
    have he : algebraMap R E x = algebraMap R E y := congrArg (fun a : A => (a : E)) h
    rw [IsScalarTower.algebraMap_apply R K E x, IsScalarTower.algebraMap_apply R K E y] at he
    exact IsFractionRing.injective R K ((algebraMap K E).injective he)
  obtain ⟨q,hq⟩ := liftFibrePoint hinj p
  let g : (L →ₐ[K] E) → (B →ₐ[R] A) := fun s => conjugateIntegral s
  refine ⟨fun s => q.comp (g s).toRingHom, ?_, ?_⟩
  · intro s x
    exact (congrArg q ((g s).commutes x)).trans (hq x)
  intro y f hf
  have h : algebraMap R A f = ∑ s, g s y := by
    apply Subtype.ext
    change A.val (algebraMap R A f) = A.val (∑ s, g s y)
    rw [map_sum]
    change algebraMap R E f = ∑ s : L →ₐ[K] E, s (algebraMap B L y)
    rw [IsScalarTower.algebraMap_apply R K E f, hf, trace_eq_sum_embeddings E]
  rw [← hq, h]
  exact mapTotal q (fun s => g s y)

end
end Q484.Projection
