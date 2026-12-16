import Q484.Mixed.ParameterClosure
import Q484.Mixed.ExpClosure


open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry MvPolynomial

theorem mixed_closure_point {K F L I T : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] [NontriviallyNormedField L] [Algebra K L]
    [CharZero L] [IsUltrametricDist L] [CompleteSpace L] {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A) (c : E.parameters I)
    (l : E.points →+ (I → L)) (hl : E.normalizedLog p c l)
    (g : Kˣ →* Multiplicative L) (hg : NormalizedLog p (algebraMap K L) g)
    (R : E.points × Additive (T → Kˣ)) (σ : F →ₐ[K] L)
    (P : MvPolynomial (I ⊕ T) ℚ)
    (hz : aeval (Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd)) P = 0) :
    ∃ x : I ⊕ T → closureField σ,
      (closureField σ).val ∘ x = Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd) ∧
      aeval x P = 0 := by
  have hc : IsClosed ((closureField σ).toSubfield : Set L) := isClosed_closure
  have hv := normalizedLog_mem_closureField E p c l hl σ R.1
  have hw := hg.mem_closed_subfield (closureField σ).toSubfield hc
    (fun a => (closureField σ).algebraMap_mem a)
  let x : I ⊕ T → closureField σ := Sum.elim (fun i => ⟨_, hv i⟩)
    (fun i => ⟨_, hw (R.2.toMul i)⟩)
  have hx : (closureField σ).val ∘ x =
      Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd) := by
    funext i
    cases i <;> rfl
  refine ⟨x, hx, ?_⟩
  let ρ := (closureField σ).val.restrictScalars ℚ
  have he : ρ.comp (aeval (R := ℚ) x) =
      aeval (R := ℚ) (Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact congrFun hx i
  apply ρ.injective
  rw [map_zero]
  exact (DFunLike.congr_fun he P).trans hz

end Q484.Mixed

