import Q484.Curve.HodgeFaithfulBound
import Q484.Curve.HodgeProjector
import Q484.Curve.HodgeLattice
namespace Q484.Curve
open Module
open scoped TensorProduct
set_option maxHeartbeats 1500000
variable {R B M : Type*} [DivisionRing R] [Algebra ℚ R] [FiniteDimensional ℚ R]
  [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M]
  [Module B M] [IsScalarTower ℚ B M]

variable {F E : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup E] [Module ℚ E] {d : ℕ}

open scoped Matrix

theorem sigmaProjectorOfSpan [Nontrivial M] [FiniteDimensional ℚ M]
    (der : E → Matrix (Fin d) (Fin d) F)
    (inc : R →ₗ[ℚ] E) (ground : B →ₗ[ℚ] E)
    (hspan : ∀ r : R, der (inc r) ∈ Submodule.span F (Set.range fun b : B => der (ground b)))
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin d → ℂ))
    (detect : ∀ x y, period x = period y → H x = H y)
    (natural : ∀ (r : R) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (r • x)) =
      (der (inc r)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (standard : ∀ (b : B) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (b • x)) =
      (der (ground b)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (dim : finrank ℚ R = 2 * finrank ℚ B) :
    H ∈ LinearMap.range (hodgeAction R M) := by
  have matchR := hodge_matches_span der inc ground hspan H swap period detect natural standard
  refine hodgeProjector_mem H dim ?_ ?_
  · apply hodge_component_bound_ring (B := B)
    intro r
    obtain ⟨v,w,hv,_⟩ := matchR r
    exact ⟨v,hv⟩
  · apply hodge_component_bound_ring (B := B)
    intro r
    obtain ⟨v,w,_,hw⟩ := matchR r
    exact ⟨w,hw⟩

theorem sigmaNoProjector {A : Type*} [Ring A] [Module A M] [FiniteDimensional ℚ M]
    (units : ∀ u : A, u ≠ 0 → IsUnit u)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (projector : H ∈ LinearMap.range (hodgeAction R M))
    (realize : ∀ P : Module.End ℚ M, Commute (P.baseChange ℂ) H → ∃ u : A, ∀ x, P x = u • x)
    (more : finrank ℚ R < finrank ℚ M) : False := by
  classical
  letI : FiniteDimensional R M := Module.Finite.of_restrictScalars_finite ℚ R M
  have two : 1 < finrank R M := by
    by_contra! h
    have e := Nat.mul_le_mul_left (finrank ℚ R) h
    rw [Module.finrank_mul_finrank,mul_one] at e
    exact Nat.not_le_of_lt more e
  let b := Module.finBasis R M
  let i : Fin (finrank R M) := ⟨0,by omega⟩
  let j : Fin (finrank R M) := ⟨1,two⟩
  have hij : i ≠ j := by simp [i,j]
  let P : M →ₗ[R] M :=
    { toFun := fun x => b.repr x i • b i
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] }
  obtain ⟨z,hz⟩ := projector
  obtain ⟨u,hu⟩ := realize (P.restrictScalars ℚ) (by rw [← hz]; exact hodgeAction_commutes R M P z)
  have hi : u • b i = b i := by
    rw [← hu]
    change b.repr (b i) i • b i = b i
    simp
  have hj : u • b j = 0 := by
    rw [← hu]
    change b.repr (b j) i • b i = 0
    simp [hij]
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_smul] at hi
    exact b.ne_zero i hi.symm
  obtain ⟨v,hv⟩ := units u hn
  rw [← hv] at hj
  have k := congrArg (fun x : M => (↑(v⁻¹) : A) • x) hj
  change (↑(v⁻¹) : A) • ((↑v : A) • b j) = (↑(v⁻¹) : A) • (0 : M) at k
  rw [← mul_smul,Units.inv_mul,one_smul,smul_zero] at k
  exact b.ne_zero j k

end Q484.Curve
