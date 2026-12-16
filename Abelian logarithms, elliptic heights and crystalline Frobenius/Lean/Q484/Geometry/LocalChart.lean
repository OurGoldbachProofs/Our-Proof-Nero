import Q484.Geometry.Quotient
import Q484.Geometry.Normalize

namespace Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Main CategoryTheory

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L]
  {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
  [Fintype δ] [DecidableEq δ] [Fintype ρ] {G : Type*} [AddCommGroup G]

/-- The ambient point group only needs the local exponential over L.
Its algebraic subgroup is the domain of continuation by positive multiples. -/
theorem logarithm_from_local_chart (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (C : E.parameters δ) (i : E.points →+ G) (t : G → δ → L)
    (hbase : ∀ x, t (i x) = E.parameterValues C x)
    (U : AddSubgroup E.points) (exp : (δ → L) → G) (log : U →+ (δ → L))
    (cover : ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (hinv : ∀ y : U, exp (log y) = i y)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L (δ → L)) 0)
    (hz : t (exp 0) = 0) :
    E.normalizedLog p C (globalLog U log cover) := by
  intro x
  obtain ⟨n, hn, hu⟩ := cover x
  refine parameterLimit_of_curve p hp hc _ _ _ n hn ?_
  intro m hm
  let v := (m * n) • globalLog U log cover x
  refine ⟨(t ∘ exp) ∘ (fun z : L => z • v), by simpa using hz, ?_, ?_⟩
  · have hl : HasDerivAt (fun z : L => z • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : L)).smul_const v
    have hd' : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L (δ → L)) ((0 : L) • v) :=
      by simpa using hd
    exact hd'.comp_hasDerivAt (0 : L) hl
  · apply Filter.Eventually.of_forall
    intro k
    have hmem : (p ^ k) • ((m * n) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hu m) (p ^ k)
    let y : U := ⟨_, hmem⟩
    change t (exp (((p : L) ^ k) • ((m * n) • globalLog U log cover x))) = _
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul]
    exact (congrArg (t ∘ exp) (globalLog_apply_subgroup U log cover y)).trans
      ((congrArg t (hinv y)).trans (hbase y))

end Q484.Geometry
