import Q484.Geometry.UniversalStatement
import Q484.Geometry.ExpLimit
import Q484.Geometry.Log

namespace Q484.Geometry

variable {K L : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
  [Algebra K L] {ρ : Type} [Fintype ρ]
  {G : Type*} [AddCommGroup G]

/-- A local analytic chart on an ambient point group supplies the
normalization on any subgroup of algebraic points. -/
theorem normalized_of_embedding {P : Type*} [AddCommGroup P]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (i : P →+ G) (t : G → ρ → L) (s : P → ρ → L)
    (hbase : ∀ x, t (i x) = s x)
    (U : AddSubgroup G) (exp : (ρ → L) → G) (log : U →+ (ρ → L))
    (cover : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (hinv : ∀ y : U, exp (log y) = y)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L (ρ → L)) 0)
    (hz : t (exp 0) = 0) :
    ∃ f : P →+ (ρ → L), ∀ x, ParameterLimit (K := L) p s x (f x) := by
  let M := globalLog U log cover
  refine ⟨M.comp i, ?_⟩
  intro x
  have hi : ∀ y ∈ U, exp (M y) = y := by
    intro y hy
    exact (congrArg exp (globalLog_apply_subgroup U log cover ⟨y, hy⟩)).trans
      (hinv ⟨y, hy⟩)
  obtain ⟨n, hn, h⟩ := parameterLimit_of_exp p hp hc U exp M t hi hd hz (i x) (cover (i x))
  refine ⟨n, hn, ?_⟩
  intro m hm
  simpa only [← map_nsmul, hbase, AddMonoidHom.comp_apply] using h m hm

end Q484.Geometry
