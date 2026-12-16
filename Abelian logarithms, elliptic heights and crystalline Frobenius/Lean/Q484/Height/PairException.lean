import Q484.Height.FullDegenerate
import Q484.Height.Sign
import Q484.Height.PairGrid

namespace Q484.Height
open Q484.Crystal

variable {I K L W : Type} [LinearOrder I] [Fintype I] [Nonempty I]
  [Field K] [Field L] [Algebra K L] [AddCommGroup W]

/-- Both assertions in §6.5 use the same basis of the space over F. -/
theorem signed_and_exception (F : Subfield L) [Module F W]
    (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (hi : AlgebraicIndependent K
      (Sum.elim (fun i => (f (e i) : L)) (fun z => (h z : L)))) :
    let M := F.subtype.mapMatrix (LinearMap.BilinForm.toMatrix e B)
    let q := fun i => (f (e i) : L)
    AlgebraicIndependent K (fun u : Bool =>
      if u then -dotProduct q (M.adjugate.mulVec q) else M.det) ∧
    ∃ c : F, Transcendental K (c : L) ∧ ∀ d : F,
      ¬ (B + d • f.smulRight f).Nondegenerate ↔ d = c := by
  intro M q
  refine ⟨?_, full_exception_descent F e B f h entries hi⟩
  have hm : M = Matrix.of fun i j => (h s(i,j) : L) := by
    ext i j
    change ((LinearMap.BilinForm.toMatrix e B i j : F) : L) = _
    rw [LinearMap.BilinForm.toMatrix_apply, entries]
    rfl
  rw [hm]
  exact regulator_signed_independent K q (fun z => (h z : L)) hi

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ K] [IsScalarTower ℚ K L]

theorem signed_and_exception_of_pair_grids
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (F : Subfield L) [Module F W] (e : Module.Basis I F W)
    (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (t : I → L) (g : PairIndex I → L) (a b : K) (ha : a ≠ 0)
    (formula : ∀ p : PairIndex I, algebraMap K L (a^2) * (h (pairIndexEquiv I p) : L) =
      g p - t p.val.1 * (algebraMap K L a * (f (e p.val.2) : L)) -
      algebraMap K L b * (algebraMap K L a * (f (e p.val.1) : L)) *
        (algebraMap K L a * (f (e p.val.2) : L)))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (levels : HasMarkedGrids U (Sum.elim (fun p : I × Fin 2 =>
      if p.2 = 0 then algebraMap K L a * (f (e p.1) : L) else t p.1) g)) :
    let M := F.subtype.mapMatrix (LinearMap.BilinForm.toMatrix e B)
    let q := fun i => (f (e i) : L)
    AlgebraicIndependent K (fun u : Bool =>
      if u then -dotProduct q (M.adjugate.mulVec q) else M.det) ∧
    ∃ c : F, Transcendental K (c : L) ∧ ∀ d : F,
      ¬ (B + d • f.smulRight f).Nondegenerate ↔ d = c := by
  exact signed_and_exception F e B f h entries
    (joint_of_pair_grids (fun i => (f (e i) : L)) t g (fun z => (h z : L))
      a b ha formula U levels)

end Q484.Height
