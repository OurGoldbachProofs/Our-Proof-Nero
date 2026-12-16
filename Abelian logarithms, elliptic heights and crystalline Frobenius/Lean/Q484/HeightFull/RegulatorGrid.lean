import Q484.HeightFull.Regulator
import Q484.Height.PairGrid

namespace Q484.Height
open Q484.Crystal

variable {p : ℕ} [Fact p.Prime] {I T Y K L : Type}
  [Fintype I] [DecidableEq I] [LinearOrder (Option I)] [Nonempty I]
  [AddCommGroup T] [Module ℤ_[p] T] [Finite T] [AddCommGroup Y] [Module ℤ_[p] Y]
  [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]
  [Algebra.IsAlgebraic ℚ K] [IsScalarTower ℚ K L]
  [Fintype (Col (Option I) (PairIndex (Option I)))]
  [DecidableEq (Col (Option I) (PairIndex (Option I)))]

theorem integral_regulator_of_pair_grids
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (H : AddSubgroup Y)
    (finite : H.index ≠ 0) (chart : Set.InjOn log H)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (B : LinearMap.BilinForm L (Option I → L))
    (h : Sym2 (Option I) → L)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (t : Option I → L) (g : PairIndex (Option I) → L) (a b : K) (ha : a ≠ 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let q := fun i => algebraMap ℚ_[p] L (log (φ (Pi.single i 1,0)))
    (∀ z : PairIndex (Option I), algebraMap K L (a^2) * h (pairIndexEquiv (Option I) z) =
      g z - t z.val.1 * (algebraMap K L a * q z.val.2) -
      algebraMap K L b * (algebraMap K L a * q z.val.1) * (algebraMap K L a * q z.val.2)) →
    HasMarkedGrids U (Sum.elim (fun z : Option I × Fin 2 =>
      if z.2 = 0 then algebraMap K L a * q z.1 else t z.1) g) →
    let lift := fun z : LinearMap.ker φ => fun i =>
      algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] (z.val.1 i))
    AlgebraicIndependent K (Sum.elim q h) ∧
      ∃ e : Module.Basis I ℤ_[p] (LinearMap.ker φ),
        Transcendental (IntermediateField.adjoin K (Set.range q))
          (Matrix.of fun i j => B (lift (e i)) (lift (e j))).det := by
  intro q formula levels lift
  have hi := joint_of_pair_grids q t g h a b ha formula U levels
  exact ⟨hi, regulator_from_local_chart φ log H finite chart ht B h entries hi⟩

end Q484.Height
