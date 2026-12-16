import Q484.Local.SeparateSections

namespace Q484.Rank
open scoped TensorProduct

/-- Over an algebraically closed field, evaluations separate every coefficient
of a nilpotent tensor in a basis of an arbitrary extension field. -/
theorem reduced_extension (K L R : Type) [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra K R] [IsAlgClosed K] [Algebra.FiniteType K R] [IsReduced R] :
    IsReduced (TensorProduct K L R) := by
  classical
  constructor
  intro x hx
  let b := Module.Free.chooseBasis K L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := R) b
  apply e.injective
  rw [map_zero]
  ext i
  change e x i = 0
  apply Q484.Local.separateSections (K := K)
  intro φ
  rw [map_zero]
  let ev : L ⊗[K] R →ₐ[K] L := Algebra.TensorProduct.lift (AlgHom.id K L)
    ((Algebra.ofId K L).comp φ) (fun _ _ => Commute.all _ _)
  have he (z : L ⊗[K] R) : φ (e z i) = b.repr (ev z) i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | tmul u v =>
      change φ (TensorProduct.equivFinsuppOfBasisLeft b (u ⊗ₜ[K] v) i) =
        b.repr (u * algebraMap K L (φ v)) i
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul,
        mul_comm u, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
  rw [he, (hx.map ev).eq_zero, map_zero]
  rfl

end Q484.Rank

