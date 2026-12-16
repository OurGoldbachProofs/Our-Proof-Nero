import Q484.HeightFull.KernelGram
import Q484.HeightFull.Projection
import Q484.HeightFull.LatticeBasis

namespace Q484.Height

variable {p : ℕ} [Fact p.Prime] {I T Y K L : Type*}
  [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]
  [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]

/-- §6.4. In a basis of the actual kernel over the valuation ring, the
determinant is transcendental even after adjoining every logarithm.
The only conditions on the local target concern its logarithmic
torsion and the injection of the global torsion summand. -/
theorem fine_kernel_integral_regulator
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (q : Option I → ℚ_[p]) (a : ℕ)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (hk : ∀ y, log y = 0 → (p : ℤ_[p]) ^ a • y = 0)
    (hq : ∀ x t, log (φ (x,t)) = ∑ i, q i * algebraMap ℤ_[p] ℚ_[p] (x i))
    (B : LinearMap.BilinForm L (Option I → L))
    (h : Sym2 (Option I) → L)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (q i)) h)) :
    let lift := fun z : LinearMap.ker φ => fun i =>
      algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] (z.val.1 i))
    ∃ e : Module.Basis I ℤ_[p] (LinearMap.ker φ),
      Transcendental (IntermediateField.adjoin K (Set.range fun i => algebraMap ℚ_[p] L (q i)))
        (Matrix.of fun i j => B (lift (e i)) (lift (e j))).det := by
  intro lift
  have hn : q none ≠ 0 := by
    have ht' : Transcendental K (algebraMap ℚ_[p] L (q none)) := hi.transcendental (.inl none)
    intro hz
    rw [hz, map_zero] at ht'
    exact ht' (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  obtain ⟨hinj,b,hb⟩ := kernelTail_full φ log q a ht hk hq hn
  obtain ⟨e,J,tail,hJ⟩ := integral_lattice_basis (kernelTail φ) hinj b hb
  refine ⟨e, ?_⟩
  let f : (Option I → L) →ₗ[L] L :=
    ∑ i, algebraMap ℚ_[p] L (q i) • LinearMap.proj i
  have coef : (fun i => f (Pi.single i 1)) = fun i => algebraMap ℚ_[p] L (q i) := by
    funext i
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hi' : AlgebraicIndependent K (Sum.elim (fun i => f (Pi.single i 1)) h) := by
    rw [coef]
    exact hi
  rw [← coef]
  refine kernel_integer_gram f B h entries hi' J hJ (fun i => lift (e i)) ?_ ?_
  · intro j
    have eq := hq (e j).val.1 (e j).val.2
    have hz : φ ((e j).val.1, (e j).val.2) = 0 := (e j).property
    rw [hz, map_zero] at eq
    simpa only [f, lift, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, map_sum, map_mul, map_zero] using congrArg (algebraMap ℚ_[p] L) eq.symm
  · intro i j
    change algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] (kernelTail φ (e j) i)) = _
    rw [tail, map_intCast, map_intCast]

end Q484.Height
