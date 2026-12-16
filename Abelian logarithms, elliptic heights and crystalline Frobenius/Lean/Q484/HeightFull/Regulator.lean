import Q484.HeightFull.FineKernel
import Q484.HeightFull.LocalLog
namespace Q484.Height

variable {p : ℕ} [Fact p.Prime] {I T Y K L : Type*}
  [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]
  [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra ℚ_[p] L]
omit [Nonempty I] in
theorem global_log_coordinates [Finite T]
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (x : Option I → ℤ_[p]) (t : T) :
    log (φ (x,t)) = ∑ i, log (φ (Pi.single i 1,0)) * algebraMap ℤ_[p] ℚ_[p] (x i) := by
  have htor : log (φ (0,t)) = 0 := by
    have h : Nat.card T • t = 0 := card_nsmul_eq_zero'
    have hz : Nat.card T • log (φ (0,t)) = 0 := by
      rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero, h]
      change log (φ 0) = 0
      rw [map_zero, map_zero]
    rw [nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have decomp : (x,t) = (∑ i : Option I, x i • ((Pi.single i 1,0) :
      ((Option I → ℤ_[p]) × T))) + (0,t) := by
    apply Prod.ext
    · funext i
      cases i <;> simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [decomp, map_add, map_add, htor, add_zero, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, Algebra.smul_def, mul_comm]

theorem regulator_from_local_chart [Finite T]
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (H : AddSubgroup Y)
    (finite : H.index ≠ 0) (chart : Set.InjOn log H)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (B : LinearMap.BilinForm L (Option I → L))
    (h : Sym2 (Option I) → L)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap ℚ_[p] L (log (φ (Pi.single i 1,0)))) h)) :
    let lift := fun z : LinearMap.ker φ => fun i =>
      algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] (z.val.1 i))
    ∃ e : Module.Basis I ℤ_[p] (LinearMap.ker φ),
      Transcendental (IntermediateField.adjoin K (Set.range fun i => algebraMap ℚ_[p] L (log (φ (Pi.single i 1,0)))))
        (Matrix.of fun i j => B (lift (e i)) (lift (e j))).det := by
  obtain ⟨a,hk⟩ := local_log_kernel_bound log H finite chart
  exact fine_kernel_integral_regulator φ log _ a ht hk (global_log_coordinates φ log) B h entries hi

end Q484.Height
