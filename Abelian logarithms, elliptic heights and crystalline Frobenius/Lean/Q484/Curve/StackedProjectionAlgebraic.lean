import Q484.Curve.ExtendJacobian
import Q484.Curve.StackedProjections

namespace Q484.Curve
open scoped Classical

variable {F L E I : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup E] [Module L E] [Fintype I] {g : ℕ}
    (n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)] (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (trans : (Fin g → L) ≃ₗ[L] E)

theorem extendJacobian_algebraic (v : Fin g → F) (i : I) (b : Fin (e i)) (l : Fin (d i)) :
    extendJacobian d e Jbase trans (trans (fun k => algebraMap F L (v k))) i b l =
      algebraMap F L (Jbase v i b l) := by
  rw [extendJacobian_apply d e Jbase trans
    (fun i b => Matrix.of fun l k => Jbase (Pi.single k 1) i b l) (fun _ _ _ _ => rfl)]
  have hv : v = ∑ k, v k • (Pi.single k 1 : Fin g → F) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [∀ i, Fintype (σ i)] in
theorem stackedProjection_algebraic (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1))
    (v : Fin g → F) :
    stackedProjection n d e σ a T (extendJacobian d e Jbase trans) j b
        (trans (fun k => algebraMap F L (v k))) =
      fun k => algebraMap F L (stackedProjection n d e σ a T Jbase j b v k) := by
  funext k
  change (∑ l, algebraMap F L (T j.1 (Pi.single l 1) ⟨j.2,b.2,k⟩) *
      extendJacobian d e Jbase trans (trans (fun r => algebraMap F L (v r))) j.1 b.1 l) =
    algebraMap F L (∑ l, algebraMap F F (T j.1 (Pi.single l 1) ⟨j.2,b.2,k⟩) *
      Jbase v j.1 b.1 l)
  simp only [extendJacobian_algebraic,Algebra.algebraMap_self_apply,map_sum,map_mul]

end Q484.Curve
