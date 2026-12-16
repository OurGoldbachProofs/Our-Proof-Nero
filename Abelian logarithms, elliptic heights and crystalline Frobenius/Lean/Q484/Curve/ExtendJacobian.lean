import Mathlib
namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section
variable {F L E I : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup E] [Module L E] [Fintype I] {g : ℕ} (d e : I → ℕ)
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (trans : (Fin g → L) ≃ₗ[L] E)

def extendJacobian : E ≃ₗ[L] (∀ i, Fin (e i) → Fin (d i) → L) :=
  trans.symm.trans <| (TensorProduct.piScalarRight F L L (Fin g)).symm.trans <|
    (LinearEquiv.baseChange F L _ _ Jbase).trans <|
    (TensorProduct.piRight F L L (fun i => Fin (e i) → Fin (d i) → F)).trans <|
    LinearEquiv.piCongrRight fun i =>
      (TensorProduct.piRight F L L (fun _ : Fin (e i) => Fin (d i) → F)).trans <|
        LinearEquiv.piCongrRight fun _ => TensorProduct.piScalarRight F L L (Fin (d i))

theorem extendJacobian_single (k : Fin g) (z : L) (i : I) (b : Fin (e i)) (l : Fin (d i)) :
    extendJacobian d e Jbase trans (trans (Pi.single k z)) i b l =
      algebraMap F L (Jbase (Pi.single k 1) i b l) * z := by
  rw [extendJacobian,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,TensorProduct.piScalarRight_symm_single]
  change (Jbase (Pi.single k 1) i b l) • z = _
  rw [Algebra.smul_def]

theorem extendJacobian_apply
    (C : ∀ i, Fin (e i) → Matrix (Fin (d i)) (Fin g) F)
    (hchart : ∀ k i b l, Jbase (Pi.single k 1) i b l = C i b l k)
    (v : Fin g → L) (i : I) (b : Fin (e i)) (l : Fin (d i)) :
    extendJacobian d e Jbase trans (trans v) i b l =
      ∑ k, algebraMap F L (C i b l k) * v k := by
  have hv : v = ∑ k, Pi.single k (v k) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum,Finset.sum_apply,extendJacobian_single,hchart]

end
end Q484.Curve
