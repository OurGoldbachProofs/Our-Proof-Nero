import Q484.Signed.PowerQuotient

namespace Q484.Signed
open scoped TensorProduct
open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    {I : Ideal R} [IsAdicComplete I R] {f : Polynomial R} (hf : f.IsDistinguishedAt I)

private theorem powerMapRoot (g : Polynomial R) :
    AdjoinRoot.mapAlgHom (Algebra.ofId R S) g (g.map (algebraMap R S))
      (dvd_refl _) (AdjoinRoot.root g) = AdjoinRoot.root _ :=
  AdjoinRoot.map_root (algebraMap R S) g _ (dvd_refl _)

noncomputable def powerRootChange (g : Polynomial R) :
    (S ⊗[R] AdjoinRoot g) ≃ₐ[S] AdjoinRoot (g.map (algebraMap R S)) := by
  refine AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.algHom S S _)
      (AdjoinRoot.mapAlgHom (Algebra.ofId R S) g _ (dvd_refl _))
      (fun _ _ => Commute.all _ _))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId S _) (1 ⊗ₜ[R] AdjoinRoot.root g) ?_) ?_ ?_
  · rw [Polynomial.eval₂_map]
    let j : AdjoinRoot g →ₐ[R] S ⊗[R] AdjoinRoot g := Algebra.TensorProduct.includeRight
    have he : (Algebra.ofId S (S ⊗[R] AdjoinRoot g)).toRingHom.comp (algebraMap R S) =
        j.toRingHom.comp (AdjoinRoot.of g) := by
      ext r
      exact (IsScalarTower.algebraMap_apply R S _ r).symm.trans (j.commutes r).symm
    change Polynomial.eval₂ ((Algebra.ofId S (S ⊗[R] AdjoinRoot g)).toRingHom.comp (algebraMap R S)) (1 ⊗ₜ[R] AdjoinRoot.root g) g = 0
    rw [he]
    change Polynomial.eval₂ (j.toRingHom.comp (AdjoinRoot.of g))
      (j.toRingHom (AdjoinRoot.root g)) g = _
    rw [← Polynomial.eval₂_map, Polynomial.eval₂_at_apply, Polynomial.eval_map]
    simp [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def]
  · ext; simp [powerMapRoot]
  · ext : 3; simp [powerMapRoot]

theorem powerRootChange_root (g : Polynomial R) :
    powerRootChange S g (1 ⊗ₜ[R] AdjoinRoot.root g) = AdjoinRoot.root _ := by
  simp [powerRootChange, powerMapRoot]

noncomputable def powerRationalEquiv :
    (S ⊗[R] (PowerSeries R ⧸ Ideal.span {(f : PowerSeries R)})) ≃ₗ[S]
      AdjoinRoot (f.map (algebraMap R S)) :=
  (LinearEquiv.baseChange R S _ _ (powerQuotientEquiv hf).toLinearEquiv).trans
    (powerRootChange S f).toLinearEquiv

set_option maxHeartbeats 1800000 in
theorem powerRationalEquiv_X_mul
    (x : S ⊗[R] (PowerSeries R ⧸ Ideal.span {(f : PowerSeries R)})) :
    powerRationalEquiv S hf ((LinearMap.mul R _
      (Ideal.Quotient.mk (Ideal.span {(f : PowerSeries R)}) PowerSeries.X)).baseChange S x) =
      AdjoinRoot.root _ * powerRationalEquiv S hf x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | tmul s y =>
    rw [LinearMap.baseChange_tmul]
    simp only [powerRationalEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
    rw [powerQuotientEquiv_X_mul, ← powerRootChange_root S f, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Q484.Signed
