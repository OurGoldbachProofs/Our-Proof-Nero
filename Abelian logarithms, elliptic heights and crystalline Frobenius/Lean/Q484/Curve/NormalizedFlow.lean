import Q484.Curve.AffineFlow

namespace Q484.Curve
open Filter Topology Q484.Geometry
open scoped TensorProduct
variable {F L R : Type} [Field F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [CommRing R] [Algebra F L] [Algebra F R]

noncomputable def curveBaseDerivation (D : Derivation F R R) :
    Derivation L (L ⊗[F] R) (L ⊗[F] R) :=
  Derivation.mk' (D.toLinearMap.baseChange L) (by
    intro x y
    simp only [smul_eq_mul]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add]; ring
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add]; ring
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add,
          mul_comm c a])

set_option maxHeartbeats 1000000 in
theorem affine_normalized_flow (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ultra : ∀ a b : L, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    [Algebra.FiniteType F R] (D : Derivation F R R) (ev : R →ₐ[F] L) (t : R)
    (ht : ev (D t) ≠ 0) :
    ∃ g : L → R →ₐ[F] L, g 0 = ev ∧ (∀ a, AnalyticAt L (fun z => g z a) 0) ∧
      ∀ᶠ z in 𝓝 0, g z t = ev t + z := by
  let i : R →ₐ[F] L ⊗[F] R := Algebra.TensorProduct.includeRight
  let q : L ⊗[F] R →ₐ[F] L := Algebra.TensorProduct.lift (AlgHom.id F L) ev
    (fun _ _ => Commute.all _ _)
  let e : L ⊗[F] R →ₐ[L] L :=
    { q.toRingHom with
      commutes' := by
        intro x
        change q (x ⊗ₜ[F] (1 : R)) = x
        simp [q] }
  have ei (a : R) : e (i a) = ev a := by
    change q ((1 : L) ⊗ₜ[F] a) = ev a
    simp [q]
  let d := (ev (D t))⁻¹ • curveBaseDerivation (L := L) D
  have hd : e (d (i t)) = 1 := by
    change e ((ev (D t))⁻¹ • (D.toLinearMap.baseChange L) ((1 : L) ⊗ₜ[F] t)) = 1
    rw [map_smul, LinearMap.baseChange_tmul]
    exact (congrArg (fun x => (ev (D t))⁻¹ * x) (ei (D t))).trans (inv_mul_cancel₀ ht)
  obtain ⟨g,hg,hga⟩ := affine_flow_at_point p ultra d e
  let u := fun z => g z (i t) - ev t
  have hu : u 0 = 0 := by simp [u,hg,ei]
  have ha : AnalyticAt L u 0 := (hga (i t)).1.sub analyticAt_const
  have hv : HasDerivAt u 1 0 := by
    rw [← hd]
    exact (hga (i t)).2.sub_const (ev t)
  have hf : fderiv L u 0 = ContinuousLinearMap.id L L := by
    rw [ha.differentiableAt.hasFDerivAt.unique hv.hasFDerivAt]
    ext z
    simp
  obtain ⟨s,_,hs,hsi,_,has⟩ := inverse_coordinates hu (hf ▸ ha.hasStrictFDerivAt)
  refine ⟨fun z => ((g (s z)).restrictScalars F).comp i, ?_, ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    change g (s 0) (i a) = ev a
    rw [hs,hg,ei]
  · intro a
    have h : AnalyticAt L (fun z => g z (i a)) (s 0) := by rw [hs]; exact (hga _).1
    exact h.comp (has ha)
  · filter_upwards [hsi] with z hz
    change g (s z) (i t) = ev t + z
    exact (sub_eq_iff_eq_add'.mp hz)

end Q484.Curve
