import Mathlib

open Filter Topology
open scoped InnerProductSpace

namespace Sym.Average

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weak_operator_limit (T : ℕ → H →L[ℂ] H) (f : Ultrafilter ℕ) (C : ℝ)
    (hC : ∀ n, ‖T n‖ ≤ C) :
    ∃ A : H →L[ℂ] H, ∀ x y : H,
      Tendsto (fun n => ⟪T n x,y⟫_ℂ) (f : Filter ℕ) (𝓝 ⟪A x,y⟫_ℂ) := by
  have lim (x y : H) : ∃ z : ℂ, Tendsto (fun n => ⟪T n x,y⟫_ℂ)
      (f : Filter ℕ) (𝓝 z) ∧ ‖z‖ ≤ C * ‖x‖ * ‖y‖ := by
    let g := fun n => ⟪T n x,y⟫_ℂ
    have bound (n : ℕ) : ‖g n‖ ≤ C * ‖x‖ * ‖y‖ := by
      apply (norm_inner_le_norm _ _).trans
      exact mul_le_mul_of_nonneg_right ((T n).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (norm_nonneg _)
    have sub : Metric.closedBall (0 : ℂ) (C * ‖x‖ * ‖y‖) ∈ f.map g := by
      change ∀ᶠ n in (f : Filter ℕ), g n ∈ Metric.closedBall (0 : ℂ) _
      exact Eventually.of_forall fun n => by simpa [Metric.mem_closedBall] using bound n
    obtain ⟨z,hz,h⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖x‖ * ‖y‖)).ultrafilter_le_nhds (f.map g) (Filter.le_principal_iff.mpr sub)
    exact ⟨z,h,by simpa [Metric.mem_closedBall] using hz⟩
  choose b hb bound using lim
  let L (x : H) : H →ₗ[ℂ] ℂ :=
    { toFun := b x
      map_add' := fun y z => tendsto_nhds_unique (hb x (y+z))
        (by simpa only [inner_add_right] using (hb x y).add (hb x z))
      map_smul' := fun a y => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique (hb x (a • y))
          (by simpa only [inner_smul_right] using (hb x y).const_mul a) }
  let D (x : H) := (L x).mkContinuous (C * ‖x‖) (bound x)
  let A (x : H) := (InnerProductSpace.toDual ℂ H).symm (D x)
  have conv (x y : H) : Tendsto (fun n => ⟪T n x,y⟫_ℂ)
      (f : Filter ℕ) (𝓝 ⟪A x,y⟫_ℂ) := by
    rw [← InnerProductSpace.toDual_apply_apply, show InnerProductSpace.toDual ℂ H (A x) = D x
      from (InnerProductSpace.toDual ℂ H).apply_symm_apply _]
    exact hb x y
  let B : H →ₗ[ℂ] H :=
    { toFun := A
      map_add' := fun x y => by
        apply ext_inner_right ℂ
        intro z
        rw [inner_add_left]
        exact tendsto_nhds_unique (conv (x+y) z)
          (by simpa only [map_add, inner_add_left] using (conv x z).add (conv y z))
      map_smul' := fun a x => by
        apply ext_inner_right ℂ
        intro z
        rw [inner_smul_left, RingHom.id_apply]
        exact tendsto_nhds_unique (conv (a • x) z)
          (by simpa only [map_smul, inner_smul_left] using (conv x z).const_mul (starRingEnd ℂ a)) }
  have hB (x : H) : ‖B x‖ ≤ C * ‖x‖ := by
    change ‖(InnerProductSpace.toDual ℂ H).symm (D x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans (hC 0)) (norm_nonneg _))
    exact bound x
  exact ⟨B.mkContinuous C hB,conv⟩

#print axioms weak_operator_limit
end Sym.Average
