import Q484.Curve.AbsoluteFive

namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section
private abbrev Ω := AlgebraicClosure ℚ

private def weilEval : Ω ⊗[ℚ] DescentField →ₐ[Ω] (Fin 5 → Ω) :=
  AlgHom.pi fun i => Algebra.TensorProduct.lift (AlgHom.id Ω Ω)
    (algebraicFive i) (fun _ _ => Commute.all _ _)

private theorem weilEval_tmul (a : Ω) (b : DescentField) (i : Fin 5) :
    weilEval (a ⊗ₜ[ℚ] b) i = a * algebraicFive i b := by
  exact Algebra.TensorProduct.lift_tmul (AlgHom.id Ω Ω) (algebraicFive i) (fun _ _ => Commute.all _ _) a b

private theorem weilIndicator (i : Fin 5) :
    ∃ p : Ω ⊗[ℚ] DescentField, ∀ j, weilEval p j = if j = i then 1 else 0 := by
  have pair (j : Fin 5) : ∃ p : Ω ⊗[ℚ] DescentField,
      weilEval p i = 1 ∧ (j ≠ i → weilEval p j = 0) := by
    by_cases h : j = i
    · exact ⟨1, by simp, fun hn => (hn h).elim⟩
    obtain ⟨b, hb⟩ : ∃ b, algebraicFive i b ≠ algebraicFive j b := by
      by_contra! he
      exact h (algebraicFive.injective (AlgHom.ext he)).symm
    refine ⟨(algebraicFive i b - algebraicFive j b)⁻¹ •
      ((1 : Ω) ⊗ₜ[ℚ] b - algebraicFive j b ⊗ₜ[ℚ] (1 : DescentField)), ?_, ?_⟩
    · simp [map_smul, weilEval_tmul, inv_mul_cancel₀ (sub_ne_zero.mpr hb)]
    · intro _
      simp [map_smul, weilEval_tmul]
  choose p hp using pair
  refine ⟨∏ j, p j, fun j => ?_⟩
  rw [map_prod, Finset.prod_apply]
  split
  · subst j
    exact Finset.prod_eq_one (fun k _ => (hp k).1)
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hp j).2 h)

private theorem weilSurjective : Function.Surjective weilEval := by
  choose p hp using weilIndicator
  intro y
  refine ⟨∑ i, y i • p i, ?_⟩
  funext j
  simp [map_smul, Finset.sum_apply, hp]

def weilCoordinates : Ω ⊗[ℚ] DescentField ≃ₐ[Ω] (Fin 5 → Ω) := by
  have h : Module.finrank Ω (Ω ⊗[ℚ] DescentField) = Module.finrank Ω (Fin 5 → Ω) := by
    rw [Module.finrank_baseChange, descentFieldDegree, Module.finrank_pi, Fintype.card_fin]
  exact AlgEquiv.ofBijective weilEval
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := weilEval.toLinearMap) h).mpr weilSurjective, weilSurjective⟩

theorem weilCoordinates_tmul (a : Ω) (b : DescentField) (i : Fin 5) :
    weilCoordinates (a ⊗ₜ[ℚ] b) i = a * algebraicFive i b :=
  weilEval_tmul a b i

theorem weilCoordinates_galois (σ : Ω ≃ₐ[ℚ] Ω) (x : Ω ⊗[ℚ] DescentField) (i : Fin 5) :
    weilCoordinates (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id ℚ DescentField) x)
      (absoluteFive σ i) = σ (weilCoordinates x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [weilCoordinates_tmul, absoluteFiveApply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end
end Q484.Curve

