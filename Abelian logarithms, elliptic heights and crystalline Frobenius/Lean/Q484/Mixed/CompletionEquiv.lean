import Mathlib

namespace Q484.Mixed
open UniformSpace

variable {F A B : Type*} [Field F] [NormedField A] [NormedField B]

private theorem dense_extension [CompleteSpace B] (σ : F →+* A) (τ : F →+* B)
    (hσ : DenseRange σ) (hn : ∀ x, ‖σ x‖ = ‖τ x‖) :
    ∃ f : A → B, Continuous f ∧ ∀ x, f (σ x) = τ x := by
  let : MetricSpace F := MetricSpace.induced σ σ.injective inferInstance
  have hi : Isometry σ := Isometry.of_dist_eq fun _ _ => rfl
  have hj : Isometry τ := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (τ x) (τ y) = dist (σ x) (σ y)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, hn]
  have he := hi.isUniformInducing.isDenseInducing hσ
  exact ⟨he.extend τ,
    (uniformContinuous_uniformly_extend hi.isUniformInducing hσ hj.uniformContinuous).continuous,
    fun x => he.extend_eq hj.continuous x⟩

theorem completionEquiv [CompleteSpace A] [CompleteSpace B]
    (σ : F →+* A) (τ : F →+* B) (hσ : DenseRange σ) (hτ : DenseRange τ)
    (hn : ∀ x, ‖σ x‖ = ‖τ x‖) :
    ∃ e : A ≃+* B, Isometry e ∧ ∀ x, e (σ x) = τ x := by
  obtain ⟨f, hf, h⟩ := dense_extension σ τ hσ hn
  obtain ⟨g, hg, k⟩ := dense_extension τ σ hτ (fun x => (hn x).symm)
  have left (x : A) : g (f x) = x := by
    refine hσ.induction_on x (isClosed_eq (hg.comp hf) continuous_id) ?_
    intro t
    rw [h, k]
  have right (y : B) : f (g y) = y := by
    refine hτ.induction_on y (isClosed_eq (hf.comp hg) continuous_id) ?_
    intro t
    rw [k, h]
  have add (z : A × A) : f (z.1 + z.2) = f z.1 + f z.2 := by
    refine (hσ.prodMap hσ).induction_on z (isClosed_eq (hf.comp continuous_add)
      ((hf.comp continuous_fst).add (hf.comp continuous_snd))) ?_
    rintro ⟨x,y⟩
    change f (σ x + σ y) = f (σ x) + f (σ y)
    rw [← map_add, h, h, h, map_add]
  have mul (z : A × A) : f (z.1 * z.2) = f z.1 * f z.2 := by
    refine (hσ.prodMap hσ).induction_on z (isClosed_eq (hf.comp continuous_mul)
      ((hf.comp continuous_fst).mul (hf.comp continuous_snd))) ?_
    rintro ⟨x,y⟩
    change f (σ x * σ y) = f (σ x) * f (σ y)
    rw [← map_mul, h, h, h, map_mul]
  let e : A ≃+* B :=
    { toFun := f
      invFun := g
      left_inv := left
      right_inv := right
      map_add' := fun x y => add (x,y)
      map_mul' := fun x y => mul (x,y) }
  have norm (x : A) : ‖e x‖ = ‖x‖ := by
    change ‖f x‖ = ‖x‖
    refine hσ.induction_on x (isClosed_eq hf.norm continuous_norm) ?_
    intro t
    rw [h, hn]
  refine ⟨e, Isometry.of_dist_eq ?_, h⟩
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm]

end Q484.Mixed
