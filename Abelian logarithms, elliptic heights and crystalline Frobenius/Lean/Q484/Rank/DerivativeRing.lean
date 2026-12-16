import Mathlib

namespace Q484.Rank
open Topology Filter
noncomputable section

variable (p : ℕ) [Fact p.Prime] {ρ G R : Type*} [Fintype ρ] [DecidableEq ρ]
    [AddCommGroup G] [Ring R]

private def scaledRat (a : ℚ_[p]) : (ρ → ℚ) →+ (ρ → ℚ_[p]) where
  toFun v := a • (fun i => algebraMap ℚ ℚ_[p] (v i))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

private theorem scaledRat_injective {a : ℚ_[p]} (ha : a ≠ 0) :
    Function.Injective (scaledRat (ρ := ρ) p a) := by
  intro x y h
  funext i
  apply (algebraMap ℚ ℚ_[p]).injective
  exact mul_left_cancel₀ ha (congrFun h i)

private theorem scaledRat_apply (a : ℚ_[p]) (T : Module.End ℚ (ρ → ℚ)) (v : ρ → ℚ) :
    scaledRat p a (T v) =
      ((LinearMap.toMatrix' T).map (algebraMap ℚ ℚ_[p])).mulVec (scaledRat p a v) := by
  change a • (fun i => algebraMap ℚ ℚ_[p] (T v i)) =
    ((LinearMap.toMatrix' T).map (algebraMap ℚ ℚ_[p])).mulVec
      (a • (fun i => algebraMap ℚ ℚ_[p] (v i)))
  rw [Matrix.mulVec_smul]
  congr 1
  rw [← LinearMap.toMatrix'_mulVec T v]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

variable (L : G →+ (ρ → ℚ_[p]))
section
variable (hL : Set.range L ∈ 𝓝 0)
    (f : R →+* AddMonoid.End G) (t : R → Module.End ℚ (ρ → ℚ))
    (h : ∀ s y, ((LinearMap.toMatrix' (t s)).map (algebraMap ℚ ℚ_[p])).mulVec (L y) =
      L (f s y))

include hL h in
private theorem derivative_test (v : ρ → ℚ) :
    ∃ (e : (ρ → ℚ) →+ (ρ → ℚ_[p])) (y : G), Function.Injective e ∧ e v = L y ∧
      ∀ s w z, e w = L z → e (t s w) = L (f s z) := by
  have ht : Tendsto (fun a : ℚ_[p] => a • (fun i => algebraMap ℚ ℚ_[p] (v i)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℚ_[p] => a • (fun i => algebraMap ℚ ℚ_[p] (v i))) :=
      continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ a : ℚ_[p] in 𝓝[≠] 0, a ≠ 0 := self_mem_nhdsWithin
  have hr : ∀ᶠ a : ℚ_[p] in 𝓝[≠] 0,
      a • (fun i => algebraMap ℚ ℚ_[p] (v i)) ∈ Set.range L := ht hL
  obtain ⟨a, ha, y, hy⟩ := (hne.and hr).exists
  refine ⟨scaledRat p a, y, scaledRat_injective p ha, hy.symm, ?_⟩
  intro s w z hw
  rw [scaledRat_apply, hw, h]

end

def derivativeRing (hL : Set.range L ∈ 𝓝 0)
    (f : R →+* AddMonoid.End G) (t : R → Module.End ℚ (ρ → ℚ))
    (h : ∀ s y, ((LinearMap.toMatrix' (t s)).map (algebraMap ℚ ℚ_[p])).mulVec (L y) =
      L (f s y)) : R →+* Module.End ℚ (ρ → ℚ) where
  toFun := t
  map_zero' := by
    apply LinearMap.ext
    intro v
    obtain ⟨e, y, he, hy, act⟩ := derivative_test p L hL f t h v
    apply he
    change e (t 0 v) = e 0
    rw [act 0 v y hy, map_zero, map_zero]
    simp
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨e, y, he, hy, act⟩ := derivative_test p L hL f t h v
    apply he
    change e (t 1 v) = e v
    rw [act 1 v y hy, hy, map_one]
    <;> rfl
  map_add' s r := by
    apply LinearMap.ext
    intro v
    obtain ⟨e, y, he, hy, act⟩ := derivative_test p L hL f t h v
    apply he
    change e (t (s+r) v) = e (t s v + t r v)
    rw [act _ v y hy, map_add e, act _ v y hy, act _ v y hy, map_add f]
    exact map_add L _ _
  map_mul' s r := by
    apply LinearMap.ext
    intro v
    obtain ⟨e, y, he, hy, act⟩ := derivative_test p L hL f t h v
    apply he
    change e (t (s*r) v) = e (t s (t r v))
    rw [act _ v y hy, act s _ _ (act r v y hy), map_mul f]
    <;> rfl

end
end Q484.Rank
