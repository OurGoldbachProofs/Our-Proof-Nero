import Mathlib

namespace Q484.Crystal

/-- Inside the invariant function field, D n consists of functions with
poles bounded by n times the orbit of the origin. The two coefficient
maps use the same local parameter at the origin. -/
theorem trace_compare {L U : Type*} [Field L] [Field U] [Algebra L U]
    (D : ℕ → Submodule L U) (c₂ c₃ : U →ₗ[L] L)
    (simple : ∀ u ∈ D 1, ∃ b : L, u = algebraMap L U b)
    (drop₂ : ∀ u ∈ D 2, c₂ u = 0 → u ∈ D 1)
    (drop₃ : ∀ u ∈ D 3, c₃ u = 0 → u ∈ D 2)
    (x y X Y : U) (hx : x ∈ D 2) (hy : y ∈ D 3) (hX : X ∈ D 2) (hY : Y ∈ D 3)
    (nx : c₂ x ≠ 0) (ny : c₃ y ≠ 0) (nX : c₂ X ≠ 0) (nY : c₃ Y ≠ 0)
    (old : (c₃ y)^2 = (c₂ x)^3) (new : (c₃ Y)^2 = (c₂ X)^3) :
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      X = algebraMap L U a * x + algebraMap L U b ∧
      Y = algebraMap L U c * y + algebraMap L U d * x + algebraMap L U e := by
  let a := c₂ X / c₂ x
  let c := c₃ Y / c₃ y
  have sub₂ (u : U) (h : u ∈ D 2) :
      ∃ b : L, u = algebraMap L U (c₂ u / c₂ x) * x + algebraMap L U b := by
    have low := drop₂ (u - (c₂ u / c₂ x) • x)
      ((D 2).sub_mem h ((D 2).smul_mem _ hx)) (by
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nx,sub_self])
    obtain ⟨b,hb⟩ := simple _ low
    rw [Algebra.smul_def] at hb
    exact ⟨b,by rw [add_comm]; exact sub_eq_iff_eq_add.mp hb⟩
  obtain ⟨b,hb⟩ := sub₂ X hX
  have low := drop₃ (Y - c • y) ((D 3).sub_mem hY ((D 3).smul_mem _ hy)) (by
    rw [map_sub,map_smul,smul_eq_mul,show c = c₃ Y / c₃ y from rfl,div_mul_cancel₀ _ ny,sub_self])
  obtain ⟨e,he⟩ := sub₂ _ low
  refine ⟨a,b,c,c₂ (Y - c • y) / c₂ x,e,div_ne_zero nX nx,div_ne_zero nY ny,?_,hb,?_⟩
  · unfold c a
    rw [div_pow,div_pow,old,new]
  · rw [add_assoc,← he,← Algebra.smul_def]
    abel

end Q484.Crystal


