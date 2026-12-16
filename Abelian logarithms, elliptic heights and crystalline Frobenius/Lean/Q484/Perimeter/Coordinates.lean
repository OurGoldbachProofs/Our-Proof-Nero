import Mathlib

namespace Q484.Perimeter

noncomputable section

/-- A pair of linear coordinates, to be evaluated on displacements from x. -/
structure Chart (x : ℝ × ℝ) where
  s : (ℝ × ℝ) →ₗ[ℝ] ℝ
  t : (ℝ × ℝ) →ₗ[ℝ] ℝ
  inj : Function.Injective (fun v => (s v, t v))

namespace Chart

variable {x : ℝ × ℝ} (c : Chart x)

def U (p : ℝ × ℝ) : ℝ := c.t (p - x) / c.s (p - x)

def R (p : ℝ × ℝ) : ℝ := (c.s (p - x))⁻¹

theorem U_radial (p : ℝ × ℝ) {k : ℝ} (hk : 0 < k) :
    c.U (x + k • (p - x)) = c.U p := by
  unfold U
  rw [add_sub_cancel_left, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hk.ne']

theorem R_radial (p : ℝ × ℝ) {k : ℝ} (_hk : 0 < k) :
    c.R (x + k • (p - x)) = c.R p / k := by
  unfold R
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, mul_inv_rev, div_eq_mul_inv]

end Chart

private theorem complete_coordinate (s : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∃ v, 0 < s v) :
    ∃ t : (ℝ × ℝ) →ₗ[ℝ] ℝ, Function.Injective (fun v => (s v, t v)) := by
  have expand (v : ℝ × ℝ) : s v = v.1 * s (1,0) + v.2 * s (0,1) := by
    have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    calc
      s v = s (v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ)) := congrArg s hv
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  by_cases h₁ : s (1,0) = 0
  · have h₂ : s (0,1) ≠ 0 := by
      intro hz
      obtain ⟨v, hv⟩ := h
      simp [expand v, h₁, hz] at hv
    refine ⟨LinearMap.fst ℝ ℝ ℝ, ?_⟩
    intro u v huv
    have hs : s u = s v := congrArg Prod.fst huv
    have he : u.1 = v.1 := congrArg Prod.snd huv
    rw [expand u, expand v, he] at hs
    exact Prod.ext he (mul_right_cancel₀ h₂ (add_left_cancel hs))
  · refine ⟨LinearMap.snd ℝ ℝ ℝ, ?_⟩
    intro u v huv
    have hs : s u = s v := congrArg Prod.fst huv
    have he := congrArg Prod.snd huv
    change u.2 = v.2 at he
    rw [expand u, expand v, he] at hs
    exact Prod.ext (mul_right_cancel₀ h₁ (add_right_cancel hs)) he

/-- Strict separation supplies the positive coordinate on every site. -/
theorem exists_chart {S : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hS : S.Finite) (hne : S.Nonempty) (hx : x ∉ convexHull ℝ S) :
    ∃ c : Chart x, ∀ p ∈ S, 0 < c.s (p - x) := by
  have hclosed : IsClosed (convexHull ℝ S) := by
    apply Set.Finite.isClosed_convexHull (𝕜 := ℝ)
    exact hS
  obtain ⟨f, u, hxu, huf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ S) hclosed hx
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < f.toLinearMap (p - x) := by
    change 0 < f (p - x)
    rw [map_sub]
    exact sub_pos.mpr (hxu.trans (huf p (subset_convexHull ℝ S hp)))
  obtain ⟨p, hp⟩ := hne
  obtain ⟨t, hinj⟩ := complete_coordinate f.toLinearMap ⟨p - x, hpos p hp⟩
  exact ⟨⟨f.toLinearMap, t, hinj⟩, hpos⟩

end
end Q484.Perimeter
