import Q484.Perimeter.Gluing
import Q484.Tensor.ProjectionPlanar

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral

private theorem axisWeights {x R : ℝ} (hR : 0 < R) (hx : |2*x| ≤ R) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a*R + b*(-R) = 2*x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine ⟨(R+2*x)/(2*R), (R-2*x)/(2*R),
    div_nonneg (by linarith) (by positivity),
    div_nonneg (by linarith) (by positivity), ?_, ?_⟩ <;>
    field_simp <;> ring

private theorem inDiamond {x y R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hx : |2*x| ≤ R) (hy : |2*y| ≤ C) :
    (x,y) ∈ convexHull ℝ ({(0,C),(0,-C),(R,0),(-R,0)} : Set (ℝ × ℝ)) := by
  let t : Set (ℝ × ℝ) := {(0,C),(0,-C),(R,0),(-R,0)}
  have hc := convex_convexHull ℝ t
  have hi := subset_convexHull ℝ t
  have h₁ : (2*x, (0 : ℝ)) ∈ convexHull ℝ t := by
    obtain ⟨a,b,ha,hb,hs,he⟩ := axisWeights hR hx
    have h := hc (hi (show (R,0) ∈ t by simp [t]))
      (hi (show (-R,0) ∈ t by simp [t])) ha hb hs
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, he] using h
  have h₂ : ((0 : ℝ), 2*y) ∈ convexHull ℝ t := by
    obtain ⟨a,b,ha,hb,hs,he⟩ := axisWeights hC hy
    have h := hc (hi (show (0,C) ∈ t by simp [t]))
      (hi (show (0,-C) ∈ t by simp [t])) ha hb hs
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, he] using h
  have h := hc h₁ h₂ (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2 : ℝ) • (2*x,(0 : ℝ)) + (1/2 : ℝ) • ((0 : ℝ),2*y) = (x,y) by
    ext <;> simp] at h
  exact h

private theorem diamondCost (R C : ℝ) :
    δ {(0,C),(0,-C),(R,0),(-R,0)} ≤ 2 * Real.sqrt (R^2+C^2) := by
  have h := quad_bound (R,0) (-R,0) (0,C) (0,-C)
  rw [δ_triple, δ_triple, δ_pair] at h
  unfold cartesianLength at h
  simp only [sub_zero, zero_sub, neg_sq, sub_neg_eq_add, zero_add,
    show (-R-R)^2 = (R+R)^2 by ring] at h
  linarith only [h]

/-- Paper lines 5298–5304. A positive deficit is contradicted by taking
the horizontal radius larger than the squared vertical radius divided by it. -/
theorem rhombus_bound (Δ : Set (ℝ × ℝ) → ℝ)
    (mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → s.Nonempty → t.Finite → t.Nonempty →
      s ⊆ convexHull ℝ t → δ s - Δ s ≤ δ t - Δ t)
    (lower : ∀ {s : Set (ℝ × ℝ)} {a b}, s.Finite → a ∈ s → b ∈ s →
      cartesianLength a b ≤ Δ s)
    {s : Set (ℝ × ℝ)} (hs : s.Finite) (hne : s.Nonempty) : δ s - Δ s ≤ 0 := by
  by_contra! hgap
  obtain ⟨B,hB⟩ := (hs.image (fun p => |2*p.1| + |2*p.2|)).bddAbove
  let C := max B 1
  have hc : B ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨R,hmax⟩ := exists_gt (max C (C^2 / (δ s - Δ s)))
  obtain ⟨hR,hbig⟩ := max_lt_iff.mp hmax
  have hr := hC.trans hR
  let t : Set (ℝ × ℝ) := {(0,C),(0,-C),(R,0),(-R,0)}
  have ht : t.Finite := by simp [t]
  have he : s ⊆ convexHull ℝ t := by
    rintro ⟨x,y⟩ hp
    have hb : |2*x| + |2*y| ≤ C := (hB ⟨(x,y),hp,rfl⟩).trans hc
    exact inDiamond hr hC (by linarith [abs_nonneg (2*y)]) (by linarith [abs_nonneg (2*x)])
  have hmono := mono hs hne ht ⟨(R,0),by simp [t]⟩ he
  have hl := lower ht (show (R,0) ∈ t by simp [t]) (show (-R,0) ∈ t by simp [t])
  rw [show cartesianLength (R,0) (-R,0) = R+R by
    simp only [cartesianLength, sub_neg_eq_add, sub_self,
      show (0 : ℝ)^2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos (add_pos hr hr)]] at hl
  have hu : δ t ≤ 2 * Real.sqrt (R^2+C^2) := diamondCost R C
  have hsq := Real.sq_sqrt (show 0 ≤ R^2+C^2 by positivity)
  have hbound : R + (δ s - Δ s)/2 ≤ Real.sqrt (R^2+C^2) := by linarith
  have hpow := pow_le_pow_left₀ (by positivity) hbound 2
  nlinarith only [hpow, hsq, (div_lt_iff₀ hgap).mp hbig, sq_nonneg (δ s - Δ s)]

end Q484.Perimeter



