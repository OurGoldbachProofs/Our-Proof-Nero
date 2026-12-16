import Q484.Spectral.LatticeMesh

namespace Q484.Tensor
open Q484.Spectral

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)

theorem probePhysicalTranslate (v : ℝ × ℝ) (y : ↥(latticeLocations P)) :
    latticePhysical P x (origin + v) y =
      latticePhysical P x origin y + (R : ℝ)⁻¹ • v := by
  simp only [latticePhysical, latticePoint, smul_add]
  abel

theorem probePhysical (o : Fin r → Fin R) (i : Fin r) :
    latticePhysical P x origin (latticeLocation P o i) =
      (R : ℝ)⁻¹ • latticePoint x origin (fun j => (o j).val) + (R : ℝ)⁻¹ • x i := by
  simp only [latticePhysical, latticeLocation, latticePoint_checkAt, smul_add]

theorem probeTranslateLength (v p q : ℝ × ℝ) (k : ℕ) :
    cartesianLength (v + (k : ℝ)⁻¹ • p) (v + (k : ℝ)⁻¹ • q) =
      cartesianLength p q / (k : ℝ) := by
  change Real.sqrt (((v.1 + (k : ℝ)⁻¹ * p.1) - (v.1 + (k : ℝ)⁻¹ * q.1))^2 +
    ((v.2 + (k : ℝ)⁻¹ * p.2) - (v.2 + (k : ℝ)⁻¹ * q.2))^2) = _
  simp only [add_sub_add_left_eq_sub, ← mul_sub, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), inv_mul_eq_div]
  rfl

theorem probePhysicalLength (o : Fin r → Fin R) (i j : Fin r) :
    cartesianLength (latticePhysical P x origin (latticeLocation P o i))
      (latticePhysical P x origin (latticeLocation P o j)) =
      cartesianLength (x i) (x j) / (R : ℝ) := by
  rw [probePhysical, probePhysical, probeTranslateLength]

end Q484.Tensor
