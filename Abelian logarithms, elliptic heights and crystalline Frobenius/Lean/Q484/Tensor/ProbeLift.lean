import Q484.Tensor.ProbePorts
import Q484.Spectral.LatticeErrorDigits

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} {J A : Type} [Fintype J] [Fintype A]
    {P : J → FixedPorts r R} {U : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)

def probeLift (V : CellArray c ℝ) : CellArray (probeJoin c d) ℝ :=
  Matrix.of fun x y => V (probeRows c d x).1 (probeCols P U y).1 *
    (latticeCellMatrix d (probeRows c d x).2 (probeCols P U y).2).re

theorem probeLift_entry (V : CellArray c ℝ) (x : cellRows (probeJoin c d))
    (y : ∀ a, ZMod (Sum.elim P U a).m) :
    (probeLift c d V x y : ℂ) =
      (V (probeRows c d x).1 (probeCols P U y).1 : ℂ) *
        latticeCellMatrix d (probeRows c d x).2 (probeCols P U y).2 := by
  obtain ⟨n, hn⟩ := latticeCellMatrix_integer d (probeRows c d x).2 (probeCols P U y).2
  simp [probeLift, hn]

theorem probeLift_split (E Z G : CellArray c ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ)) :
    ∀ x y, latticeCellMatrix (probeJoin c d) x y =
      ((probeLift c d E x y + (probeLift c d Z x y + probeLift c d G x y) : ℝ) : ℂ) := by
  intro x y
  rw [probeMatrix_entry, split]
  simp only [Complex.ofReal_add, probeLift_entry, add_mul]

theorem probeLift_Z (Z : CellArray c ℝ) (b : ℕ)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b) :
    ∀ x y, ∃ a : ℤ, probeLift c d Z x y = (a : ℝ) / 2 ^ b := by
  intro x y
  obtain ⟨a, ha⟩ := hZ (probeRows c d x).1 (probeCols P U y).1
  obtain ⟨n, hn⟩ := latticeCellMatrix_integer d (probeRows c d x).2 (probeCols P U y).2
  refine ⟨a*n, ?_⟩
  simp [probeLift, ha, hn, div_mul_eq_mul_div]

theorem probeLift_G (G : CellArray c ℝ) (q : ℕ)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    ∀ x y, ∃ a : ℤ, probeLift c d G x y = 2 ^ q * (a : ℝ) := by
  intro x y
  obtain ⟨a, ha⟩ := hG (probeRows c d x).1 (probeCols P U y).1
  obtain ⟨n, hn⟩ := latticeCellMatrix_integer d (probeRows c d x).2 (probeCols P U y).2
  refine ⟨a*n, ?_⟩
  simp [probeLift, ha, hn, mul_assoc]

end
end Q484.Tensor
