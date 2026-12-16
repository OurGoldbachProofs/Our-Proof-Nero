import Q484.Tensor.ProbeMovement
import Q484.Tensor.ProbeGeometry
import Q484.Spectral.LatticeProductDef

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

def probeLocalCost (cost : ProbeGlobalCost) (R : ℕ) (v : ℝ × ℝ) : ProbeGlobalCost :=
  fun Y _ x D _ U => (R : ℝ) * cost Y (fun i => v + (R : ℝ)⁻¹ • x i) D U

structure ProbeNormal (cost : ProbeGlobalCost) {S : Type} [Fintype S]
    (x : S → ℝ × ℝ) (H : OrdinarySystem S) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  value : ∀ (D : S → Type) [∀ i, Fintype (D i)] (U : (∀ i, D i) → ℂ), U ≠ 0 →
    cost S x D U = a * (log (H.value D U) / log 2)
  placed : ∀ {Y : Type} [Fintype Y] (f : Y → S)
    (D : Y → Type) [∀ i, Fintype (D i)] (U : (∀ i, D i) → ℂ), U ≠ 0 →
    cost Y (fun i => x (f i)) D U = a * (log (H.placed f D U) / log 2)

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R)

def probeShift (o : Fin r → Fin R) : ℝ × ℝ :=
  (R : ℝ)⁻¹ • latticePoint x origin (fun j => (o j).val)

include hR in
theorem probeRescale (cost : ProbeGlobalCost)
    (H : OrdinarySystem ↥(latticeLocations P)) (a : ℝ)
    (source : ProbeNormal cost (latticePhysical P x origin) H a)
    (o : Fin r → Fin R) (Q : OrdinarySystem (Fin r)) (t : ℝ)
    (tile : ProbeNormal (probeLocalCost cost R (probeShift x origin o)) x Q t)
    (B : (∀ s, latticeBlockAlphabet P s) → ℂ) (hB : B ≠ 0) :
    a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
      t * (log (Q.value (latticeBlockAlphabet P) B) / log 2) / R := by
  rw [← source.placed (latticeLocation P o) _ B hB, ← tile.value _ B hB]
  change _ ≤ (R : ℝ) * cost (Fin r) (fun i => probeShift x origin o +
    (R : ℝ)⁻¹ • x i) (latticeBlockAlphabet P) B / R
  simp only [probePhysical, probeShift]
  rw [mul_div_cancel_left₀ _ (show (R : ℝ) ≠ 0 by positivity)]

end
end Q484.Tensor
