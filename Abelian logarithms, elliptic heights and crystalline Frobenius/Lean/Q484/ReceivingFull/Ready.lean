import Q484.ReceivingFull.Full
open Q484.General
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Tensor Finset
open scoped Fin.CommRing
set_option maxRecDepth 4096
set_option pp.maxSteps 100
set_option Elab.async false
set_option synthInstance.maxHeartbeats 15000
open Q484.Criterion
open Q484.Local Q484.Smooth
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.PositiveSection

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def Ready (F : Type) [Field F] [NumberField F] (J : Type) [Fintype J]
    (n N l p g t height c m₀ order d₀ b₀ n₀ bitsMax : ℕ) [NeZero N]
    (H₀ G radius δ Hq Hw Hpoint size prec S : ℝ) : Prop :=
    let B := H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      (t.choose (g+1) : ℝ) * G + Real.log N
    let cut := discCutoff bitsMax d₀ order radius δ (2*prec)
    let Hrecv := (bitsMax:ℝ)*Real.log 2 + (d₀:ℝ)*Real.log (max 1 radius) + ((cut+order:ℕ):ℝ)*Real.log (1/δ)
    let d := cut + order + (d₀ + (cut + order)*b₀)
    let H₁ := zeroDiscHeight J n l cut order
      (zeroWordHeight (Unit ⊕ (Option (Fin n) × J)) l (cut+order) d₀ b₀ Hq Hw)
    let degree := 2*(cut+order)+cut
    let H := H₁ + Real.log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    let logSize := Real.log (((d:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    let aMax := (H + height*Real.log N*d + logSize) / Real.log 2
    let hTotal := (H + (B + height*Real.log N)*d + logSize + Hrecv) / Real.log 2
    let M := S/1000
    0 ≤ prec ∧ 0 ≤ size ∧ n₀^2 ≤ t ∧
    1 + c * (((t:ℝ)+1)^c * (((t:ℝ)+1)^c + 1)) ≤ (2:ℝ)^(m₀:ℝ) ∧
    1000 ≤ S ∧
    max 0 (ballThreshold F + (t:ℝ) * (H + (Hpoint + Real.log N)*d + logSize)) +
      Real.log 2 ≤ M * Real.log 2 ∧
    hTotal ≤ M ∧ (c:ℝ) * Real.log (t.factorial:ℝ) ≤ M ∧
    (m₀:ℝ) ≤ M ∧ aMax ≤ M ∧
    Real.log ((c:ℝ)+1) ≤ M ∧ Real.log (((t:ℝ)+1)^c) ≤ M ∧
    Real.log (Fintype.card (JetIndex l order × FullGrid (Fin n) N):ℝ) ≤ M ∧
    size ≤ M ∧ Hrecv + (c:ℝ) * Real.log (t.factorial:ℝ) ≤ M * Real.log 2 ∧
    prec ≤ M ∧ Real.log (p:ℝ) ≤ M ∧ ballThreshold F ≤ M ∧
    discCutoffCost radius δ * ((bitsMax:ℝ)+d₀+order+2*prec+1) ≤ S
end Q484.ReceivingFull
