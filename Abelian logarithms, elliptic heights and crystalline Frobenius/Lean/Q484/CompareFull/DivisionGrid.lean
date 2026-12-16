import Q484.CompareFull.DivisionInput
import Q484.MixedFull.DivisionNode
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
theorem divisionGrid_of_lift {M D : ℕ → ℕ}
    {k d : ℕ} 
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    {origin : (Fin k → Fin d) → L} {tensor : (Fin k → Fin d) → MvPolynomial Vars L}
    {gridPower : ℕ} {b₀ : ℝ} {e₁ : ℕ}
    {E : Type} [Field E] {ι : L →+* E} {Γ : Vars → E}
    {p : ℕ} [Fact p.Prime] {v₀ : Ideal (𝓞 L)} [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] :
    ∀ {j power : ℕ} {E₀ K₀ C₀ accuracy cGrid : ℝ} {a : ℕ} {u T A C : ℝ}
      {matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)} {tangent : Matrix (Fin d) (Fin d) ℂ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k))},
      LiftGrid L M D k d p e₁ power E₀ K₀ C₀ accuracy Vars origin tensor gridPower b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ →
      DivisionGrid L M D k d p e₁ power E₀ K₀ C₀ accuracy Vars origin tensor gridPower b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ := by
  intro j power E₀ K₀ C₀ accuracy cGrid a u T A C matrix tangent S recv
  unfold DivisionGrid
  intro m N β R J₀ slots G nz nb K _ _ _ _
    σ₀ hindex χ hχ hχmul idx U V hDM h₀ hsampled ζ hζ hroot hval
    B hB hB' hU hV left bad hbad hleft hjoint hsize P sz places Kv embed hfield fw ρ hcompat
    grid hgrid hinj hZ I Ω limit point perm raw Z proj trim hproj original deleted H cost hH hlim hcost
    hd hu hnorm arch sample corrected ht hc hcorrect base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside node
  refine recv (G := G) σ₀ hindex divisionQ divisionQ_bijective (fun _ => χ) (fun _ => hχ)
    divisionQ_mul (fun _ => hχmul) idx U V hDM hsampled ζ hζ hroot
    hB hB' hU hV left hbad hleft hjoint hsize hfield fw ρ hcompat grid hgrid hinj hZ
    perm raw Z proj trim hproj original deleted H cost hH hlim hcost hd hu hnorm arch ht hc hcorrect ?_
  intro lift poly hrank tens h₁ left₁ v hv i φ
  obtain ⟨g,W,hWM,hh,hM,hW,boxes⟩ := node v hv i φ
  refine ⟨g,?_⟩
  rw [hsplit]
  exact division_node (m := m) (k := k) (d := d) (D j) E₀ accuracy power base C₀ extra g φ σ₀.toRingHom χ tensor
    (fun a => grid v a (i a)) ζ (perm v) (fun r w => raw (r,w)) proj trim (fun r w => lift v (r,w))
    (fun _ : Fin k => (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ)
      (fun a => (grid v a (i a) : ℂ))))ᵀ) W hχ hζ hroot hval hWM hh hM hW ℓ a₀ a₁ deleted hl hs hn ha ha₁ hb
    (fun r w => hrank v hv (r,w) (fun a => (grid v a (i a) : K)) φ.toRingHom) hside boxes
#print axioms divisionGrid_of_lift
end Q484.CompareFull
