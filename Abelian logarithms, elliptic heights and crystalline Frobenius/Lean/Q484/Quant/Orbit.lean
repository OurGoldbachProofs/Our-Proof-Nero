import Q484.Upper.Data
import Q484.Quant.Stage

namespace Q484.Quant
open Q484.Upper Q484.Main Q484.Stopping Q484.Readout Finset
open scoped Classical

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The upper input of prime_invariance, uniformly over the graphs.
Only the lower bound on primes is rounded up. -/
theorem orbit_event_upper {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus)
    {y β L a : ℝ} (hy : 0 < y) (hr : 0 < groupCount β y)
    (hp : ∀ p ∈ pool, y ≤ (p : ℝ))
    (models : ∀ z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      Nonempty (OrbitData e pool haux hdv eqns comp hc act (groupCount β y) ⌈y⌉₊ z
        (stageD β L y ^ (-a)))) :
    ∀ z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns,
      ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
        (fun l => reduceRepresentation (hdv l) act) (groupCount β y) g z)).card : ℝ) /
        (univ : Finset (K ≃ₐ[F] K)).card ≤
        (Module.finrank ℚ F : ℝ) * stageD β L y ^ (-a) := by
  intro z
  obtain ⟨cert⟩ := models z
  exact OrbitData.upper e pool haux hdv eqns comp hc act (groupCount β y) ⌈y⌉₊ z
    (stageD β L y ^ (-a)) hr (Nat.ceil_pos.mpr hy)
    (fun p h => Nat.ceil_le.mpr (hp p h)) cert

end Q484.Quant
