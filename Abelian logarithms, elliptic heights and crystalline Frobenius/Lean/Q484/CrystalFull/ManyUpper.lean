import Q484.CrystalFull.ManyTransfer
namespace Q484.CrystalFull
open Q484.General Q484.Height Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
theorem tate_node_upper {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {G : Type} [Group G] [Fintype G] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (f : (K ≃ₐ[F] K) →* G) (onto : Function.Surjective f)
    (agree : ∀ g p, ρ p (f g) = reduceRepresentation (hdv p) act g)
    (cert : NodeOrbitData e pool haux hdv eqns comp hc act r y z threshold) :
    ((univ.filter (fun g : G => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      ρ r g z)).card : ℝ) /
        (univ : Finset G).card ≤ (Module.finrank ℚ F : ℝ) * threshold := by
  let W := fun l : ↥pool => reducedEquationLattice l.val eqns
  have he (g : K ≃ₐ[F] K) : complementEvent W comp hc ρ r (f g) z =
      complementEvent W comp hc (fun l => reduceRepresentation (hdv l) act) r g z := by
    unfold complementEvent
    simp_rw [agree]
  rw [image_event_ratio f onto (fun g => complementEvent W comp hc ρ r g z)]
  simp_rw [he]
  exact NodeOrbitData.upper e pool haux hdv eqns comp hc act r y z threshold hr hy hpool cert
end Q484.CrystalFull
