import Q484.Upper.WeightCard
import Q484.Upper.Actual
import Q484.Readout.GlobalOrdered

namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Readout Finset
open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [Fintype (K ≃ₐ[F] K)]
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)

include τ i hi

theorem nodeSamples
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus)
    (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l) :
    let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)
    (∀ g ∈ bad, g ≠ 1 ∧ FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)) ∧
    1 ∉ bad ∧ Fintype.card (↥bad × Bool) < Module.finrank ℚ K := by
  intro bad
  have hb := fun (g : K ≃ₐ[F] K) (hg : g ∈ bad) =>
    actual_event_budget e pool haux hdv eqns comp hc act r z y hr hy hpool g
      (mem_filter.mp hg).2
  have he : 1 ∉ bad := fun hg => (hb 1 hg).1 rfl
  exact ⟨hb, he, weightCard_lt τ i hi bad he⟩

theorem nodeGaloisSamples
    {I E : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [DistribMulAction (K ≃ₐ[F] K) E] {k : ℕ}
    (e : (Fin k → Letter I)) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set ((Fin k → Letter I) → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) ((Fin k → Letter I) → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (label : (I → ZMod modulus) →+ E) (hinj : Function.Injective label)
    (honto : ∀ t : E, modulus • t = 0 → ∃ v, label v = t)
    (Q : E) (hQ : ∀ g : K ≃ₐ[F] K, g • (modulus • Q) = modulus • Q)
    (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l) :
    let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => galOrdered (hdv l) label hinj honto Q hQ k) r g z)
    (∀ g ∈ bad, g ≠ 1 ∧ FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        ((globalOrdered label hinj honto Q hQ k) g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)) ∧
    1 ∉ bad ∧ Fintype.card (↥bad × Bool) < Module.finrank ℚ K := by
  have ht := nodeSamples τ i hi e pool haux hdv eqns comp hc
    (globalOrdered label hinj honto Q hQ k) r y z hr hy hpool
  simp only [globalOrdered_reduce] at ht
  exact ht

end Q484.Upper
