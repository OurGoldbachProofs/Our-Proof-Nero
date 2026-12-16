import Q484.CrystalFull.ManyUpper
namespace Q484.CrystalFull
open Q484.General Q484.Height Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical
set_option maxHeartbeats 900000
variable (F : Type) [Field F] [NumberField F]
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {G : Type} [Group G] [Fintype G] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime]
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ)
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))

structure FiniteNodeLift where
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  [algK : Algebra F K]
  [towerK : IsScalarTower ℚ F K]
  [fdK : FiniteDimensional F K]
  [galK : IsGalois F K]
  [finK : Fintype (K ≃ₐ[F] K)]
  modulus : ℕ
  aux : ℕ
  [nonzero : NeZero modulus]
  haux : aux ∣ modulus
  hdv : ∀ l : ↥pool, l.val ∣ modulus
  act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus
  f : (K ≃ₐ[F] K) →* G
  onto : Function.Surjective f
  agree : ∀ g p, ρ p (f g) = reduceRepresentation (hdv p) act g
  cert : NodeOrbitData e pool haux hdv eqns comp hc act r y z threshold

theorem finite_node_bound (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (model : FiniteNodeLift F e pool eqns comp hc r y z threshold ρ) :
    ((univ.filter (fun g : G => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc ρ r g z)).card : ℝ) /
        (univ : Finset G).card ≤ (Module.finrank ℚ F : ℝ) * threshold := by
  rcases model with ⟨K,_,_,_,_,_,_,_,modulus,aux,_,haux,hdv,act,f,onto,agree,cert⟩
  exact tate_node_upper e pool haux hdv eqns comp hc act r y z threshold hr hy hpool ρ f onto agree cert
end Q484.CrystalFull
