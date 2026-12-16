import Q484.Main.RegisterProbability

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical Fin.CommRing
namespace Q484.Main
open Q484.Upper Q484.MovingCompare Q484.Scales Q484.Quant Q484.Readout Q484.Geometry
open Q484.PositiveSection Q484.TangentBase Q484.Stopping Q484.Arch Q484.Smooth
open Q484.Spread Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ} [Nonempty (Fin n)]

/-- The same marked tower controls every choice of the complementary graphs. -/
theorem register_selected (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    {k p b d : ℕ} {j q : ℕ → ℕ}
    (hk : 2 ≤ k) (hd : d = Fintype.card (Fin k → Letter (Fin n)))
    (hb : 100*d*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period (baseCoordinates ℂ params good) (2 * Real.pi * Complex.I))
      (baseCoordinates ℂ params good mark) p b
      d r (j r) (q r))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (L : ℕ → IntermediateField K Ω)
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r))
    (Z : ℝ) (z : ℕ) :
    let t := baseCoordinates ℂ params good
    let τ := 2 * Real.pi * Complex.I
    let F := fun r => stageSystem k τ (scaledPeriod period t τ) (t mark) d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Fin n → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤ Z*(m r:ℝ)^z) →
      registerPhysicalData (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E R₀ params good period mark (fun r => degree b r (j r)) (1/(b:ℝ)) →
      ∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ u, label r u = y)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (v : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g v)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
          (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-(1/(b:ℝ))) := by
  have heq : d = (Fintype.card (Fin 1 × Letter (Fin n)))^k := hd.trans (by simp [Fintype.card_fun])
  clear hd
  subst d
  exact register_probability E R₀ params good period mark im him hk hb hs planes fw L Q Z z

end Q484.Main
