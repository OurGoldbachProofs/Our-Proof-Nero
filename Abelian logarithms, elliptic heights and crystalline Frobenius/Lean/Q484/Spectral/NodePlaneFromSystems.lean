import Q484.Spectral.SystemBounds
import Q484.Spectral.NodeSize
import Q484.Spectral.NodeIdeal
import Q484.Upper.NodePlane

namespace Q484.Spectral
open Q484.Upper Real
open scoped Classical

set_option maxHeartbeats 1800000 in
noncomputable def nodePlaneFromSystems {s d t : ℕ} {Ω : Type} [Nonempty Ω]
    (J : Type) [Fintype J] (L : ℕ) (C H : ℝ)
    (G : Ω → OrdinarySystem (ChainSites s))
    (a U : ℝ) (ha : 0 < a) (ha2 : a ≤ 2) (hu : 40 ≤ U)
    (hs : (s : ℝ) ≤ U) (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (ω : Ω)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (Δ : Set (ℝ × ℝ) → ℝ)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (mult : ∀ B D, systemValue G d t ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k))
    (hbit : ∀ k i, 0 < bit k i sharedBit ∧
      a * (log (bit k i sharedBit) / log 2) =
        Δ {(0,0),(1,0),stationPoint (U^20)⁻¹ (stationAbscissa s U (i.val+1))})
    (hdata : ∀ k, 0 < data k (sharedData d) ∧
      a * (log (data k (sharedData d)) / log 2) = Δ {(0,0),(1,0)} * (log d / log 2))
    (atg : ∀ (Z W : (ChainEntries s d t) → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
      (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
      (∀ i, ∃ n : ℤ, W i = 2 ^ q * (n : ℝ)) →
      let ρ := Real.log (1 + 3 * (frob (identityPower s d t - Z - W) / frob (identityPower s d t))) / Real.log 2 +
        (b : ℝ) / (b + (q : ℝ))
      ρ < 1 → (1 - ρ) * (planeValue (systemValue G d t) a (identityPower s d t) - planeValue (systemValue G d t) a Z) ≤
        ρ * (a * (Real.log (Fintype.card (ChainEntries s d t)) / Real.log 2)) +
          a * (Real.log 3 / Real.log 2)) : NodePlane J s d t L U C H where
  Ω := Ω
  diam := a
  a := a
  ha := ha
  haU := by nlinarith only [ha2, hu]
  φ := systemValue G d t
  ψ := fun w => (G w).value (fun i => ((Fin (2*L+1) × Bool) × J) × siteBasis s d t i)
  unitφ := fun w => (G w).value (fun _ => Unit)
  mono := fun w => (G w).mono _ _
  restrict := fun w => (G w).mono _ _
  unit := fun w => (G w).unit
  add := fun w => (G w).add _ _
  atg := planeComparison (systemValue G d t) (fun w => (G w).value (fun _ => Unit))
    (fun w => (G w).mono _ _) (fun w => (G w).unit) a ha _ a atg
  scalar := fun w => (G w).mono _ _
  ideal := ⟨⟨ω, bit, data, Δ, pair, triple, mult, hbit, hdata,
    (systemBounds (t := t) G hd a ha).1⟩⟩
  size := nodeSize hu hs hdU ht ha2 (systemBounds (t := t) G hd a ha).2.1
    (systemBounds (t := t) G hd a ha).2.2

end Q484.Spectral
