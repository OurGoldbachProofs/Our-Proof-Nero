import Q484.HeightGrid.RegisterPaths
import Q484.HeightGrid.StationFamilyPrice
import Q484.Criterion.StationObjective
import Q484.Upper.EdgeNonneg

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral Q484.Smooth Q484.Compression Q484.Upper Real
variable {F L V N : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ] [Fintype N]

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 6000 in
theorem station_register_paths {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount) {U : ℝ} {Γ : Type*} [Nonempty Γ]
    (places : Finset V) [Nonempty (↥places × N × (F →ₐ[L] ℂ))]
    (h m₀ N₀ s₀ t m r : ℕ) (weight : ℝ)
    (sample : V → N → (F →ₐ[L] ℂ) →
      Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₀ s₀) (sliceEndpoint h m₀ N₀ s₀) ℂ)
    (family : StationFamily (m₀*s₀) U Γ) (c aux overhead β tolerance : ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin repeatCount × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound a repeatCount (m₀*s₀)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin repeatCount × I) : ℝ) *
      Fintype.card (Fin (packingBound a repeatCount (m₀*s₀)) × H) * (U ^ 500)⁻¹)
    (B : ℝ) (hB : 1 + 2 / (2 : ℝ)^r ≤ B)
    (hw : weight + 2 / (2 : ℝ)^r ≤ B) (hw' : weight ≤ 2^r) (hw₀ : 1 ≤ weight)
    (hmodel : ∀ v ∈ places, ∀ i φ,
      RegisterModel H I h m₀ N₀ s₀ a r ρ B weight tolerance (sample v i φ)) :
    let s := m₀*s₀
    let d := Fintype.card (sliceData h m₀ N₀ s₀)
    let e := sliceEntries h m₀ N₀ s₀ t
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₀ s₀
    let Y := sliceEndpoint h m₀ N₀ s₀
    let K := ↥places × N × (F →ₐ[L] ℂ)
    let State := Fin a × (I × H)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ r * deg →

    family.scale * (log (Fintype.card (PairedIndex r deg K)) / log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^r) * B^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (r : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    ∃ model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ,
      (∀ v ∈ places, ∀ i φ l k, ‖sample v i φ l k - model v i φ l k‖ ≤ tolerance) ∧
      Nonempty (SitePaths places t m weight model
        (fun Z => stationObjective family d t (Z ∘ e.symm))
        (t * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c aux i.val)
        overhead β) := by
  intro s d e X Y K State deg mass hm ho budget
  let G := imageSystem family.chain d t
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  refine register_paths (A := planeImage family.chain d t) (I := I) (H := H)
    (a := a) (ρ := ρ) hrepeat places h m₀ N₀ s₀ t m r weight sample
    (fun Z => stationObjective family d t (Z ∘ e.symm))
    (t * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c aux i.val)
    overhead β tolerance B hB hw hw' hw₀ hmodel
    (fun b => (G b).value (siteBasis s d t))
    (fun b n => (G b).value (fun i => Fin n → siteBasis s d t i))
    (fun b => (G b).nonneg _) (fun b => (G b).power _)
    (fun b n k => (G b).siteSum _ _) family.scale family.bounds.1
    (edgeExpense_nonneg hc₀ haux₀ hend hmono) (fun _ => rfl)
    hm (fun b => (G b).siteSum _ _) ho budget ?_
  intro b
  exact station_family_price (A := a) (ρ := ρ) (I := I) (H := H) family b c aux hrepeat
    lower tree extn wires hc hcard haux hrank

end Q484.HeightGrid

