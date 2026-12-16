import Q484.HeightGrid.PhysicalPaths
import Q484.Criterion.RegisterSelection
import Q484.Criterion.EntryFactors

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral Q484.Smooth Q484.Compression Real
variable {F L V N : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ] [Fintype N]

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 6000 in
theorem register_paths {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount) [Nonempty A]
    (places : Finset V) [Nonempty (↥places × N × (F →ₐ[L] ℂ))]
    (h m₀ N₀ s₀ t m r : ℕ) (weight : ℝ)
    (sample : V → N → (F →ₐ[L] ℂ) →
      Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₀ s₀) (sliceEndpoint h m₀ N₀ s₀) ℂ)
    (value : (SlicePaths h m₀ N₀ s₀ t → ℝ) → ℝ)
    (base overhead β tolerance : ℝ)
    (B : ℝ) (hB : 1 + 2 / (2 : ℝ)^r ≤ B)
    (hw : weight + 2 / (2 : ℝ)^r ≤ B) (hw' : weight ≤ 2^r) (hw₀ : 1 ≤ weight)
    (hmodel : ∀ v ∈ places, ∀ i φ,
      RegisterModel H I h m₀ N₀ s₀ a r ρ B weight tolerance (sample v i φ)) :
    let s := m₀*s₀
    let d := Fintype.card (sliceData h m₀ N₀ s₀)
    let e := sliceEntries h m₀ N₀ s₀ t
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₀ s₀
    let Y := sliceEndpoint h m₀ N₀ s₀
    ∀ (φ : A → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (hn : ∀ b T, 0 ≤ φ b T)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → siteBasis s d t i) (Fin (n * u + 1)) (χ b n))
    (diam : ℝ) (ha : 0 < diam) (hb : 0 ≤ base)
    (hv : ∀ Z, value Z = ⨆ b, diam * (log (φ b (fun j => (Z (e.symm ((groupLegs s d t).symm j)) : ℂ))) / log 2)),
    let K := ↥places × N × (F →ₐ[L] ℂ)
    let State := Fin a × (I × H)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ r * deg →
    (∀ b, SiteSum (siteBasis s d t) (PairedIndex r deg K) (φ b)) →
    diam * (log (Fintype.card (PairedIndex r deg K)) / log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^r) * B^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (r : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    (∀ b (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound a repeatCount s) × H) (Fin (packingBound a repeatCount s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H a repeatCount s) (gaugeRepeatState I H a repeatCount s) ℂ)
      (R' : Matrix (gaugeRepeatState I H a repeatCount s) (EndIndex s d) ℂ)
      (L₁ : Matrix (EndIndex s d) (gaugeRepeatState I H a repeatCount s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ b (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatCount × I) (Fin repeatCount × I) ℂ)
        (U w j) + D w j) R' L₁) ≤ exp (base * log 2 / diam)) →
    ∃ model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ,
      (∀ v ∈ places, ∀ i φ l k, ‖sample v i φ l k - model v i φ l k‖ ≤ tolerance) ∧
      Nonempty (SitePaths places t m weight model value base overhead β) := by
  intro s d e X Y φ χ hn mult powSites diam ha hb hv K State deg mass hm sumSites ho budget bound
  obtain ⟨model,c,change,R,L',approx,hc,hr,hz,hR,hL,eq⟩ :=
    register_models (Core := H) (Rep := I) (H := h) (m := m₀) (N := N₀) (s := s₀)
      (copies := a) (digits := r) (width := ρ) (entryBound := B) (budget := weight)
      (tolerance := tolerance) (fun _ : Unit => True) places (fun _ => sample) (fun _ _ => hmodel)
  obtain ⟨P,Q,prod,hp,hq⟩ := stationEntryFactors change hr hz hw₀ hw hw'
  let u : { x : Unit // True } := ⟨(), trivial⟩
  refine ⟨fun v i ψ l k => model () v i ψ l k, approx () trivial, ?_⟩
  refine physical_paths (I := I) (H := H) (a := a) (ρ := ρ) hrepeat places s d t m r weight
    (fun v i ψ l k => model () v i ψ l k) value base overhead β e
    (sliceInput h m₀ N₀ s₀) (sliceOutput h m₀ N₀ s₀) (sliceWord h m₀ N₀ s₀)
    (slicePosition_group h m₀ N₀ s₀ t) B hB hw hw' φ χ hn mult powSites diam ha hb hv
    hm sumSites ho budget (c u) (P u) (Q u) (R u) (L' u) (hc u) (hp u) (hq u) (hR u) (hL u) ?_ bound
  intro k j
  simp only [prod]
  exact eq u k j

end Q484.HeightGrid


