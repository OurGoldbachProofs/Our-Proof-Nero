import Q484.HeightGrid.ChainPaths
import Q484.Criterion.LabelledChain

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral Real
variable {F L V N X Y : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 3200000 in
theorem physical_paths {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount) [Nonempty A]
    (places : Finset V) [Nonempty (↥places × N × (F →ₐ[L] ℂ))]
    (s d t m r : ℕ) (weight : ℝ)
    (model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
    (base overhead β : ℝ)
    (e : ((Fin t → X) × (Fin t → Y)) ≃ ChainEntries s d t)
    (x y : X × Y → EndIndex s d) (word : X × Y → Fin s → Fin 2)
    (hpos : ∀ u i,
      let z := e.symm ((groupLegs s d t).symm u)
      let j := (z.1 i,z.2 i)
      x j = u (.inl 0) i ∧ y j = u (.inl 1) i ∧ word j = fun a => u (.inr a) i)
    (B : ℝ) (hB : 1 + 2 / (2 : ℝ)^r ≤ B)
    (hw : weight + 2 / (2 : ℝ)^r ≤ B) (hw' : weight ≤ 2^r)
    (φ : A → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (hn : ∀ b T, 0 ≤ φ b T)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → siteBasis s d t i) (Fin (n * u + 1)) (χ b n))
    (diam : ℝ) (ha : 0 < diam) (hb : 0 ≤ base)
    (hv : ∀ Z, value Z = ⨆ b, diam * (log (φ b (fun j => (Z (e.symm ((groupLegs s d t).symm j)) : ℂ))) / log 2)) :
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
    ∀ (c : K → ℕ → Fin 2 → Fin a → Matrix H H ℂ)
      (P : K → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q : K → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ)
      (R : K → Matrix State (EndIndex s d) ℂ)
      (L' : K → Matrix (EndIndex s d) State ℂ),
    (∀ k j b h i l, EntryRange r B (c k j b h i l)) →
    (∀ k j b i l, EntryRange r B (P k j b i l)) →
    (∀ k j b i l, EntryRange r B (Q k j b i l)) →
    (∀ k i l, EntryRange r B (R k i l)) →
    (∀ k i l, EntryRange r B (L' k i l)) →
    (∀ k : ↥places × N × (F →ₐ[L] ℂ), ∀ j,
      (L' k * gaugeProduct (fun i => assignedBlocks (repeatedInput I (c k i (chainLetter (word j) i))) +
        P k i (chainLetter (word j) i) * Q k i (chainLetter (word j) i)) s * R k) (y j) (x j) =
      model k.1.val k.2.1 k.2.2 j.1 j.2) →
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
    Nonempty (SitePaths places t m weight model value base overhead β) := by
  intro K State deg mass hm sumSites ho budget c P Q R L' hc hp hq hR hL hmodel bound
  obtain ⟨D,P₁,Q₁,R₁,L₁,repr,upper⟩ := labelledChain (α := Unit) t repeatCount r B hB
    (fun _ => c) (fun _ => P) (fun _ => Q) (fun _ => R) (fun _ => L')
    (fun _ => hc) (fun _ => hp) (fun _ => hq) (fun _ => hR) (fun _ => hL)
  obtain ⟨z,hz,hbound,hsize,eq⟩ := repr ()
  have hB' : 1 ≤ B := (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / (2 : ℝ)^r)).trans hB
  refine chain_paths places s d t m r weight model value base overhead β e x y word hpos
    entryMask (.inl false) (.inl true) rfl rfl z hz B hB' hw hw' hbound hsize φ χ hn mult
    powSites diam ha hb hv hm sumSites ho budget D P₁ Q₁ R₁ L₁ ?_ ?_
  · intro k j
    rw [eq k (word j)]
    exact hmodel k j
  · intro b k w h
    let sums := fun n => powSites b n (t*s*((repeatCount-1)^2))
    exact upper k w h hrepeat diam base ha hb (φ b) (hn b) (χ b)
      (fun n => (sums n).ψ) (mult b) (fun n => (sums n).mono)
      (fun n => (sums n).add) (fun n => (sums n).nonneg) (fun n => (sums n).scalar) (bound b)

end Q484.HeightGrid
