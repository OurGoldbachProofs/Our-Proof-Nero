import Q484.HeightGrid.StationRegister
import Q484.ExtensionsFull.Dimensions

namespace Q484.ExtensionsFull
open Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper Real
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

theorem stationUpper {I H T : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r s d t digits : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ} {Γ : Type*} [Nonempty Γ]
    (family : StationFamily s U Γ) (c aux : ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U ^ 500)⁻¹) :
    let σ := EntryLabels Unit digits B
    let State := Fin A × (I × H)
    ∀ (mainBlock : T → (Fin s → Fin 2) → ℕ → Matrix State State σ)
      (rowFactor : T → (Fin s → Fin 2) → ℕ → Matrix State (Fin ρ) σ)
      (colFactor : T → (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) State σ)
      (rightEnd : T → Matrix State (EndIndex s d) σ)
      (leftEnd : T → Matrix (EndIndex s d) State σ),
    (∀ k (z : σ → ℂ), (∀ i b, entryMask i = some b → z i = if b then 1 else 0) →
    ∀ (_hr : 0 < r) (a base : ℝ) (_ha : 0 < a) (_hb : 0 ≤ base)
    (φ : ((∀ i, siteBasis s d t i) → ℂ) → ℝ) (_hn : ∀ T, 0 ≤ φ T)
    (χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ)
    (ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ)
    (_mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n)
    (_mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V)
    (_add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j))
    (_nonneg : ∀ n T, 0 ≤ χ n T)
    (_scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T)
    (_bound : ∀ (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / a)),
    φ (chainOutput (fun w i => (mainBlock k w i).map z +
      (rowFactor k w i).map z * (colFactor k w i).map z) ((rightEnd k).map z) ((leftEnd k).map z))
      ≤ exp (base * log 2 / a)) →
    ∀ (b : planeImage family.chain d t) k (z : σ → ℂ),
      (∀ i x, entryMask i = some x → z i = if x then 1 else 0) →
      (imageSystem family.chain d t b).value (siteBasis s d t)
        (chainOutput (fun w i => (mainBlock k w i).map z +
          (rowFactor k w i).map z * (colFactor k w i).map z)
          ((rightEnd k).map z) ((leftEnd k).map z)) ≤
        exp ((t * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c aux i.val) *
          log 2 / family.scale) := by
  intro σ State mainBlock rowFactor colFactor rightEnd leftEnd upper b k z hz
  let G := imageSystem family.chain d t b
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  let sums := fun n : ℕ => G.siteSum (fun i => Fin n → siteBasis s d t i)
    (Fin (n * (t*s*((r-1)^2)) + 1))
  exact upper k z hz hrepeat family.scale _ family.bounds.1
    (edgeExpense_nonneg hc₀ haux₀ hend hmono) (G.value (siteBasis s d t)) (G.nonneg _)
    (fun n => G.value (fun i => Fin n → siteBasis s d t i))
    (fun n => (sums n).ψ) (G.power _) (fun n => (sums n).mono)
    (fun n => (sums n).add) (fun n => (sums n).nonneg) (fun n => (sums n).scalar)
    (station_family_price (A := A) (ρ := ρ) (I := I) (H := H) family b c aux hrepeat
      lower tree extn wires hc hcard haux hrank)

theorem packedStationBounds {I H : Type} [Fintype I] [Fintype H] {A s d U : ℕ}
    (h : PackedWidths A (Fintype.card I) (Fintype.card H) s d U) :
    let ρ := ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹⌋₊
    ∃ (r : ℕ) (c aux : ℝ), 0 < r ∧ c ≤ (U:ℝ) ∧ 0 ≤ c ∧ 0 ≤ aux ∧
      c + aux ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*aux ∧
      (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
      (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (aux * log 2) ∧
      (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
        Fintype.card (Fin (packingBound A r s) × H) * ((U:ℝ) ^ 500)⁻¹ := by
  intro ρ
  obtain ⟨r,c,aux,hr,_,hc,ha,hu,hvol,hgap,hi,hh,hw⟩ := h
  refine ⟨r,c,aux,hr,hu,hc,ha,hvol,hgap,?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact ⟨hi,hh,hw⟩

end Q484.ExtensionsFull
