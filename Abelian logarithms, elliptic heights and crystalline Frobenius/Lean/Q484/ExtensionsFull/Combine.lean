import Q484.ExtensionsFull.Round
import Q484.TraceFull.RoundActual

namespace Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open NumberField Q484.Division
open scoped Classical NumberField
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
variable {F V L : Type} [Field F] [NumberField F] [Fintype L]

theorem trace_and_round {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r t digits m n N ℓ : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ} {Γ : Type*} [Nonempty Γ]
    (family : StationFamily (m*ℓ) U Γ) (c aux : ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r (m*ℓ)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r (m*ℓ)) × H) * (U ^ 500)⁻¹)
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (q : ℕ) (places : Finset (Ideal (𝓞 F)))
    [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))] (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (original : ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (T : Ideal (𝓞 F) → L → ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)) → F)
    (hT : ∀ v ∈ places, ∀ i r coef, T v i (r,coef) =
      ∏ k : Fin t, readMatrix (sample v i) (r k,coef k))
    (coef : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (original j - ∑ i, coef M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * original j))
    (scale radius β γ : ℝ) (hp : 0 < scale) (hr : 2 ≤ radius)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-γ) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ scale * radius ^ (β - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m ℓ) × (Fin t → Col n m N ℓ)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ scale * radius ^ (β - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), good v i σ →
      RegisterModel H I n m N ℓ A digits ρ B budget
        ((2 : ℝ) ^ (-(scale * radius ^ D))) ((sample v i).map σ))
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (precision : ℕ) (overhead : ℝ) :
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n m N ℓ)
    let value := planeValue (systemValue (imageSystem family.chain d t) d t) family.scale
    let base := (t : ℝ) * ∑ i : Fin (m*ℓ+1),
      edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U c aux i.val
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    family.scale * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    ∃ lift : Ideal (𝓞 F) → L → F,
      (∀ j, ∃ u : ℤ, (Algebra.trace ℚ F
        (rawTraceArray places (fun _ => Finset.univ) ξ original lift T j) : ℝ) = 2 ^ q * (u : ℝ)) ∧
    ∃ rounded : ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t → ℝ,
      (∀ j, ∃ n : ℤ, rounded j = (n : ℝ) / 2 ^ precision) ∧
      ‖(∑ v ∈ places, ∑ i : L, rawVector (lift v i) (T v i)) -
          traceVector (rounded ∘ streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)‖ ≤
        (∑ _v ∈ places, ∑ _i : L, discTraceError scale radius β γ D) +
        (loss + Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
          (2 * coeffMass / (2 : ℝ)^precision)) ∧
      value rounded ≤ base + overhead ∧
      Nonempty (ModelData (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
        rounded (value rounded) base overhead) := by
  intro State d value base degree mass coeffMass loss hprecision ho
  obtain ⟨Y,hy,hmodel,lift,congr,err,valid⟩ :=
    register_trace fw imag himag q t places hs ξ original sample T hT coef res out
      scale radius β γ hp hr good hconj hweight hdisc M hm hx hsize D model
  obtain ⟨rounded,dyadic,herr,hval,hdata⟩ :=
    round_register (t := t) hrepeat family c aux lower tree extn wires hc hc₀ haux₀
      hcard haux hrank budget hC hB hd good places Y hconj hy hmodel
      scale radius β γ hw hw' precision overhead hprecision ho lift valid
  refine ⟨lift,congr,rounded,dyadic,?_,hval,hdata⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ herr)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => err v hv i)

end Q484.ExtensionsFull
