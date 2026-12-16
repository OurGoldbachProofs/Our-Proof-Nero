import Q484.ExtensionsFull.Ready
import Q484.TraceFull.RoundActual

namespace Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
variable {F V L : Type} [Field F] [NumberField F] [Fintype L]

theorem round_register {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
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
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset V) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v i τ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, good v i τ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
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
    ∀ lift : V → L → F,
      (∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (good v i),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) →
    ∃ rounded : ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t → ℝ,
      (∀ j, ∃ n : ℤ, rounded j = (n : ℝ) / 2 ^ precision) ∧
      ‖(∑ v ∈ places, ∑ i : L, ∑ τ ∈ Finset.univ.filter (good v i),
        τ (lift v i) • sampleTensorFrob (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
          t (fun ab => Y v i τ ab.1 ab.2)) -
          traceVector (rounded ∘ streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)‖ ≤
        loss + Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
          (2 * coeffMass / (2 : ℝ)^precision) ∧
      value rounded ≤ base + overhead ∧
      Nonempty (ModelData (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)
        rounded (value rounded) base overhead) := by
  intro State d value base degree mass coeffMass loss hprecision ho lift valid
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨D,P,Q,R,A₀,z,hm,hz,hr,he,upper⟩ :=
    register_mask (t := t) hrepeat family c aux lower tree extn wires hc hc₀ haux₀
      hcard haux hrank budget hC hB hd (fun k : T => good k.1.val k.2.1 k.2.2)
      (fun k => Y k.1.val k.2.1 k.2.2)
      (fun k => model k.1.val k.1.property k.2.1 k.2.2)
  let G := imageSystem family.chain d t
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  exact roundPhysicalFinish (H := n) (m := m) (N := N) (s := ℓ) (t := t)
    good places entryRead (fun v i τ ab => Y v i τ ab.1 ab.2) stable
    (fun v _ i τ _ => hy v i τ) digits B scale radius β γ (by linarith [show 0 ≤ 2 / (2:ℝ)^digits by positivity])
    hw hw' (fun b => (G b).value (siteBasis (m*ℓ) d t)) family.scale base
    family.bounds.1 (edgeExpense_nonneg hc₀ haux₀ hend hmono) (fun b => (G b).nonneg _)
    entryMask (.inl false) (.inl true) rfl rfl D P Q R A₀ z hm hz hr he upper
    precision overhead value (fun _ => rfl)
    (fun b j => (G b).value (fun i => Fin j → siteBasis (m*ℓ) d t i))
    (fun b => (G b).power _) (fun b _ _ => (G b).siteSum _ _)
    hprecision (fun b => (G b).siteSum _ _) ho lift valid

end Q484.ExtensionsFull
