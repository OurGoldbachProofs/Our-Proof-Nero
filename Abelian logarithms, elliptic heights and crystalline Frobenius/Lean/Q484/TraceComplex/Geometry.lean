import Q484.ExtensionsFull.Ready
import Q484.ExtensionsFull.Choose
import Q484.ExtensionsFull.Frob
import Q484.TraceFull.DirectRound
import Q484.TraceFull.RawModel
import Q484.TraceFull.Variable
import Q484.TraceFull.VariableChoose
import Q484.TraceFull.PlanarBase
import Q484.TraceFull.StateSize
import Q484.TraceFull.AsymDims
import Q484.TraceFull.AsymATG

namespace Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
variable {F : Type} [Field F] [NumberField F]

theorem complexGeometry {t digits m n N ℓ U : ℕ} {B : ℝ}
    {Γ : Type*} (plane : PlanarInput Γ) (hU : 40 ≤ U) (hsteps : 0 < m*ℓ)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (htime : (t:ℝ) ≤ 2*(U:ℝ)^100)
    (cap : ℝ) (hC : 1 ≤ cap) (hB : cap + 2 / (2 : ℝ)^digits ≤ B)
    (hd : cap ≤ 2^digits)
    (q : ℕ) (scale radius u a₀ : ℝ)
    (samples : SliceArray n m N ℓ F)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ σ, represented reps σ →
      core (conjEmbedding σ) = core σ ∧ rep (conjEmbedding σ) = rep σ ∧
      copies (conjEmbedding σ) = copies σ ∧ rank (conjEmbedding σ) = rank σ)
    (shape : ∀ σ,
      let A := copies σ
      let I := rep σ
      let H := core σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H ∧
      (rank σ:ℝ) / ((A:ℝ)*I*H) ≤ ((U:ℝ)^500)⁻¹)
    (model : ∀ σ, σ ∈ reps →
      RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ (copies σ)
        (rank σ) cap ((2 : ℝ)^(-scale)) (samples.map σ))
    (htrace : ∀ Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
      (∀ σ, represented reps σ → ∀ a b, ‖σ (samples a b) - Y σ a b‖ ≤ (2:ℝ)^(-scale)) →
      TraceConclusion q t ({⊥} : Finset (Ideal (𝓞 F))) scale radius 0 0 u a₀
        (fun _ (_ : Unit) => represented reps) (stationRead (sliceRead n m N ℓ))
        (fun _ _ σ => sliceVector (Y σ))
        (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t ∘
          streamEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t))
    (hw : (2 : ℝ)^(scale * radius^((0:ℝ) + 0 + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^((0:ℝ) + 0 + 2)) ≤ 2^digits)
    (precision : ℕ) (overhead : ℝ)
    (hprecisionPos : 0 < (precision : ℝ)) (tol Dhalf : ℝ)
    (hatg : ∀ value diam : ℝ, 0 ≤ value → value ≤ 10 * t * (U:ℝ) → 0 ≤ diam → diam ≤ 3 →
      ATGBudget precision q (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t digits
        (1 + t * (2 + 2*(m*ℓ))) (↥({⊥} : Finset (Ideal (𝓞 F))) × Unit × (F →ₐ[ℚ] ℂ))
        value diam diam ((sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2) tol Dhalf overhead) :
    let State := Fin (2^U)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥({⊥} : Finset (Ideal (𝓞 F))) × Unit × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*ℓ) State (State ⊕ State)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    False := by
  intro State degree mass coeffMass loss hprecision htail
  let places : Finset (Ideal (𝓞 F)) := {⊥}
  have hbot : (⊥ : Ideal (𝓞 F)) ∈ places := Finset.mem_singleton_self _
  let good := represented reps
  obtain ⟨allY,hy,hmodel⟩ := chooseVariableModels places (fun _ (_ : Unit) => samples)
    (fun _ _ => reps) (fun _ _ => core) (fun _ _ => rep) (fun _ _ => copies) (fun _ _ => rank)
    (fun _ _ _ => hsep) (fun _ _ _ => hdims)
    (fun _ _ _ σ hσ => rawModel_register hB hd (model σ hσ))
  let Y := allY ⊥ ()
  have trace := htrace Y (fun σ hσ => (hmodel ⊥ hbot () σ hσ).2)
  let Terms := ↥places × Unit × (F →ₐ[ℚ] ℂ)
  letI : Nonempty Terms := ⟨⟨⟨⊥,hbot⟩, (), IsAlgClosed.lift⟩⟩
  let d := Fintype.card (sliceData n m N ℓ)
  let I := fun k : Terms => Fin (rep k.2.2)
  let H := fun k : Terms => Fin (core k.2.2)
  let A := fun k : Terms => copies k.2.2
  let ρ := fun k : Terms => rank k.2.2
  have data (k : Terms) : 0 < A k ∧ 0 < Fintype.card (I k) ∧ 0 < Fintype.card (H k) ∧
      logb 2 ((A k:ℝ)*Fintype.card (I k)*Fintype.card (H k)) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 d + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 (A k) - 2 * logb 2 (Fintype.card (H k)) ∧
      (ρ k:ℝ) / ((A k:ℝ)*Fintype.card (I k)*Fintype.card (H k)) ≤ ((U:ℝ)^500)⁻¹ := by
    simpa only [I,H,Fintype.card_fin] using shape k.2.2
  have dims (k : Terms) := node_dimensions (data k).1 (data k).2.1 (data k).2.2.1
    hdim0 (by omega : 2 ≤ U) hwidth (data k).2.2.2.1 (data k).2.2.2.2.1 (data k).2.2.2.2.2
  have embeddings (k : Terms) := stateEmbeddings (data k).1 (data k).2.1 (data k).2.2.1
    hdim0 hU hwidth (data k).2.2.2.1 (data k).2.2.2.2.2
  choose r c aux hrepeat hc₀ haux₀ hc hdim hgap hcard haux hrank using dims
  letI := plane.inhabitedSystems
  have hu : 40 ≤ (U:ℝ) := by exact_mod_cast hU
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hdim0)
  have hl : 0 ≤ log d / log 2 := div_nonneg (log_nonneg hd₁) (log_pos (by norm_num)).le
  change ((m*ℓ:ℕ):ℝ) + log d / log 2 ≤ (U:ℝ)/2 at hwidth
  have hsU : ((m*ℓ:ℕ):ℝ) ≤ U := by linarith
  have hdU : log d / log 2 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) (m*ℓ)]
  let family := plane.stations hsteps hu hsU
  let G := imageSystem family.chain d t
  let value := stationObjective family d t
  let γ := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
  let base := value (identityPower (m*ℓ) d t) - t * γ / 2
  obtain ⟨hb,_,hexp⟩ := planarBase plane hsteps hu hsU hdim0 hdU htime (γ := γ) rfl
  have cmp := (stationObjective_bounds family d t hdim0 hdU htime
    (family.diagonals_of_whole plane.shared d t) (family.comparison_of_whole plane.comparison hdim0 t)).1
  have hg : 0 ≤ γ := by
    have h1 := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + 4 * (((U:ℝ)^20)⁻¹)^2 by exact le_add_of_nonneg_right (by positivity))
    rw [Real.sqrt_one] at h1
    exact div_nonneg (sub_nonneg.mpr h1) (by norm_num)
  have hv : 0 ≤ value (identityPower (m*ℓ) d t) :=
    le_trans (by positivity) (sub_nonneg.mp hb)
  have budget := hatg _ _ hv (planarValueUpper plane hsteps hu hsU hdim0 hdU t)
    family.bounds.1.le (family.bounds.2.trans (by norm_num))
  obtain ⟨D,P,Q,R,A₀,z,hm,hz,hr,he,upper⟩ :=
    variable_mask (I := I) (H := H) (A := A) (ρ := ρ) (t := t) hrepeat family c aux
      plane.lower plane.tree (family.localExtension_of_supportLaw plane.support)
      (family.wireValues_of_allWires plane.binary) hc hc₀ haux₀ hcard haux hrank cap hC hB hd
      (fun k : Terms => good k.2.2) (fun k => Y k.2.2)
      (fun k hk => (hmodel ⊥ hbot () k.2.2 hk).1)
      (fun k => Classical.choice (embeddings k).1) (fun k => Classical.choice (embeddings k).2)
      base (fun k => hexp _ _ (hdim k) (hgap k))
  refine directRound (H := n) (m := m) (N := N) (s := ℓ) (t := t)
    (fun _ (_ : Unit) => good) places (sliceRead n m N ℓ)
    (fun _ _ σ => sliceVector (Y σ)) (fun _ _ _ => represented_stable reps)
    ?_ digits B scale radius 0 0 (by linarith [show 0 ≤ 2 / (2:ℝ)^digits by positivity]) hw hw'
    (fun b => (G b).value (siteBasis (m*ℓ) d t)) family.scale base
    family.bounds.1 hb (fun b => (G b).nonneg _)
    (unionMask (fun _ : Terms => (entryMask : EntryLabels Unit digits B → Option Bool))) (.inl false) (.inl true) rfl rfl D P Q R A₀ z hm hz hr ?_ upper
    precision overhead value (stationObjective_eq family d t)
    (fun b j => (G b).value (fun i => Fin j → siteBasis (m*ℓ) d t i))
    (fun b => (G b).power _) (fun b _ _ => (G b).siteSum _ _)
    q hdim0 hprecisionPos budget.hq family.scale cmp γ (by unfold base; exact le_of_eq (sub_add_cancel _ _))
    tol Dhalf budget.hD budget.hq' budget.htol budget.hsmall budget.size budget.small budget.budget a₀ u
    hprecision (fun b => (G b).siteSum _ _) budget.ho htail trace
  · intro v hv i σ hσ a b
    rw [sliceRead_apply, sliceRead_apply]
    exact hy ⊥ hbot () σ hσ a b
  · intro k j hk
    rw [sliceRead_apply]
    exact he k j hk

#print axioms complexGeometry
end Q484.TraceComplex
