import Q484.MovingCompare.OrbitRegisterIndexed
import Q484.Upper.BoxSelectedLocal
import Q484.Upper.RegisterWidth
namespace Q484.Upper
open Q484.MovingCompare Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Filter Q484.Quant
open Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem boxSelectedStream {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    {k p b : ℕ} {j q : ℕ → ℕ} (hb : 100*(Fintype.card (Fin 1 × Letter (Fin n)))^k*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) p b
      ((Fintype.card (Fin 1 × Letter (Fin n)))^k) r (j r) (q r))
    (hk : 2 ≤ k) (C z : ℝ) (d₀ cc g exponent : ℕ) (hd₀ : 2 ≤ d₀)
    (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z)
    (he : 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ)) (he' : d₀+2+(62*(g+1)+4) ≤ exponent) :
    ∀ᶠ i in atTop,
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let a := 1/(b:ℝ)
    let τ₀ := 2 * Real.pi * Complex.I
    let F := stageSystem k τ₀ (scaledPeriod period t τ₀) (t mark) (d^k) (level b (d^k)) (cutoff b) i (j i)
    let pool := primeWindowSet (window b i (j i))
    let m₀ := sampledIndex F pool (q i)
    let aux := degree b i (j i)
    let side := ⌊(m₀:ℝ)*(aux:ℝ)^(2*a)*smoothR m₀^C⌋₊
    let Wmax := (2:ℝ)^((m₀:ℝ)*(smoothR m₀)^((d₀+10:ℕ):ℝ))
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let N := m₀^k
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → β)
    let s := gridS k m₀
    let u := auxU k m₀
    let prec := precision a m₀ aux
    let budget := (m₀:ℝ)*R^((exponent+135:ℕ):ℝ)
    ∀ {K K₀ E : Type} [Field K] [NumberField K] [Field K₀] [NumberField K₀]
      [Algebra K₀ K] [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K]
      [Fintype (K ≃ₐ[K₀] K)] [AddCommGroup E] [DistribMulAction (K ≃ₐ[K₀] K) E]
      [NeZero N] [Nonempty β]
      (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
      (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
      (Q : E) (hf : ∀ g : K ≃ₐ[K₀] K, g • (N • Q) = N • Q)


      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
      (τ : K →ₐ[ℚ] ℂ) (ζ : K),
    let D₁ := (shiftBasisMatrix (flattenShift n) period t mark)⁻¹
    let r := k*(⌈X m₀^3⌉₊*d)
    let m := d^k*⌈X m₀^3⌉₊^k
    let I := Fin (m*s) × Bool


    let event := fun σ : K ≃ₐ[K₀] K => FrequencyBudget
      (S.map (globalOrdered label hi ho Q hf k σ).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral N)) aux
    ∀ (ii : K₀) (degree : ℕ),
    S.index = m₀ →
    sampledBounds (sample k (2*Real.pi*Complex.I)
      (scaledPeriod period t (2*Real.pi*Complex.I)) (t mark)) m₀ k N S →

    τ (algebraMap K₀ K ii) = Complex.I →
    Module.finrank ℚ K ≤ m₀^degree →
    |(NumberField.discr K : ℝ)| ≤ ((m₀ : ℝ)^degree)^(Module.finrank ℚ K) →
    (∀ (idx : Fin r ≃ Fin k × β × Fin d) (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n))),
    Q484.PositiveSection.registerPhysicalResult (m₀ := m₀) (k := k) label hi ho Q hf period t mark
      d₀ g cc aux (fun _ => D₁) idx coord (fun y : I => gridActive y) S τ.toRingHom ζ side prec Wmax
      (fun σ => (orbitEmbedding τ σ).toRingHom)) →

    Nonempty (OrbitStream event u m₀ degree budget R prec) := by
  have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := Fintype.card_pos
  have hk' : 0 < k := by omega
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have scale := (selected_scales hb' hs).1
  filter_upwards [boxSelectedLocal (flattenShift n) period t mark hb hs hk C z d₀
    (8*(cc:ℝ)) ((exponent+135:ℕ):ℝ) (by positivity) hz hz' he,
    eventual_orbit_register_indexed (n := n) scale hk hd₀ cc g exponent he'
      (by positivity : 0 < 1/(b:ℝ))] with i loc run
  trace "intro d a"
  intro d a τ₀ F pool m₀ aux side Wmax β R N P₂ full s u prec budget
  intro K K₀ E _ _ _ _ _ _ _ _ _ _ _ nz ne label hi ho Q hf S τ ζ D₁
  intro r m I event ii degree hS sampleS hii hK hdisc phys
  trace "obtain ⟨w,A"
  obtain ⟨w,A,B,hw,hwb,hBA,hmap,localBox⟩ := loc
  trace "refine run label"
  refine run label hi ho Q hf period t mark D₁
    (Matrix.nonsing_inv_mul _ (shiftBasisMatrix_unit (flattenShift n) period t mark))
    S τ ζ side Wmax event ii degree hS sampleS hii hK hdisc phys ?_
  trace "intro H b₀"
  intro H b₀ t₀ idxUpper col hH hsize hX₀ hb₀ data rank Z model corr hcorr digits hlen hm σ
  let Sg := S.map (globalOrdered label hi ho Q hf k σ.val).toAddEquiv.toAddMonoidHom
  trace "have hi'"
  have hi' : Sg.index = m₀ :=
    (S.index_map_equiv (globalOrdered label hi ho Q hf k σ.val).toAddEquiv).trans hS
  trace "have hf'"
  have hf' : FrequencyBudget Sg (ColumnMap N A).range aux := by
    rw [hmap]
    exact (Finset.mem_filter.mp σ.property).2.2
  let P₀ := allowedLabels β (↑(S.map (targetEquiv N (targetWord k (flattenShift n))).toAddMonoidHom) :
    Set ((Fin k → Fin d) → ZMod N))
  trace "exact localBox"
  have liftRank {Y : Type} [Fintype Y] (T : Matrix Y Y K) (xx yy : ℝ)
      {d₁ d₂ : DecidableEq Y}
      (hh : letI : DecidableEq Y := d₁; ((1-T).rank : ℝ)*xx ≤ yy) :
      letI : DecidableEq Y := d₂
      ((1-T).rank : ℝ)*xx ≤ yy := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  have tile := localBox (K := K) (L := K₀) P₀ t₀ Z τ σ.val Sg (model σ.val) hi' hf' hf'.1 corr
    (liftRank corr (R^29) _ hcorr) idxUpper col
    (registerWidth idxUpper col hH) hH hsize hX₀ hb₀ data digits hlen hm
  trace "tile"
  have liftLetters {Y Ξ : Type} [Fintype Y] (Z' : Ξ → Matrix Y Y K) (c : Matrix Y Y K) (ds : Fin (m*s) × Bool → ℤ → List Ξ)
      {d₁ d₂ : DecidableEq Y}
      (hh : letI : DecidableEq Y := d₁
            let x := gridY m₀
            let budget := (m₀:ℝ)*R^((exponent+135:ℕ):ℝ)
            let prec := precision a m₀ aux
            let height := prec+3*(m₀:ℝ)^10
            let rank := coordinateRank H m N s x ((Fintype.card Y : ℝ)/R^10)
            ∃ cap : ℕ, ∃ v : OrbitLetters τ σ.val x (fun a => Z' a * c) ds,
              0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
              0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
              v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
              (∀ t z, ((ds t z).map fun a => (v.error a).rank).sum ≤ cap ∧
                (if (ds t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y else 0) +
                ((ds t z).map v.cost).sum ≤ cap) ∧
              LetterVolume (m*s) b₀ (auxU k m₀) (Fintype.card v.A) (Fintype.card v.I)
                (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap))) :
      letI : DecidableEq Y := d₂
      let x := gridY m₀
      let budget := (m₀:ℝ)*R^((exponent+135:ℕ):ℝ)
      let prec := precision a m₀ aux
      let height := prec+3*(m₀:ℝ)^10
      let rank := coordinateRank H m N s x ((Fintype.card Y : ℝ)/R^10)
      ∃ cap : ℕ, ∃ v : OrbitLetters τ σ.val x (fun a => Z' a * c) ds,
        0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
        0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
        v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
        (∀ t z, ((ds t z).map fun a => (v.error a).rank).sum ≤ cap ∧
          (if (ds t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y else 0) +
          ((ds t z).map v.cost).sum ≤ cap) ∧
        LetterVolume (m*s) b₀ (auxU k m₀) (Fintype.card v.A) (Fintype.card v.I)
          (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  exact liftLetters Z corr digits tile
end Q484.Upper


