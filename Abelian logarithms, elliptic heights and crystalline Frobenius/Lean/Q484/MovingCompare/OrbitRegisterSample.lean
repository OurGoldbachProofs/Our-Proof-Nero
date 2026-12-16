import Q484.MovingCompare.OrbitRegisterStream
import Q484.MovingCompare.OrbitRegisterBasis
import Q484.Stopping.TargetRegisterLabel
namespace Q484.MovingCompare
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Filter Q484.Quant
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem eventual_orbit_register_sample {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k n d₀ : ℕ} (hk : 2 ≤ k) (hd₀ : 2 ≤ d₀) (cc g exponent : ℕ)
    (he : d₀+2+(62*(g+1)+4) ≤ exponent) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
    let aux := deg i
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin k → β)
    let s := gridS k m₀
    let x := gridY m₀
    let u := auxU k m₀
    let prec := precision a m₀ aux
    let height := prec + 3*(m₀:ℝ)^10
    let budget := (m₀:ℝ)*R^((exponent+135:ℕ):ℝ)
    ∀ {K K₀ E V : Type} [Field K] [NumberField K] [Field K₀] [NumberField K₀]
      [Algebra K₀ K] [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K]
      [Fintype (K ≃ₐ[K₀] K)] [AddCommGroup E] [DistribMulAction (K ≃ₐ[K₀] K) E]
      [AddCommGroup V] [Module ℂ V]
      {r m H : ℕ} [NeZero N]
      (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
      (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
      (Q : E) (hf : ∀ g : K ≃ₐ[K₀] K, g • (N • Q) = N • Q)
      (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
      (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) period t mark = 1)
      (idx : Fin r ≃ Fin k × β × Fin d)
      (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n)))
      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
      (τ : K →ₐ[ℚ] ℂ) (ζ : K) (side : ℕ) (Wmax : ℝ),
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X := Subtype P₀ × ((RetainedBox full m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let W := (P₂ → ZMod N) × ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))


    let ρ := (Fintype.card X : ℝ) / R^10
    let rank := coordinateRank H m N s x ρ
    ∀ (row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) × JetIndex (fullᶜ).card L ≃ Fin H)
      (col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H)
      (event : (K ≃ₐ[K₀] K) → Prop) (ii : K₀) (degree b₀ : ℕ)
      [Nonempty (sliceData H m N s)] (dataEquiv : Fin b₀ ≃ sliceData H m N s),
    m = d^k*full.card → S.index = m₀ →
    sampledBounds (sample k (2*Real.pi*Complex.I)
      (scaledPeriod period t (2*Real.pi*Complex.I)) (t mark)) m₀ k N S →
    0 < Fintype.card X → Fintype.card X ≤ 2^(u/2) →
    τ (algebraMap K₀ K ii) = Complex.I →
    0 < m*s → Module.finrank ℚ K ≤ m₀^degree →
    |(NumberField.discr K : ℝ)| ≤ ((m₀ : ℝ)^degree)^(Module.finrank ℚ K) →
    Q484.PositiveSection.registerPhysicalResult (m₀ := m₀) (k := k) label hi ho Q hf period t mark
      d₀ g cc aux (fun _ => D₁) idx coord (fun y : I => gridActive y) S τ.toRingHom ζ side prec Wmax
      (fun σ => (orbitEmbedding τ σ).toRingHom) →
    (∀ Z : Ξ → Matrix X X K,
      (∀ σ : K ≃ₐ[K₀] K,
        let Sg := S.map (globalOrdered label hi ho Q hf k σ).toAddEquiv.toAddMonoidHom
        BoxStageInput (m := m₀) (J := L) (J₀ := J) (G := G) (k := r)
          e Sg P₀ (orbitEmbedding τ σ).toRingHom M h side ⌈R⌉₊ ((2:ℝ)^(-3*prec)) Z Wmax) →
      ∀ corr : Matrix X X K, ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X*(8*(cc:ℝ)) →
      ∀ digits : I → ℤ → List Ξ,
      (∀ t z, (digits t z).length ≤ k*(3*2^k)) →
      (∀ t z, ∀ y ∈ digits t z, ∃ l, boundedLetter m₀ l ∧ (t,l) = y) →
      ∀ j : ↥(badSet event), ∃ cap : ℕ,
      ∃ z : OrbitLetters (m := m) (s := s) τ j.val x (fun y => Z y * corr) digits,
      0 ≤ z.U ∧ z.U ≤ 2^(height/3) ∧ 0 ≤ z.V ∧ z.V ≤ 2^(height/3) ∧
      0 ≤ z.matrixSize ∧ z.matrixSize ≤ 2^budget ∧ z.digitSize ≤ 2^budget ∧
      z.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
      (∀ t y, ((digits t y).map fun l => (z.error l).rank).sum ≤ cap ∧
        (if (digits t y).isEmpty then Fintype.card ((z.H × z.A) × z.I) - Fintype.card X else 0) +
          ((digits t y).map z.cost).sum ≤ cap) ∧
      LetterVolume (m*s) b₀ u (Fintype.card z.A) (Fintype.card z.I)
        (Fintype.card z.H) (rank + (waveIndices x).card * (cap+cap))) →
    Nonempty (OrbitStream event u m₀ degree budget R prec) := by
  filter_upwards [eventual_orbit_register_stream (n := n) scale hk hd₀ cc g exponent he ha,
    eventual_orbit_register_basis scale (by omega : 0 < k) hd₀] with i win basis
  intro m₀ aux β R J N L d G e P₂ full s x u prec height budget
  intro K K₀ E V _ _ _ _ _ _ _ _ _ _ _ _ _ r m H nz
  intro label hi ho Q hf period t mark D₁ hDM idx coord S τ ζ side Wmax
  intro I Ξ M h P₀ X W ρ rank row col event ii degree b₀ _ dataEquiv
  intro hm hS sampleS hx hX hii hs hK hdisc phys localBox
  obtain ⟨f,A,D,hda,hA,hA₀,hD₀⟩ := basis period t mark coord S sampleS
  exact win label hi ho Q hf period t mark D₁ hDM idx coord S τ ζ side Wmax
    row col f A D hda hA event ii _ degree b₀ dataEquiv hm (target_register_label S hS)
    hx hX hii hA₀ hD₀ le_rfl hs hK hdisc phys localBox

end Q484.MovingCompare


