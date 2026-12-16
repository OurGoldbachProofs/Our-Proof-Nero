import Q484.MovingCompare.OrbitRegisterWindow
import Q484.MovingCompare.OrbitRegister
import Q484.PositiveSection.RegisterPhysicalResult

namespace Q484.MovingCompare
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Filter Q484.Quant
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
set_option Elab.async false
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
set_option pp.maxSteps 200

theorem eventual_orbit_register_stream {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
    ∀ {K K₀ E V F : Type} [Field K] [NumberField K] [Field K₀] [NumberField K₀]
      [Algebra K₀ K] [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K]
      [Fintype (K ≃ₐ[K₀] K)] [AddCommGroup E] [DistribMulAction (K ≃ₐ[K₀] K) E]
      [AddCommGroup V] [Module ℂ V] [Fintype F] [DecidableEq F]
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
    let v := globalLabelValue S coord
    let H₀ := globalDirectionValue M h e coord
    let ρ := (Fintype.card X : ℝ) / R^10
    let rank := coordinateRank H m N s x ρ
    ∀ (row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) × JetIndex (fullᶜ).card L ≃ Fin H)
      (col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H)
      (f : (Fin m → Fin N) ↪ F)
      (A : Matrix (↥full → Fin m₀ × Multiplicative S) F ℂ)
      (D : Matrix F (↥full → Fin m₀ × Multiplicative S) ℂ)
      (hda : D * A = 1)
      (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
        characterJet m₀ (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
      (event : (K ≃ₐ[K₀] K) → Prop) (ii : K₀) (bound : ℝ) (degree b₀ : ℕ)
      [Nonempty (sliceData H m N s)] (dataEquiv : Fin b₀ ≃ sliceData H m N s),
    m = d^k*full.card → m₀ * Fintype.card (Multiplicative S) = N^(d^k) →
    0 < Fintype.card X → Fintype.card X ≤ 2^(u/2) →
    τ (algebraMap K₀ K ii) = Complex.I →
    (∀ i j, ‖A i j‖ ≤ bound) → (∀ i j, ‖D i j‖ ≤ bound) →
    bound ≤ 2^((m₀:ℝ)*R^(d₀-1)) →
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
  filter_upwards [eventual_orbit_register_window scale hk (Fintype.card (Fin 1 × Letter (Fin n)))
    cc exponent hd₀ (by omega) ha] with i win
  intro m₀ aux β R J N L d G e P₂ full s x u prec height budget
  intro K K₀ E V F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r m H nz
  intro label hi ho Q hf period t mark D₁ hDM idx coord S τ ζ side Wmax
  intro I Ξ M h P₀ X W v H₀ ρ rank row col f A D hda hA event ii bound degree b₀ _ dataEquiv
  intro hm hS hx hX hii hA₀ hD₀ hb hs hK hdisc phys localBox
  obtain ⟨χ,hχ,Z,hstage,hdata⟩ := phys
  obtain ⟨words,split⟩ := hdata hX
  let orb := orbitEquiv full m₀ L (Multiplicative S)
  have hphys := split hx orb row col
  let q := fun _ : Fin k × β => fun y : G => (shiftQ (flattenShift n) N y).toAdd
  have hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
  let fr := fun y : I => globalRegister q hq idx
    (uniformPick (activeEmbedding idx (targetGridKey e coord (gridActive y)))) J
  let M₁ := shiftBasisMatrix (flattenShift n) period t mark
  let U := jointMatrix (fun a => simplexSampleU τ.toRingHom χ J M₁ (q a))
  let V₁ := jointMatrix (fun a => simplexSampleD τ.toRingHom χ J D₁ (q a))
  let C := fun y => globalPassiveCore (fr y) row col U
  let B := fun y => (globalPassiveCore (fr y) row col V₁.transpose).transpose
  obtain ⟨huv,hvu⟩ := orbit_register_inverse τ.toRingHom J χ hχ M₁ D₁ q hDM fr row col
  let rows := multiJointRows (RetainedBox full m₀ L) (Fin k × β) G d J
  let E₀ := ((Equiv.refl (Subtype P₀)).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
  refine win (n := m) (J := L) (H := H) (I := X) (κ := Option (β × Fin d)) (Λ := Multiplicative S) (F := F) (K := K) W full col E₀ (targetGridEmbedding e coord) v H₀ (fun _ => globalBothRest M h S)
    (fun y => uniformGridOffset e coord idx (gridActive y) J) f A D hda hA C B huv hvu
    τ Z (fun t l => (t,l)) hX hm hS hx ?_ ?_ event ii bound degree b₀
    dataEquiv hii hA₀ hD₀ hb hs hK hdisc ?_
  · obtain ⟨corr,hcorr,hw⟩ := words exponent he
    refine ⟨corr,?_,?_⟩
    · have liftRank {Y : Type} [Fintype Y] (T : Matrix Y Y K) (x y : ℝ)
          {d₁ d₂ : DecidableEq Y}
          (h : letI : DecidableEq Y := d₁; ((1-T).rank : ℝ)*x ≤ y) :
          letI : DecidableEq Y := d₂
          ((1-T).rank : ℝ)*x ≤ y := by
        obtain rfl := Subsingleton.elim d₁ d₂
        exact h
      exact liftRank corr (R^29) (Fintype.card X*(8*(cc:ℝ))) hcorr
    intro a b x₀ digits hlen
    exact hw x₀ digits hlen
  · exact hphys
  · exact localBox Z hstage

end Q484.MovingCompare
