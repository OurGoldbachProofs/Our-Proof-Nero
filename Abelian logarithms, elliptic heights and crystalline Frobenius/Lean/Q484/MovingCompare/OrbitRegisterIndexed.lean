import Q484.MovingCompare.OrbitRegisterSample
import Q484.MovingCompare.OrbitRegisterCard
import Q484.MovingCompare.OrbitRegisterSlice
import Q484.Stopping.TargetRegisterDimensions
import Q484.Stopping.TargetRegisterCoord
import Q484.Stopping.TargetRegisterCount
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

theorem eventual_orbit_register_indexed {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
      [NeZero N] [Nonempty β]
      (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
      (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
      (Q : E) (hf : ∀ g : K ≃ₐ[K₀] K, g • (N • Q) = N • Q)
      (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
      (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) period t mark = 1)


      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
      (τ : K →ₐ[ℚ] ℂ) (ζ : K) (side : ℕ) (Wmax : ℝ),
    let r := k*(⌈X m₀^3⌉₊*d)
    let m := d^k*⌈X m₀^3⌉₊^k
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X := Subtype P₀ × ((RetainedBox full m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let W := (P₂ → ZMod N) × ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))


    let ρ := (Fintype.card X : ℝ) / R^10
    ∀ (event : (K ≃ₐ[K₀] K) → Prop) (ii : K₀) (degree : ℕ),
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
    (∀ {H b₀ : ℕ} (t₀ : I)
      (idxUpper : (Fin r → Fin N) × (((P₂ → ZMod N) × (Fin k × β → JetIndex d J)) × JetIndex (fullᶜ).card L) ≃ Fin H)
      (col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H),
      0 < H → H*N^m ≤ 2^(u/2) → Fintype.card X = H*N^m →
      0 < b₀ → (Fin b₀ ≃ sliceData H m N s) →
      let rank := coordinateRank H m N s x ρ
      ∀ Z : Ξ → Matrix X X K,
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
  filter_upwards [eventual_orbit_register_sample (n := n) scale hk hd₀ cc g exponent he ha,
    target_register_dimensions scale hk n, eventual_orbit_register_slice scale hk n,
    scale.m_top.eventually (eventually_ge_atTop 1)] with i win size slices hm₀
  intro m₀ aux β R J N L d G e P₂ full s x u prec height budget
  intro K K₀ E V _ _ _ _ _ _ _ _ _ _ _ _ _ nz ne
  intro label hi ho Q hf period t mark D₁ hDM S τ ζ side Wmax
  intro r m I Ξ M h P₀ X W ρ event ii degree hS sampleS hii hK hdisc phys localBox

  have hpos : 0 < m₀ := hm₀
  have hR : 0 < R := smoothR_pos _
  have hJ : 0 < J := Nat.mul_pos hpos (pow_pos (Nat.ceil_pos.mpr hR) _)
  have hL : 0 < L := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hpos) (pow_pos hR 40))
  let idx : Fin r ≃ Fin k × β × Fin d := (Fintype.equivFinOfCardEq
    (by simp only [r, β, Fintype.card_prod, Fintype.card_fin])).symm
  have hkr : k ≤ r :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (show 0 < ⌈Q484.Scales.X m₀^3⌉₊ from
      by simpa only [β, Fintype.card_fin] using (Fintype.card_pos : 0 < Fintype.card β))
        (show 0 < d from Fintype.card_pos))
  have eq : G ≃ (Fin d → ZMod N) :=
    (shiftQ (flattenShift n) N).toEquiv.trans Multiplicative.ofAdd.symm
  obtain ⟨H,hH,⟨row⟩,⟨col⟩,⟨idxUpper⟩⟩ :=
    orbit_register_card idx hkr eq P₂ (JetIndex (fullᶜ).card L) J hJ (orbit_jet_nonempty _ hL)
  let enum : Fin (d^k) ≃ (Fin k → Letter (Fin n)) := (Fintype.equivFinOfCardEq
    (by simp only [d, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, one_mul])).symm
  have coordData := target_register_coord k n β P₂ (d^k) enum
  simp only [β, Fintype.card_fin] at coordData
  obtain ⟨hm,⟨coord⟩⟩ := coordData
  obtain ⟨hx,hX,card,hbound⟩ := size S row hS hm
  obtain ⟨hs,_,slice⟩ := slices
  obtain ⟨hne,hcard,⟨data⟩⟩ := slice H hH
  letI : Nonempty (sliceData H m N s) := hne
  let t₀ : I := (⟨0,hs⟩,false)
  exact win label hi ho Q hf period t mark D₁ hDM idx coord S τ ζ side Wmax
    row col event ii degree _ data hm hS sampleS hx hX hii hs hK hdisc (phys idx coord)
    (localBox t₀ idxUpper col hH hbound card hcard data)

end Q484.MovingCompare


