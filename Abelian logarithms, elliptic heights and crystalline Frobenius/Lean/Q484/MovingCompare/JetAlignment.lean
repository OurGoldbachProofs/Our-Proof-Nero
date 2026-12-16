import Q484.MovingCompare.OrbitRegisterWindow
import Q484.MovingCompare.OrbitRegister
import Q484.Local.RegisterPhysicalResultJet
import Q484.Stopping.TargetDirectionValue

namespace Q484.MovingCompare
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Filter Q484.Quant
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
set_option Elab.async false
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option pp.maxSteps 200
open Q484.PositiveSection
theorem jet_alignment {k n m₀ d₀ : ℕ} :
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
    ∀ {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℂ V]
      {r m H : ℕ} [NeZero N]
      (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
      (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) period t mark = 1)
      (idx : Fin r ≃ Fin k × β × Fin d)
      (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n)))
      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
      (τ : K →+* ℂ) (χ : G → G →* Kˣ) (hχ : Function.Injective χ) (δ : ℝ),
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X := Subtype P₀ × ((RetainedBox full m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let W := (P₂ → ZMod N) × ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))
    ∀ (row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) × JetIndex (fullᶜ).card L ≃ Fin H)
      (col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H)
      (A : Ξ → Matrix X X K),
    let orb := orbitEquiv full m₀ L (Multiplicative S)
    let q := fun _ : Fin k × β => fun y : G => (shiftQ (flattenShift n) N y).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let fr := fun y : I => globalRegister q hq idx
      (uniformPick (activeEmbedding idx (targetGridKey e coord (gridActive y)))) J
    let U := jointMatrix (fun a => simplexSampleU τ χ J (shiftBasisMatrix (flattenShift n) period t mark) (q a))
    let B := jointMatrix (fun a => simplexSampleD τ χ J D₁ (q a))
    let Uf := fun y => globalPassiveCore (fr y) row col U
    let Vf := fun y => (globalPassiveCore (fr y) row col B.transpose).transpose
    let rows := multiJointRows (RetainedBox full m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype P₀)).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb W) col
    let key := targetGridEmbedding e coord
    let offset := fun p => uniformGridOffset (N := N) e coord idx p J
    let rest := globalBothRest (W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)) M h S
    let ideal := fun (H₀ : ↥full → Fin m → ℂ) (y : I) l =>
      passiveTransport E₀ E₁ (Uf y) *
      selectionAlphabet N Finset.univ
        (coordinatePhase (gridCoefficient full key (globalLabelValue S coord) H₀ rest)
          (offset (gridActive y)) (key (gridActive y)))
        (spectatorAction W (labelAction full m₀ L)) l *
      passiveTransport E₁ E₀ (Vf y)
    physicalOutput X I k K m₀ d₀ R δ τ (fun y l => A (y,l)) (ideal (globalDirectionValue M h e coord)) →
    (∀ y, Uf y * Vf y = 1) ∧ (∀ y, Vf y * Uf y = 1) ∧
    physicalOutput X I k K m₀ d₀ R δ τ (fun y l => A (y,l)) (ideal (fun rr p =>
      if (coord.toEmbedding p).1 = rr then
        sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) (t mark)
          (coord.toEmbedding p).2 else 0)) := by
  intro β R J N L d G e P₂ full s K V _ _ _ _ r m H nz period t mark D₁ hDM idx coord S τ χ hχ δ
  intro I Ξ M h P₀ X W row col A orb q hq fr U B Uf Vf rows E₀ E₁ key offset rest ideal phys
  obtain ⟨huv,hvu⟩ := orbit_register_inverse τ J χ hχ (shiftBasisMatrix (flattenShift n) period t mark)
    D₁ q hDM fr row col
  refine ⟨huv,hvu,?_⟩
  have hd := target_direction_value (flattenShift n) period t mark coord
  exact (congrArg (fun H₀ => physicalOutput X I k K m₀ d₀ R δ τ (fun y l => A (y,l)) (ideal H₀)) hd).mp phys

end Q484.MovingCompare
#print axioms Q484.MovingCompare.jet_alignment
