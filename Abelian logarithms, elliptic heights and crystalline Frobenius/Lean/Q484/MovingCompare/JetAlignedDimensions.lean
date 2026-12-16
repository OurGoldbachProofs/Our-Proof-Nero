import Q484.MovingCompare.JetAlignedAt
import Q484.Stopping.JetDimensions
import Q484.Compression.PhysicalBoxDimensions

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
theorem jet_aligned_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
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
    let B₀ := ⌈X m₀^3⌉₊
    let r := k*(B₀*d)
    let m := d^k*B₀^k
    let W₀ := Fin k × β → JetIndex d J
    let Y := JetIndex (fullᶜ).card L × (((P₂ → ZMod N) × W₀) × (Fin r → Fin N))
    ∀ [NeZero N],
    let H := Fintype.card Y
    ∀ {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℂ V]
      {d₀ : ℕ}
      (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
      (D₁ : Matrix (Fin d) (Fin d) ℂ) (hDM : D₁ * shiftBasisMatrix (flattenShift n) period t mark = 1)
      (idx : Fin r ≃ Fin k × β × Fin d)
      (coord : Fin m ≃ ↥full × (Fin k → Letter (Fin n)))
      (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
      (τ : K →+* ℂ) (χ₀ : G → G →* Kˣ) (hχ : Function.Injective χ₀) (δ : ℝ),
    let I := Fin (m*s) × Bool
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let X := Subtype P₀ × ((RetainedBox full m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let W := (P₂ → ZMod N) × ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))
    ∀ (A : Ξ → Matrix X X K), S.index = m₀ →
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let q := fun _ : Fin k × β => fun y : G => (shiftQ (flattenShift n) N y).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D₁) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (gridActive t)) row col U) *
      selectionAlphabet N Finset.univ (u (gridActive t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (gridActive t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal) →
    ∃ (row : ((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) × JetIndex (fullᶜ).card L ≃ Fin H)
      (col : (Fin k → Fin N) × (W × JetIndex (fullᶜ).card L) ≃ Fin H)
      (E₀ : X ≃ Fin H × (↥full → Fin m₀ × Multiplicative S))
      (Uf Vf : I → Matrix (Fin H) (Fin H) ℂ),
    Fintype.card (Fin k → Letter (Fin n)) = d^k ∧
    k * Fintype.card (Fin k → Letter (Fin n)) ≤ jetConstant k d ∧
    full.card = B₀^k ∧ (fullᶜ).card ≤ (1+B₀)^k ∧
    Fintype.card W ≤ m₀^(jetConstant k d * (1+B₀)^k) ∧ 0 < H ∧
    0 < Fintype.card X ∧ Fintype.card X ≤ 2^(auxU k m₀/2) ∧
    Fintype.card X = N^m*H ∧ H*N^m ≤ 2^(auxU k m₀/2) ∧
    PhysicalWordDimensions X Y m N s (auxU k m₀) (gridY m₀) ∧
    (∀ y, Uf y * Vf y = 1) ∧ (∀ y, Vf y * Uf y = 1) ∧
    let orb := orbitEquiv full m₀ L (Multiplicative S)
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
    physicalOutput X I k K m₀ d₀ R δ τ (fun y l => A (y,l)) (ideal (fun rr p =>
      if (coord.toEmbedding p).1 = rr then
        sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) (t mark)
          (coord.toEmbedding p).2 else 0)) := by
  filter_upwards [jet_dimensions scale hk n,
    physical_box_dimensions scale hk Fintype.card_pos (flattenShift n),
    scale.m_top.eventually (eventually_ge_atTop 2)] with i dim pack hm
  intro m₀ β R J N L d G e P₂ full s B₀ r m W₀ Y nz H K V _ _ _ _ d₀ period t mark D₁ hDM idx coord S τ χ hχ δ
  intro I Ξ M h P₀ X W A hi split
  obtain ⟨row,col,hη,hκ,hf,hrest,hW,hH,hx,hX,hcard,hsize⟩ := dim idx S hi
  have hp : 0 < Q484.Scales.X m₀ := by
    have hm' : 1 < m₀ := hm
    exact div_pos (Real.log_pos (by exact_mod_cast hm')) (Real.log_pos (by norm_num))
  letI : Nonempty β := ⟨⟨0, Nat.ceil_pos.mpr (pow_pos hp 3)⟩⟩
  have sizes : PhysicalWordDimensions X Y m N s (auxU k m₀) (gridY m₀) := by
    have eq : d^k * full.card = m := congrArg (d^k * ·) hf
    exact eq ▸ (show PhysicalWordDimensions X Y (d^k * full.card) N s
      (auxU k m₀) (gridY m₀) from pack S hi idx)
  obtain ⟨E₀,Uf,Vf,out⟩ := jet_aligned_at (k := k) (n := n) (m₀ := m₀) (d₀ := d₀)
    period t mark D₁ hDM idx coord S τ χ hχ δ A hx split row col
  exact ⟨row,col,E₀,Uf,Vf,hη,hκ,hf,hrest,hW,hH,hx,hX,hcard.trans (Nat.mul_comm _ _),hsize,sizes,out⟩
end Q484.MovingCompare
#print axioms Q484.MovingCompare.jet_aligned_dimensions
