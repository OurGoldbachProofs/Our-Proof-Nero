import Q484.ExtensionsFull.StandardExclusion
import Q484.ExtensionsFull.ShapeCore
import Q484.ExtensionsFull.ShapeWaves
namespace Q484.ExtensionsFull
open Q484.NodeVary Q484.MovingCompare
open Q484.Upper Q484.Main Q484.Corners Q484.Stopping
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Spectral IsDedekindDomain
set_option maxHeartbeats 24000000

theorem genericExclusion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (j : ℕ) (hj : 2 ≤ j) (z a₀ : ℝ) (ha₀ : 0 < a₀)
    (p : ℕ) [Fact p.Prime] (fieldExp : ℕ) (heightExp E nodeExp repExp localExp : ℝ)
    (hE : 0 ≤ E) (hrepExp : 0 ≤ repExp) {Γ : Type*} (plane : PlanarInput Γ) :
    ∃ power : ℝ, 0 < power ∧ ∀ᶠ i in atTop,
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let x := gridY M
    let tol := (2:ℝ)^(-3*precision a₀ M (deg i)*R^power)
    ∀ (d J₀ k N total ℓ e : ℕ) (β G : Type)
    [NeZero N] [Nonempty β] [Fintype β] [DecidableEq β] [Nonempty (Fin j)] [Group G] [Fintype G] [DecidableEq G]
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (power' widthExp massExp origExp finalExp rankConst η : ℝ) (cc : ℕ),
    let s := total*ℓ
    let J := jetOrder M
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N ℓ)
    let V₀ := A*((waveIndices x).card+1)
    ∀ (a r : ℕ), Fintype.card X ≤ 2^(A/2) → 0 < r → r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total*H →
    let a' := Fintype.card (Fin a)
    let r' := Fintype.card (Fin r)
    let ρ := ⌊(a':ℝ)*r'*H*((A:ℝ)^500)⁻¹⌋₊
    1 ≤ A ∧ j*(3*2^j) ≤ A ∧ 0 < D ∧ ((s:ℝ) + Real.logb 2 D ≤ (A:ℝ)/2) ∧ s ≤ A ∧
    (0 < a' ∧ 0 < r' ∧ 0 < H ∧
      Real.logb 2 ((a':ℝ)*r'*H) ≤ (s:ℝ) + Real.logb 2 D + 1/(A:ℝ)^201 ∧
      7 + 600 * Real.logb 2 A ≤ (s:ℝ) - Real.logb 2 a' - 2 * Real.logb 2 H ∧
      (ρ:ℝ) / ((a':ℝ)*r'*H) ≤ ((A:ℝ)^500)⁻¹) ∧
    StandardOrbit M j d J₀ k N s a r A e β G P₀ R x tol a₀ power' widthExp massExp origExp finalExp rankConst η z (deg i) cc →
    StandardExclusion M j d J₀ k N total ℓ A e β G P₀ R x a₀ power' widthExp massExp origExp finalExp rankConst η (deg i) cc p fieldExp heightExp E nodeExp repExp localExp := by
  obtain ⟨ex,hex,run⟩ := orbitAsymptotic scale (show 0 < j by omega) ha₀ p fieldExp
    heightExp (E+1) nodeExp repExp localExp (by positivity) hrepExp plane
  let power := max ((E+1)+3) ex + 2
  have hp : 0 < power := by unfold power; positivity
  refine ⟨power,hp,?_⟩

  filter_upwards [shapeWaves scale ha₀ j E hE,shapeCore scale ha₀ j E hE,run (3*(10*z)+1),
    orbitOpBound scale ha₀ j E hE] with i waveSize sizeCore finish cost
  intro M R A x tol d J₀ k N total ℓ e β G _ _ _ _ _ _ _ _ P₀ _ _ power' widthExp massExp origExp finalExp rankConst η cc
    s J P₁ W₀ W full X Y H D V₀ a r hx hr hvol hcard a' r' ρ phys
  obtain ⟨hA,hlen,hdim0,hwidth,hsteps,shape,fiber⟩ := phys
  unfold StandardExclusion
  intro s' J' P₁' W₀' W' full' X' Ξ Y' H' K _ _ V _ size places grid reps letter raw w χ ζ Q π models perm corr maskCorr U₀
    lift bad hπ hl hc hb hU hm r₁ U P letters u t amount price localBound δ L encode degree hfield
    hL fw hs Completion _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit weight hw₀ hweight₀
    rank bits heightU M₀ heightT realLetters digitsOf u₀ weights c out input hu hmem hrep hh hrank hcost
    ops original origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx hsep hweight
    gridBound hgrid hinj hsize point ho hi hw₁ hc₀ hm₀ heval mass hmass₁ single common den hcommon
    hden dw dc do₀ di de hpr hpd hmass₀ hgrid₀ hcQ hmQ
  obtain ⟨hcore,hUQ⟩ := sizeCore A s (Fintype.card (Fin a)) H le_rfl hA hsteps
    shape.1 shape.2.2.1 shape.2.2.2.2.1
  obtain ⟨hwQ,hdim,hdim₀⟩ := waveSize A (waveIndices x).card r (Fintype.card X)
    (N^total) H le_rfl hA hr shape.2.2.1 hvol hcard hx
  have hrQ : (rank:ℝ) ≤ price :=
    (Nat.cast_le.mpr (hcost.trans (Nat.div_le_self _ _))).trans hdim
  have hop := cost (Fintype.card X) L degree mass gridBound hlen hdim₀ hmass₁ hmass₀ hgrid₀
  exact finish K V size degree total H N ℓ hfield hL hdim0 hwidth fw places hs Completion embed
    hdense prime hprime compat hn0 hover hnorm hint hunit weight hw₀ hweight₀ X Ξ Y (Fin a) (Fin r)
    rank r₁ bits heightU M₀ heightT M x encode realLetters letters digitsOf u₀ weights c out input
    hu hmem hrep hh hrank hcost origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀
    approx reps hsep hweight grid gridBound hgrid hinj hsize point ho hi hw₁ hc₀ hm₀ heval mass
    hmass₁ single common den hcommon hden dw dc do₀ di de hpr hpd
    ((2:ℝ)^(amount*R^(2*(10*z+1)+1))) hA hwQ hdim hrQ hop hcQ hmQ hlen hUQ hsteps hcore
    (fiber places grid reps letter raw w χ ζ Q π models perm corr maskCorr U₀ lift bad hπ hl hc hb hU hm)
    shape

#print axioms genericExclusion
end Q484.ExtensionsFull
