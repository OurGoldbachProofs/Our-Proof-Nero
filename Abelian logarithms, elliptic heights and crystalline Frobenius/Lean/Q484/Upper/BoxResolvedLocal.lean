import Q484.Upper.BoxResolvedBudget
import Q484.Upper.ResolvedCard
import Q484.Upper.ResolvedScales
import Q484.Upper.ResolvedJet
namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open Q484.MovingCompare Q484.Scales Q484.Criterion Q484.Corners Filter
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 360000
set_option diagnostics false
set_option pp.maxSteps 180
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem boxResolvedLocal {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {j d : ℕ} (hd : 0 < d) (hj : 2 ≤ j) (B₁ : ℝ) (hpos : 0 ≤ B₁)
    (C z a₀ exponent : ℝ) (hz : 41 ≤ z) (ha₀ : 0 < a₀) (he₀ : 3*z+4 ≤ exponent) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ d^j →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let f := ⌈X M^3⌉₊^j
    let N := M^j
    let m := d^j*f
    let s := gridS j M
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    let p := precision a₀ M (deg i)
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {G ι : Type} [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
    [NeZero N]
    (Sg : AddSubgroup (ι → ZMod N))
    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (B' : Matrix (Fin n₀) ι ℤ) (hBA : B' * A' = 1),
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin (m*s) × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let v := fun t y => A' (enum y) t
    ∀     (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ (t,l) = a)
    (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ (orbitEmbedding τ g).toRingHom ((2:ℝ)^(-3*p)) Z A' enum (deg i) a₀ C z R)
    (corr : Matrix X X K) {power : ℕ} (hpower : 3 ≤ power)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {H₀ : ℕ} (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    {W₂ : Type} [Fintype W₂] (idx₂ : ((Fin j → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    (heq : Fintype.card W * N^k = Fintype.card W₂ * N^j)
    (hH : 0 < H₀) (hsize : H₀*N^m ≤ 2^(A/2)) (hX₀ : Fintype.card X = H₀*N^m)
    {a : ℕ} (ha' : 0 < a) (data : Fin a ≃ sliceData H₀ m N s)
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)),
    (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
    let budget := (M:ℝ)*R^exponent
    let height := p + 3*(M:ℝ)^10
    let stage := A
    let rank := coordinateRank H₀ m N s x ((Fintype.card X : ℝ)/R^10)
    ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*p) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (m*s) a stage (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by


  let c₀ := j*(Fintype.card (Fin d)+1)^j + (2*d)*j + j*j*Fintype.card (Fin d)
  filter_upwards [boxResolvedBudget scale hd hj c₀ B₁ hpos C 1 z (by linarith),
    resolvedScales (d := d) scale hj ha₀ C hz exponent,
    resolvedJet (c := c₀) (d := d) scale hj le_rfl] with i run sizes jets
  intro n₀ hn hdim₀ M R A f N m s x J b β k J₀ p K F _ _ _ _ _ _ G ι _ _ _ _ _ _ Sg A' enum P₀ _ _ B' hBA
  intro d₀ P₁ W₀ W full X Ξ v τ g Z digits ha res
  intro corr power hpower hcorr H₀ idx W₂ _ idx₂ heq hH hsize hX₀ a ha' data hlen hprod
  let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
  have hcinfo := resolvedCard (N := N) (n₀ := n₀) (b := b) Sg A' enum B' hBA
  have hcard := hcinfo.1
  have hc := hcinfo.2.1
  have hnz := hcinfo.2.2
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero (Sg ⊔ (ColumnMap N A').range).index_ne_zero_of_finite
  have hnum :=
    sizes (D := D) (X := X) n₀ hdim₀ hc (hX₀.trans_le hsize)
  have hM := hnum.1
  have hf := hnum.2.1
  have hX := hnum.2.2.1
  have hp := hnum.2.2.2.1
  have hR := hnum.2.2.2.2.1
  have hk := hnum.2.2.2.2.2.1
  have hA := hnum.2.2.2.2.2.2.1
  have hfu := hnum.2.2.2.2.2.2.2.1
  have hdim := hnum.2.2.2.2.2.2.2.2.1
  have hD := hnum.2.2.2.2.2.2.2.2.2.1
  have hW := hnum.2.2.2.2.2.2.2.2.2.2.1
  have hκ := hnum.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hnum.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN' := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf' := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk' := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJ := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlink : Fintype.card W * N^(j*(⌈Q484.Scales.X M^3⌉₊ * Fintype.card (Fin d))) =
      Fintype.card W₂ * N^j := (congrArg (fun t : ℕ => Fintype.card W * N^(j*(⌈Q484.Scales.X M^3⌉₊ * t))) (Fintype.card_fin d)).trans heq
  have hjet := jets (W₂ := W₂) hlink
  have hfull := hjet.1
  have hrest := hjet.2.1
  have hw₂ := hjet.2.2
  rw [hfull] at hrest hw₂
  have hx : 0 < Fintype.card X := lt_of_lt_of_eq (Nat.mul_pos hH (pow_pos (NeZero.pos N) m)) hX₀.symm
  have liftRank {Y : Type} [Fintype Y] (T : Matrix Y Y K) (xx yy : ℝ)
      {d₁ d₂ : DecidableEq Y}
      (hh : letI : DecidableEq Y := d₁; ((1-T).rank : ℝ)*xx ≤ yy) :
      letI : DecidableEq Y := d₂
      ((1-T).rank : ℝ)*xx ≤ yy := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  refine run n₀ hn hdim₀ (β := β) (G := G) (K := K) (F := F) (ι := ι) (H₀ := H₀) (W₂ := W₂) (a := a) (power := power) (k := k) (J₀ := J₀)
    (exponent := exponent) (precision := p) Sg A' enum P₀ a₀ hd₀ τ g Z digits ha hM hf hx hX
    he₀ hp res corr hpower hR ?_ idx idx₂ hfull ?_ hw₂ hcard hH hsize hX₀ ha' data hlen
    hk hA hfu hdim hnz ha₀.le hprod hD hW hκ hB hN' hf' hg hk' hJ
  · exact liftRank corr (R^power) (Fintype.card X*B₁) hcorr
  · have liftComplement {T : Type} [Fintype T] (f : Finset T) (b : ℕ)
        {d₁ d₂ : DecidableEq T}
        (h : letI : DecidableEq T := d₁; (fᶜ).card ≤ b) :
        letI : DecidableEq T := d₂
        (fᶜ).card ≤ b := by
      obtain rfl := Subsingleton.elim d₁ d₂
      exact h
    exact liftComplement full _ hrest
end Q484.Upper








