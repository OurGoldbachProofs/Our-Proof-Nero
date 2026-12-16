import Q484.Upper.BoxResolvedOrbit
import Q484.MovingCompare.OrbitVariableBudget
import Q484.Upper.BoxResolution
namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open Q484.MovingCompare Q484.Scales Q484.Criterion Q484.Corners Filter
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem boxResolvedBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {j d : ℕ} (hd : 0 < d) (hj : 2 ≤ j) (c₀ : ℕ) (B₁ : ℝ) (hpos : 0 ≤ B₁)
    (C c z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ d^j →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let f := ⌈X M^3⌉₊^j
    let rest := (1+⌈X M^3⌉₊)^j-f
    let N := M^j
    let m := d^j*f
    let s := gridS j M
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {β G ι : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
    {k J₀ : ℕ} [NeZero N]
    (Sg : AddSubgroup (ι → ZMod N))
    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (a₀ : ℝ),
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
    let κ := ↥(allSelections (Fin j) (β × Fin d))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin (m*s) × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let v := fun t y => A' (enum y) t
    let q := sideMultiplier (fun j => ‖v j‖) (deg i) (2*a₀*j) (1/2)
    ∀ (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ (t,l) = a)
    {exponent precision : ℝ}
    (hM : 4 ≤ M) (hf : full.card ≤ M)
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(M^4))
    (he₀ : 3*z+4 ≤ exponent)
    (hp : 16*((M:ℝ)*R^exponent) ≤ precision)
    (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ (orbitEmbedding τ g).toRingHom ((2:ℝ)^(-3*precision)) Z A' enum (deg i) a₀ C z R)
    (corr : Matrix X X K) {power : ℕ} (hpower : 3 ≤ power)
    (hR : 4 ≤ R)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {H₀ : ℕ} (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    {W₂ : Type} [Fintype W₂] (idx₂ : ((Fin j → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    (hfull : full.card = f) (hrest : (fullᶜ).card ≤ c₀*rest)
    (hw₂ : Fintype.card W₂ ≤ M^(c₀*rest))
    (hcard : Nat.card D * (d₀*N^n₀) = N^b)
    (hH : 0 < H₀) (hsize : H₀*N^m ≤ 2^(A/2)) (hX₀ : Fintype.card X = H₀*N^m)
    {a : ℕ} (ha' : 0 < a) (data : Fin a ≃ sliceData H₀ m N s)
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)),
    (Fintype.card κ : ℝ) ≤ R^c →
    2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
    (∀ t, v t ≠ 0) → 0 ≤ a₀ →
    (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
    (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * R ^ z) →
    (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (∀ U : Fin j → ℕ, (∀ t, (U t : ℝ) ≤ (M : ℝ) * (deg i : ℝ)^(2*a₀) * R^C) →
      ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z)) →
    (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (full.card : ℝ) ≤ (M : ℝ) * R ^ z →
    ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (k : ℝ) ≤ R ^ z →
    (J : ℝ) ≤ (M : ℝ) * R ^ z →
    let budget := (M:ℝ)*R^exponent
    let height := precision + 3*(M:ℝ)^10
    let stage := A
    let rank := coordinateRank H₀ m N s x ((Fintype.card X : ℝ)/R^10)
    ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*precision) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (m*s) a stage (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by

  filter_upwards [boxResolvedOrbit scale j (d^j) C c z hz,
    eventual_orbit_capacity_budget scale hd hj (η := 1/2) (by norm_num) (by norm_num)
      c₀ B₁ hpos] with i run capacity
  intro n₀ hn hdim₀ M R A f rest N m s x J b K F _ _ _ _ _ _ β G ι _ _ _ _ _ _ _ k J₀ _ Sg A' enum P₀ _ _ a₀
  intro d₀ D κ P₁ W₀ W full X Ξ v hd₀ τ g Z digits ha exponent precision hM hf hx hX he₀ hp res
  intro corr power hpower hR hcorr H₀ idx W₂ _ idx₂ hfull hrest hw₂ hcard hH hsize hX₀ a ha' data hlen
  intro hk hA hfu hdim hnz ha₀ hprod hD hW hκ hB hN' hf' hg hk' hJ

  obtain ⟨cap,hword,hvol⟩ := capacity (a := a₀) (c := Nat.card D) (idx := d₀) idx₂ v hn hdim₀ hnz ha₀ hd₀ hcard hH hsize
    hrest hw₂ ha' data hprod
  refine ⟨cap, ?_⟩
  refine run n₀ hn hdim₀ (m := m) (s := s) (k := k) (J := J) (J₀ := J₀)
    (β := β) (G := G) (a := a) (stage := A) (rank := coordinateRank H₀ m N s x
      ((Fintype.card X : ℝ)/R^10)) (cap := cap) (exponent := exponent) (precision := precision)
    Sg A' enum P₀ a₀ hd₀ τ g x Z digits ha hM hf hx hX he₀ hp res corr hpower hR hpos hcorr idx hlen
    rfl hk hA hfu hdim hnz (by positivity) hprod hD hW hκ hB hN' hf' hg hk' hJ ?_ ?_
  · skip
    rw [hX₀, hfull]
    exact hword
  · skip
    rw [hX₀, hfull]
    exact hvol
end Q484.Upper


