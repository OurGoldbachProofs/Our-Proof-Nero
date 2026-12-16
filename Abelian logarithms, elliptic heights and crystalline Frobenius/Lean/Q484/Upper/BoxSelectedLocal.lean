import Q484.Upper.BoxSelectedTower
import Q484.Upper.BoxResolvedLocal
import Q484.Upper.SelectedNodeBudgetLe
namespace Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open Q484.MovingCompare Q484.Quant Q484.Criterion
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 260000
set_option diagnostics true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem boxSelectedLocal {n d : ℕ}
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    {k p b : ℕ} {j q : ℕ → ℕ} (hb : 100*(d^k)*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) p b (d^k) r (j r) (q r))
    (hk : 2 ≤ k) (C z : ℝ) (d₀ : ℕ) (B₁ exponent : ℝ) (hpos : 0 ≤ B₁)
    (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) (he : 3*(10*z)+4 ≤ exponent) :
    ∀ᶠ r in atTop,
      let a := 1/(b:ℝ)
      let τ := 2 * Real.pi * Complex.I
      let F := stageSystem k τ (scaledPeriod period t τ) (t mark) (d^k) (level b (d^k)) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^k
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^(k+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => shiftBasisMatrix h period t mark
      let direction := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)
      let k₃ := k*(⌈X m^3⌉₊*d)
      let n' := d^k*⌈X m^3⌉₊^k
      let s := gridS k m
      let T := Fin (n'*s) × Bool
      let ι := Fin k → Letter (Fin n)
      ∃ (w : ℕ) (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ),
      0 < w ∧ w ≤ d^k ∧ B * A = 1 ∧
      (ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ [NeZero N] [Nonempty β] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra L K] [IsScalarTower ℚ L K]
        (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (FullGrid (Fin n) N)
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let full := collapsedFull P₁ (Fin k → β)
      let W := (P₁ → ZMod N) × (Fin k × β → JetIndex d J₀)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
      ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (φ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[L] K)
        (Sg : AddSubgroup (ι → ZMod N)),
      BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        (targetWord k h) Sg P₀ (orbitEmbedding φ g).toRingHom M direction side ⌈R⌉₊ tol Z Wmax →
      Sg.index = m → ∀ {r₀ : ℕ}, FrequencyBudget Sg (ColumnMap N A).range r₀ →
      D ≤ (Sg ⊔ (ColumnMap N A).range).index →
      ∀ (corr : Matrix X₀ X₀ K), ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X₀*B₁ →
      ∀ {H : ℕ} (idx : ((Fin k₃ → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
        {W₂ : Type} [Fintype W₂] (idx₂ : ((Fin k → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H),
      Fintype.card W * N^k₃ = Fintype.card W₂ * N^k →
      0 < H → H*N^n' ≤ 2^(auxU k m/2) → Fintype.card X₀ = H*N^n' →
      ∀ {b₀ : ℕ}, 0 < b₀ → (Fin b₀ ≃ sliceData H n' N s) →
      ∀ digits : T → ℤ → List Ξ,
      (∀ t z, (digits t z).length ≤ k*(3*2^k)) →
      (∀ t z, ∀ y ∈ digits t z, ∃ l, boundedLetter m l ∧ (t,l) = y) →
      let x := gridY m
      let budget := (m:ℝ)*R^exponent
      let prec := precision a m D
      let height := prec+3*(m:ℝ)^10
      let rank := coordinateRank H n' N s x ((Fintype.card X₀ : ℝ)/R^10)
      ∃ cap : ℕ, ∃ v : OrbitLetters φ g x (fun a => Z a * corr) digits,
        0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
        0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
        v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
        (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
          (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X₀ else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
        LetterVolume (n'*s) b₀ (auxU k m) (Fintype.card v.A) (Fintype.card v.I)
          (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
  have hd : 0 < d := Fin.pos (h.symm (.inl ()))
  have hk₁ : 0 < k := by omega
  have hb₁ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have ha : 0 < 1/(b:ℝ) := by positivity
  have scale := (selected_scales hb₁ hs).1
  filter_upwards [boxSelectedTower h period t mark hb₁ hs hk ha C z d₀ hz hz',
    selectedNodeBudgetLe (pow_pos hd k) hk₁ hb hs,
    boxResolvedLocal scale hd hk B₁ hpos C (10*z) _ exponent (by linarith) ha he] with r run cols loc
  trace "intro a τ"
  intro a τ F P m D N R β J J₀ side Wmax tol M direction k₃ n' s T ι
  trace "obtain ⟨w,A"
  obtain ⟨w,A,B,hw,hwb,hBA,hA,_,hQ,hmap,hprod⟩ := cols
  trace "refine ⟨w,A"
  refine ⟨w,A,B,hw,hwb,hBA,(hmap N).2,?_⟩
  intro nz ne K L _ _ _ _ _ _ P₀ _ _ G P₁ full W X₀ Ξ t₀ Z φ g Sg model hi r₀ hf hd₀
  intro corr hcorr H idx W₂ _ idx₂ heq hH hsize hX₀ b₀ ha' data digits hlen hm
  trace "let enum"
  let enum : Fin (d^k) ≃ ι := Fintype.equivOfCardEq (by
    have hh := Fintype.card_congr (targetWord k h)
    simpa only [ι, Fintype.card_fun, Fintype.card_fin] using hh)
  trace "have res := run"
  have res := run A B hw hwb hBA hA hQ enum (k₃ := k₃) P₀ t₀ Z _ Sg model hi hf
  have liftRank {Y : Type} [Fintype Y] (T : Matrix Y Y K) (xx yy : ℝ)
      {d₁ d₂ : DecidableEq Y}
      (hh : letI : DecidableEq Y := d₁; ((1-T).rank : ℝ)*xx ≤ yy) :
      letI : DecidableEq Y := d₂
      ((1-T).rank : ℝ)*xx ≤ yy := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  trace "refine loc w"
  have part := loc w hw hwb (G := G) (K := K) (F := L) (ι := ι)
    Sg A enum P₀ B hBA φ g Z digits hm res corr (power := 29) (by decide)
  trace "rank"
  have ranked := part (H₀ := H) (liftRank corr (R^29) (Fintype.card X₀*B₁) hcorr)
  trace "first index"
  have idxOne := ranked (W₂ := W₂) idx
  trace "second index"
  have second := idxOne idx₂
  trace "width"
  have sized := second heq hH hsize
  trace "X"
  have numbered := sized hX₀ ha' data hlen
  trace "product"
  have fitted := numbered ((hprod enum).2 _ hd₀)
  trace "final"
  have liftLetters {Y : Type} [Fintype Y] (Z' : Ξ → Matrix Y Y K) (c : Matrix Y Y K)
      {d₁ d₂ : DecidableEq Y}
      (hh : letI : DecidableEq Y := d₁
            let x := gridY m
            let budget := (m:ℝ)*R^exponent
            let prec := precision a m D
            let height := prec+3*(m:ℝ)^10
            let rank := coordinateRank H n' N s x ((Fintype.card Y : ℝ)/R^10)
            ∃ cap : ℕ, ∃ v : OrbitLetters φ g x (fun a => Z' a * c) digits,
              0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
              0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
              v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
              (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
                (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y else 0) +
                ((digits t z).map v.cost).sum ≤ cap) ∧
              LetterVolume (n'*s) b₀ (auxU k m) (Fintype.card v.A) (Fintype.card v.I)
                (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap))) :
      letI : DecidableEq Y := d₂
      let x := gridY m
      let budget := (m:ℝ)*R^exponent
      let prec := precision a m D
      let height := prec+3*(m:ℝ)^10
      let rank := coordinateRank H n' N s x ((Fintype.card Y : ℝ)/R^10)
      ∃ cap : ℕ, ∃ v : OrbitLetters φ g x (fun a => Z' a * c) digits,
        0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
        0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
        v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
        (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
          (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
        LetterVolume (n'*s) b₀ (auxU k m) (Fintype.card v.A) (Fintype.card v.I)
          (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh
  exact liftLetters Z corr fitted
end Q484.Upper
