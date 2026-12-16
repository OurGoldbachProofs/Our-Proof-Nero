import Q484.PositiveSection.MovingWordScale
import Q484.PositiveSection.MovingPaperSize
import Q484.PositiveSection.MovingPaperCard
import Q484.PositiveSection.MovingPaperBox
import Q484.PositiveSection.MovingPaperFull
import Q484.PositiveSection.MovingTarget

namespace Q484.PositiveSection
open Q484.General Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open NumberField Q484.Local MvPolynomial Q484.Scales Q484.Criterion Q484.Readout
open Q484.Main Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

theorem movingPaperWord {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {n d : ℕ} (k : ℕ) (dirs : Finset (Fin n → ℤ)) (f : MvPolynomial (Fin n) ℚ)
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (a₀ p : ℝ) (ha₀ : 0 ≤ a₀) (hp : 50 ≤ p) :
    ∀ᶠ i in atTop,
    let M := seq i
    let R := smoothR M
    let S := precision a₀ M (deg i)
    let N := M^k
    let β := Fin ⌈Q484.Scales.X M^3⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := jetOrder M
    let J₀ := M * ⌈R⌉₊^(k+65)
    let len := k*(3*2^k)
    ∀ {K G Ξ : Type} [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
      [Nonempty (Fin k)] [Nonempty β] [NeZero N] {l : ℕ}
      (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin k × β → G)) ×
      (Fin k × β → JetIndex d J₀))
    ∀ (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(auxU k M / 2))
      (u : Fin n → ℤ), u ∈ dirs →
    let w := movingDirection β (jetCoefficients K k u f ∘ targetWord k h)
    ∀ (places : Finset (Ideal (𝓞 K)))
      (letter : Ξ → (Fin l → ℤ) ⊕ Finset (Fin l)) (s : Ξ → ℤ)
      (χ : Fin k × β → G → G →* Kˣ) (ζ : K) (Q : Fin k × β → G → Fin d → ZMod N)
      (U : Ideal (𝓞 K) → Ξ × (Fin k × β) →
        Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) K))
      (a : InfinitePlace K → ℝ)
      (hd : ∀ v ∈ places, ∀ r i j, ((U v r i j).totalDegree:ℝ) ≤ S*R^p)
      (hA : ∀ τ : InfinitePlace K, ∀ v ∈ places, ∀ r i j e,
        ‖τ.embedding ((U v r i j).coeff e)‖ ≤ a τ)
      (hmax : ∀ τ, a τ ≤ Real.exp (S*R^p))
      (henv : jointEnvelope (fun z => ∃ v : ↥places, ∃ r i j e, (U v.val r i j).coeff e = z) (S*R^p))
      (hs : ∀ r, s r = 1 ∨ s r = -1)
      (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1)
      (corr : Matrix X X K) (E : Ideal (𝓞 K)) (hE : E ≠ ⊥)
      (he : normalizedLogNorm E ≤ S*R^p)
      (hclear : ∀ i j, IdealClears E (corr i j))
      (hbound : ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ Real.exp (S*R^p)),
    let terms := fun v => movingMaskPolynomial P₀ full M J J₀ letter
      (movingBlocks P₀ full M J J₀ s w χ ζ Q) corr (U v)
    let height := S*R^(18*p)
    jointEnvelope (fun z => ∃ v : ↥places, ∃ L : List Ξ, L.length ≤ len ∧
      ∃ i j e, ((L.map (terms v.val)).prod i j).coeff e = z) height ∧
    ∀ v ∈ places, ∀ L : List Ξ, L.length ≤ len → ∀ i j,
      let q := (L.map (terms v)).prod i j
      q.totalDegree ≤ ⌊height⌋₊ ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ q.support, ‖τ (q.coeff e)‖ ≤
        (2:ℝ) ^ height := by
  obtain ⟨c,hc,b,hb,run⟩ := movingTarget k dirs f
  let D := dirs.sup (fun u => jetStationDegree k u f)
  have top := smooth_top.comp scale.m_top
  have hp₁ : 1 ≤ p := by linarith
  filter_upwards [movingPaperSize scale a₀ p ha₀ hp₁ k,
    movingPaperCard scale k d p (by linarith), movingPaperBox scale a₀ p ha₀ hp₁ k,
    movingPaperFull scale k d a₀ p ha₀ hp, top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop (D:ℝ)), top.eventually (eventually_ge_atTop (c:ℝ)),
    top.eventually (eventually_ge_atTop b), top.eventually (eventually_ge_atTop (n:ℝ)),
    top.eventually (eventually_ge_atTop ((k*(3*2^k):ℕ):ℝ))]
    with i hsize hcard hbox hfull hr hD hc' hb' hn hlen
  intro M R S N β P₁ full J J₀ len K G Ξ _ _ _ _ _ _ _ _ l P₀ _ _ X hx hx₀ u hu w
    places letter s χ ζ Q U a hd hA hmax henv hs hχ hζ corr E hE he hclear hbound terms height
  obtain ⟨hS,hR,hlog,hj⟩ := hsize
  obtain ⟨hy,ha⟩ := hcard
  obtain ⟨hσ,ht⟩ := hfull
  have hr₁ : 1 ≤ R := hr
  have hsmall : R ≤ R^p := by simpa using Real.rpow_le_rpow_of_exponent_le hr₁ hp₁
  have hlarge : R ≤ Real.exp (R^p) := hsmall.trans (by linarith [Real.add_one_le_exp (R^p)])
  have hpos : 0 ≤ S := zero_le_one.trans hS
  have h45 : R^45 ≤ R^p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by push_cast; linarith)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left h45 hpos)
  have huD : (jetStationDegree k u f:ℝ) ≤ R := (Nat.cast_le.mpr
    (show jetStationDegree k u f ≤ D from Finset.le_sup (f := fun u => jetStationDegree k u f) hu)).trans hD
  have hdeg : (J + full.card * (M-1))*jetStationDegree k u f ≤ ⌊S*R^p⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    refine (mul_le_mul ht huD (Nat.cast_nonneg _) (mul_nonneg hpos (by positivity))).trans ?_
    change S * R^45 * R ≤ S * R^p
    rw [mul_assoc, ← pow_succ, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁
      (by push_cast; linarith)) hpos
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hx
  have hg : Fintype.card (Fin k × β → G) ≤ Fintype.card X :=
    Fintype.card_le_of_injective (fun g => (x.1, (x.2.1.1,g), x.2.2) : (Fin k × β → G) → X)
      (fun _ _ eq => congrArg (fun y : X => y.2.1.2) eq)
  obtain ⟨hg',hx'⟩ := hbox _ _ hg hx₀
  obtain ⟨hden,hdw,hall⟩ := run K u hu β h
  have hheight : S*(R^p)^18 = height := by
    unfold height
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hr₁), mul_comm p]
    norm_num
  obtain ⟨hdegree,hh,hfam⟩ := movingWordScale P₀ full M J J₀ letter s w χ ζ Q
    (fun v : ↥places => U v.val) len ⌊S*R^p⌋₊
    (fun v r i j => Nat.le_floor (hd v.val v.property r i j)) a
    (fun τ v => hA τ v.val v.property) hmax henv hs c (jetStationDegree k u f) b hc
    (zero_le_one.trans hb) hden hdw hall hχ hζ hdeg corr E hE (Real.exp (S*R^p))
    hclear hbound S (R^p) hS hR hlog hg' (le_trans hc' hlarge) ht' (huD.trans hsmall)
    (by rw [Fintype.card_fin]; exact le_trans hn hsmall) ha hσ hb (le_trans hb' hlarge) hj hy hx'
    le_rfl le_rfl le_rfl he (Nat.floor_le (mul_nonneg hpos (Real.rpow_nonneg (zero_le_one.trans hr₁) _)))
    (le_trans hlen hsmall)
  rw [hheight] at hdegree hh hfam
  refine ⟨hh,fun v hv L hL i j => ?_⟩
  obtain ⟨hd',hm⟩ := hfam ⟨v,hv⟩ L hL i j
  exact ⟨hd'.trans (Nat.le_floor hdegree),hm⟩

#print axioms movingPaperWord
end Q484.PositiveSection


