import Q484.Local.MixIdeal
import Q484.Local.MixComplex
import Q484.Local.MixReceive
import Q484.Local.MixRatesBudget
import Q484.Local.MixMaskReceive
import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.LetterMixWords
import Q484.PositiveSection.LetterMask
import Q484.PositiveSection.LetterMaskBudget
import Q484.PositiveSection.LetterMaskDenBudget
import Q484.PositiveSection.LetterMaskIdeal

namespace Q484.PositiveSection
open Q484.Local Q484.Division Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.MovingCompare Q484.Scales Filter
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem mixRatesBlocks {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a b : ℕ) (ha : k+180 ≤ a) :
    ∀ᶠ i in atTop, let r := smoothR (m i)
    let w := (m i:ℝ)*r^(a:ℝ)
    let W := (m i:ℝ)*r^((a+5:ℕ):ℝ)
    let J := jetOrder (m i)
    let J₀ := m i * ⌈r⌉₊^(k+65)
    ∀ {α β σ K G Ξ S : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
      [Group G] [Fintype G] [DecidableEq G] {d N k₂ : ℕ} [NeZero N]
      {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ K]
      (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K₀)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})]
      (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
      (full : Finset σ) (letter : Ξ → (Fin k₂ → ℤ) ⊕ Finset (Fin k₂))
      (s : Ξ → ℤ) (Z : S → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (pick : Ξ × (α × β) → S)
      (v : ↥(allSelections α (β × Fin d)) → σ → K)
      (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N),
      (∀ l mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1) →
      (∀ i j, ((1 : ℕ) : K) * v i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1) →
      (∀ p, Function.Injective (χ p)) → ζ ^ N = 1 →
      Fintype.card ↥(allSelections α (β × Fin d)) ≤ ⌈r⌉₊^(k+3) →
      Fintype.card σ ≤ ⌈r⌉₊^(k+3) → Fintype.card G ≤ (m i)^b →
      Fintype.card (α × β) ≤ ⌈r⌉₊^2 →
      let T := RetainedBox full (m i) J
      let X := Subtype P₀ × ((T × (α × β → G)) × (α × β → JetIndex d J₀))
      (Fintype.card X : ℝ) ≤ (2:ℝ)^w →
      letterRates p place w (fun t : Option S => Option.elim t 1 Z * U) →
      let A := letterBlocks P₀ full (m i) J J₀ letter s (fun p => Z (pick p)) v χ ζ Q
      let C := globalBlocks (fun _ : Subtype P₀ => globalShiftJointField T (fun _ : α × β => U))
      letterRates p place W (fun f => A f * C) := by
  filter_upwards [(smooth_top.comp scale.m_top).eventually mixRatesBudget, scale.m_top.eventually (letterMaskBudget k a ha),
    scale.m_top.eventually (letterMaskDenBudget k b a ha),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hm hB hD hr
  intro r w W J J₀ α β σ K G Ξ S _ _ _ _ _ _ _ _ _ _ _ d N k₂ _ K₀ _ _ _ p _ place _ _ P₀ _ _ full letter s Z U pick v χ ζ Q
    hs hv hv' hχ hζ hsel hσ hG ht T X hx hw A C
  have hf := (Finset.card_le_univ full).trans hσ
  have ht' : Fintype.card (α × β) ≤ ⌈r⌉₊^(k+3) := ht.trans
    (Nat.pow_le_pow_right (show 0 < ⌈r⌉₊ from Nat.ceil_pos.mpr (by change 1 ≤ r at hr; linarith)) (by omega))
  let q := Fintype.card (α × β → G) * (J + full.card * (m i - 1)).factorial
  have hq : 0 < q ∧ Real.log (q:ℝ) ≤ w * Real.log 2 := by
    unfold q
    rw [Fintype.card_fun]
    exact hD _ _ _ hf ht' (Fintype.card_pos) hG
  have hw₀ : 0 ≤ w := by
    have : 1 ≤ r := hr
    unfold w
    positivity
  have hW : w * r ^ 5 = W := by
    unfold w W
    rw [Real.rpow_natCast, Real.rpow_natCast, pow_add, mul_assoc]
  obtain ⟨hbudget,hlog⟩ := hm w W hw₀ hW _ ht
  let D' := Ideal.span {(q : 𝓞 K)}
  have hcase (f : Ξ) :
      (∃ pick' : α × β → S, A f = globalBlocks
        (fun _ : Subtype P₀ => globalShiftJointField T (fun b => Z (pick' b)))) ∨
      ((∀ i j, IdealClears D' (A f i j)) ∧
       (∀ (ψ : K →+* ℂ) i j, ‖ψ (A f i j)‖ ≤ (2:ℝ)^w)) := by
    cases he : letter f with
    | inl p =>
      exact Or.inl ⟨fun r => pick (f,r), letterBlocks_left P₀ full (m i) J J₀ letter s
        (fun x => Z (pick x)) v χ ζ Q f p he⟩
    | inr mask =>
      obtain ⟨hden,hall⟩ := letterMask P₀ full (m i) J J₀ letter s (fun x => Z (pick x))
        v χ ζ Q f mask he (hs f mask he) hv hv' hχ hζ
      refine Or.inr ⟨hden,fun ψ x y => (hall ψ x y).trans ?_⟩
      have hh := hB _ _ _ _ hsel hσ hf ht
  
      unfold w
      rw [Real.rpow_natCast]
      exact hh
  obtain ⟨hrecv,harch,I,hI,hcost,hclear⟩ := hw
  have hD' : D' ≠ ⊥ := natCast_span_ne_bot hq.1
  refine ⟨?_,?_,D' * I^Fintype.card (α × β),mul_ne_zero hD' (pow_ne_zero _ hI),?_,?_⟩
  · intro v₀ f i j
    refine le_trans (mixReceive (Subtype P₀) T Z U A
      (algebraMap K (receiveField K p place v₀)) hw₀ ?_ hx (hrecv v₀) f i j) hbudget
    exact fun x => (hcase x).imp id fun h i j =>
      mixMaskReceive p place hq.1 (h.1 i j) hq.2 v₀
  · intro ψ f i j
    exact (mixComplex (Subtype P₀) T Z U A hw₀
      (fun x => (hcase x).imp id And.right) hx harch f ψ i j).trans hbudget
  · rw [letterMixDenNorm hD' (pow_ne_zero _ hI), letterTensorDenNorm]
    have hnorm : normalizedLogNorm D' ≤ w * Real.log 2 := by
      unfold D'
      rw [normalizedLogNorm_natCast]
      exact hq.2
    exact (add_le_add hnorm (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))).trans hlog
  · exact mixIdeal (Subtype P₀) T Z U A D' I
      (fun x => (hcase x).imp id And.left) hclear

end Q484.PositiveSection
