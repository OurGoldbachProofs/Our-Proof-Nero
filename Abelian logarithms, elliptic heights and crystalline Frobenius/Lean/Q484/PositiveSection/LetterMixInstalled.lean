import Q484.PositiveSection.LetterMixAny
import Q484.PositiveSection.LetterPassiveCard
import Q484.PositiveSection.LetterGridDimensionPower
import Q484.Stopping.SelectedRank
namespace Q484.PositiveSection
open Q484.Main Q484.Readout Q484.Stopping
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.MovingCompare Q484.Scales Filter
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem letterMixInstalled {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a c n d : ℕ) (ha : k+180 ≤ a) :
    ∀ᶠ i in atTop, let r := smoothR (m i)
    let w := (m i:ℝ)*r^(a:ℝ)
    let W := (m i:ℝ)*r^((a+5:ℕ):ℝ)
    let J := jetOrder (m i)
    let J₀ := m i * ⌈r⌉₊^(k+65)
    let α := Fin k
    let β := Fin ⌈X (m i)^3⌉₊
    let σ := (↥((fullSelectionIndices α (β × Fin d))ᶜ)) ⊕ (α → β)
    let N := m i ^ k
    let G := Multiplicative (FullGrid (Fin n) N)
    ∀ [NeZero N] {K Ξ S : Type} [Field K] [NumberField K] {k₂ : ℕ}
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
      let T := RetainedBox full (m i) J
      let X := Subtype P₀ × ((T × (α × β → G)) × (α × β → JetIndex d J₀))
      Fintype.card X ≤ 2^(auxU k (m i)/2) →
      ((1-U).rank:ℝ)*r^31 ≤ Fintype.card (JetIndex d J₀ × G) * (2*(c:ℝ)) →
      (∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun t => Option.elim t 1 Z * U) digits w ((2:ℝ)^w))) →
      let A := letterBlocks P₀ full (m i) J J₀ letter s (fun p => Z (pick p)) v χ ζ Q
      let C := globalBlocks (fun _ : Subtype P₀ => globalShiftJointField T (fun _ : α × β => U))
      ((1-C).rank:ℝ)*r^29 ≤ Fintype.card X * (8*(c:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun f => A f * C) digits W ((2:ℝ)^W)) := by
  filter_upwards [letterMixAny scale hk a c (k*(n^2+n+1)) ha,
    letterPassiveCard scale hk d, target_rows scale hk, scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def zero_lt_one] with i run hc ht hm hr hu
  intro r w W J J₀ α β σ N G _ K Ξ S _ _ k₂ P₀ _ _ full letter s Z U pick v χ ζ Q
    hs hv hv' hχ hζ T X hx hU hw
  have hg : Fintype.card G ≤ (m i)^(k*(n^2+n+1)) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ FullGrid (Fin n) N)]
    rw [Fintype.card_congr (fullGridEquiv (Fin n) N), pow_mul (m i) k]
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_prod]
    apply le_of_eq
    change N ^ _ = N ^ _
    congr 1
    ring
  have hu' : (auxU k (m i):ℝ) ≤ r := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_nonneg (show 0 ≤ smoothR (m i) from zero_le_one.trans hr), one_mul] using hu
  have hR : 1 ≤ r := hr
  have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hrw : r ≤ w := by
    unfold w
    rw [Real.rpow_natCast]
    have h : r ≤ r^a := by simpa using pow_le_pow_right₀ hR (show 1 ≤ a by omega)
    exact h.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hR) _) hm')
  have hx' : (Fintype.card X : ℝ) ≤ (2:ℝ)^w := by
    refine le_trans (show (Fintype.card X:ℝ) ≤ (2:ℝ)^(auxU k (m i)/2) by exact_mod_cast hx) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans (hu'.trans hrw))
  have hd : 1 ≤ Fintype.card (JetIndex d J₀ × G) := by
    have hceil : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)
    have hJ : 0 < J₀ := Nat.mul_pos (show 0 < m i from hm) (pow_pos hceil _)
    exact Fintype.card_pos_iff.mpr ⟨(⟨fun _ => 0, by simpa [jetDegree] using hJ⟩, 1)⟩
  have result := run P₀ full letter s Z U pick v χ ζ Q hs hv hv' hχ hζ hc.1 hc.2 hg hd ht hx' hU hw
  intro A C
  constructor
  · convert result.1 using 1 <;> congr! <;> try apply Subsingleton.elim
  · intro n₀ l x digits hlen
    convert result.2 (n := n₀) (l := l) x digits hlen using 1 <;> congr! <;> try apply Subsingleton.elim

end Q484.PositiveSection
#print axioms Q484.PositiveSection.letterMixInstalled
