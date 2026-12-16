import Q484.CompareFull.SingleDen
import Q484.PositiveSection.LetterMask

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

theorem jetDen {k d N : ℕ} [NeZero N] {β G K σ : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Fintype σ] [DecidableEq σ]
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset σ) (J J₀ : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ) {c₀ : ℕ} {b : ℝ}
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b) (hb : 0 ≤ b) :
    let T := J + full.card * (m-1)
    let right := jetRight χ q full J J₀ v ζ P m
    (∀ a i j, IdealClears
      (Ideal.span {((Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial : ℕ) : 𝓞 K)})
      (right a i j)) ∧
    (∀ a (ψ : K →+* ℂ) i j, ‖ψ (right a i j)‖ ≤
      (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) * (Fintype.card σ : ℝ) *
      b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T) := by
  intro T right
  let w := fun (a : UnitSign) i j => (a.val : K) * v i j
  have hw (a : UnitSign) (i j) : (c₀:K) * w a i j ∈ (integralClosure ℤ K).toSubring := by
    unfold w
    rw [mul_left_comm]
    simpa only [zsmul_eq_mul] using (integralClosure ℤ K).toSubring.zsmul_mem (hdv i j) a.val
  have hw' (a : UnitSign) (ψ : K →+* ℂ) (i j) : ‖ψ (w a i j)‖ ≤ b := by
    have ha := a.property
    rcases (show a.val = 1 ∨ a.val = -1 by omega) with h | h <;>
      simpa [w, h] using hall ψ i j
  let μ := fun (a : UnitSign) (x : Subtype P) (_ : RetainedBox full m J) (g : Fin k × β → G) =>
    (ζ ^ a.val) ^ (globalResidue x.val (fun r => q r (g r))).val
  have hμ (a : UnitSign) (x : Subtype P) (y g) : ∃ n : ℕ, n ≠ 0 ∧ μ a x y g ^ n = 1 := by
    refine ⟨N, NeZero.ne N, ?_⟩
    have hz : (ζ ^ a.val) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm a.val, zpow_mul, zpow_natCast, hroot, one_zpow]
    dsimp only [μ]
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  refine globalBlocksDen (fun a (x : Subtype P) =>
    globalJet full m J J₀ (w a) χ (ζ ^ a.val) q x.val) _ (by positivity) ?_ ?_
  · intro a x i j
    exact jetLetterDen full m J J₀ (w a) (multiJetWord pattern) (multiCharacter χ)
      (μ a x) (hμ a x) c₀ (hw a) i j
  · intro a x ψ i j
    exact jetLetterNorm ψ full m J J₀ (w a) (multiJetWord pattern) (multiCharacter χ)
      (μ a x) (hμ a x) (jetCharacter_card (multiCharacter χ) (multiCharacter_injective χ hχ))
      hb (hw' a ψ) (multiJetWord_length pattern) i j

end Q484.CompareFull
