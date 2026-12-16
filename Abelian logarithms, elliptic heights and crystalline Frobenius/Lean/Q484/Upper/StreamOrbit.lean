import Q484.Upper.StreamBounds
import Q484.Upper.OrbitCharge

namespace Q484.Upper
open Q484.Smooth Q484.Tensor Q484.Compression
open scoped NumberField Classical

set_option maxHeartbeats 2200000

theorem streamOrbit {G Ξ X K T : Type} [Field K] [NumberField K]
    [Fintype X] [DecidableEq X] {m k : ℕ} {ρ δ W : ℝ}
    (window : T → ℤ → Prop)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (Z : Ξ → Matrix X X K) (τ : K →+* ℂ) (ideal : T → ℤ → Matrix X X ℂ)
    (J : Ideal (𝓞 K)) (B : ℝ) (hJ : J ≠ ⊥) (hB : 0 ≤ B)
    (hz : ∀ t l, boundedLetter m l → ∀ i j, IdealClears J (Z (encode t l) i j))
    (hs : ∀ t l, boundedLetter m l → ∀ (σ : K →+* ℂ) i j, ‖σ (Z (encode t l) i j)‖ ≤ B)
    (hnorm : ((k * (3 * 2^k) : ℕ) : ℝ) * normalizedLogNorm J ≤ W * Real.log 2)
    (stream : ∃ digits : T → ℤ → List Ξ, ∃ E : T → ℤ → Matrix X X ℂ,
      (∀ t u, window t u → ((ideal t u - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ,
        digits t u = (digitLetters m d).map (encode t)))
    (hk : 0 < k) (good : G → Prop) (f : G → K →+* ℂ)
    (U : G → Ξ → Matrix X X ℂ) (rankCost cost : G → Ξ → ℕ)
    {B₁ α b : ℝ} (hb : b + α ≤ B₁) (ha : 0 ≤ α)
    (h : ∀ g, good g → ∀ t l, boundedLetter m l →
      let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (f g) = U g a + L + E ∧
        L.rank ≤ rankCost g a ∧ (∀ i j, ‖U g a i j‖ ≤ b) ∧ ∀ i j, ‖E i j‖ ≤ α)
    (bad : Finset G) (hg : ∀ g : ↥bad, good g.val) (gap : ℕ) (r c : ↥bad → ℕ)
    (hcap : ∀ g : ↥bad, ∀ t l, boundedLetter m l →
      rankCost g.val (encode t l) ≤ r g ∧ cost g.val (encode t l) ≤ c g) :
    let n := k * (3 * 2^k)
    let B₀ := ((Fintype.card X : ℝ) * B + 1)^n
    ∃ digits : T → ℤ → List Ξ, ∃ E : T → ℤ → Matrix X X ℂ,
      (∀ t u, window t u → ((ideal t u - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ) ∧
      (∀ t u, window t u → (digits t u).length ≤ n) ∧
      (∀ t u, window t u → ∀ i j, IdealClears (J^n) (((digits t u).map Z).prod i j)) ∧
      (∀ t u, window t u → ∀ (σ : K →+* ℂ) i j, ‖σ (((digits t u).map Z).prod i j)‖ ≤ B₀) ∧
      J^n ≠ ⊥ ∧ 1 ≤ B₀ ∧ normalizedLogNorm (J^n) ≤ W * Real.log 2 ∧
      ∃ L ε : G → Ξ → Matrix X X ℂ,
        (∀ g, good g → ∀ t u, window t u → ∀ a ∈ digits t u,
          (Z a).map (f g) = U g a + L g a + ε g a ∧
          ∀ i j, ‖U g a i j‖ ≤ B₁ ∧ ‖U g a i j + ε g a i j‖ ≤ B₁ ∧ ‖ε g a i j‖ ≤ α) ∧
        ∀ g : ↥bad, ∀ t u, window t u →
          Q484.Tensor.digitCost gap (fun _ : Unit => digits t u) (L g.val) (cost g.val) () ≤
            n * (r g + c g) := by
  intro n B₀
  obtain ⟨digits,E,hE,he,hlen,hden,hall,hJ',hB',hJ₀,hd,hex⟩ :=
    streamBounds window encode Z τ ideal J B hJ hB hz hs hnorm stream
  obtain ⟨L,ε,hsplit,hcost⟩ :=
    orbitLetterCharge hk good f Z U rankCost cost digits encode hd hb ha h bad hg window
      gap r c hex hcap
  refine ⟨digits,E,hE,he,hlen,hden,hall,hJ',hB',hJ₀,L,ε,?_,hcost⟩
  intro g hgood t u _ a ha'
  exact ⟨(hsplit g hgood t u a ha').1,(hsplit g hgood t u a ha').2.1⟩

end Q484.Upper

