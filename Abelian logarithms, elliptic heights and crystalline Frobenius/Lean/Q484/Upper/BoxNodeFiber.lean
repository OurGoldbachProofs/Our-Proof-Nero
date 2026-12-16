import Q484.General.ResolvedPadding
import Q484.Upper.RegisterBox
import Q484.Upper.GlobalFiber

namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem boxNodeFiber {K Ξ X σ κ W : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J d₀ N s n₀ c₀ dim total : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X (Fin c₀) κ W k₃ m J d₀ N full q)
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {U r₁ r : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (hb : u.bound ≤ bound) (hM : ∀ j a i l, ‖u.M j a i l‖ ≤ B₁)
    (R T : ℝ) (hR : 0 < R)
    (hfactor : c₀*(d₀*N^n₀) = N^dim) (hsel : total = dim*full.card)
    (hU : 2 ≤ U) (hn : k*(3*2^k) ≤ U) (hrT : (r:ℝ) ≤ 2*Real.exp T) :
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let V₀ := U*((waveIndices x).card+1)
    let a := uniformActive (N^total) r V₀
    let fee := ⌊(Fintype.card X : ℝ) / R^3⌋₊
    (∏ i,q i)*full.card*2*V₀^1000 ≤ d₀ →
    r*V₀^1000 ≤ N^total →
    2*Real.exp T*(V₀:ℝ)^1000 ≤ Fintype.card (↥full → Fin (tileRows d₀ (∏ i,q i))) →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^U →
    r₁ ≤ Fintype.card X/(2*U^500) →
    (((waveIndices x).card*(k*(3*2^k))*(8*U^500) : ℕ):ℝ) ≤ R^3 →
    (∀ t l, boundedLetter m l →
      let j := encode t l
      ∃ L E : Matrix X X ℂ, (Z j).map ψ = u.U₀ j + L + E ∧
        L.rank ≤ fee ∧ (∀ a b, ‖u.U₀ j a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) →
    (∀ t l, boundedLetter m l → u.cost (encode t l) ≤ fee) →
    OrbitFiber (m₂:=m) Z ψ encode Y (Fin a) (Fin r) U r₁ x bound B₁ b₁ α := by
  intro Y V₀ a fee htile hs hi hx hsize hr₁ hscale split hc
  have pad := Q484.General.resolved_padding (X:=X) (Y:=Y) full q x R T 1
    hfactor hsel hU hr hn hR hrT htile hs hi hx hsize hr₁ (by simpa only [mul_one] using hscale)
  exact globalFiber (U:=U) (r₁:=r₁) (x:=x) (a:=a) (registerBox u) Z ψ encode
    hr hbound hB hb hM fee fee split hc pad.1
    (by simpa only [one_mul] using pad.2.1) (by simpa only [one_mul] using pad.2.2)

end Q484.Upper
