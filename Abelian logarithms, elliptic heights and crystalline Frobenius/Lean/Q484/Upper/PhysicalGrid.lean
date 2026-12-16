import Q484.Tensor.PhysicalGrid
import Q484.Tensor.OrbitSelection
import Q484.Upper.PhysicalMass
import Q484.Upper.PhysicalHeight
import Q484.Upper.BlockEnvelope
import Q484.Upper.DigitRank

namespace Q484.Upper
open Q484.Tensor Q484.Spectral Q484.Criterion Q484.Smooth Q484.Compression Q484.Quant Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem physicalGrid {W K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    {X H A I Λ Ξ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {s d : ℕ} (τ : K →ₐ[ℚ] ℂ) (bad : Finset (K ≃ₐ[F] K))
    (G : W → OrdinarySystem (ChainSites s)) (scale : ℝ) (cost : ℕ → ℝ)
    (t N b k cut L J W₀ U J₀ bits n r : ℕ) (x R B Y bound W₁ lossExp : ℝ)
    (D : ↥bad → ℕ)
    (sys : ∀ i : ↥bad, ∀ ω, PhysicalSystem s d t (Fintype.card A)
      (r + (waveIndices x).card * D i) I H (G ω) scale cost)
    (digit : Λ → List Ξ) (V : (K ≃ₐ[F] K) → Λ → Matrix X X ℂ)
    (block : ↥bad → Ξ → A → Matrix H H ℂ) (error : ↥bad → Ξ → Matrix X X ℂ)
    (charge : ↥bad → Ξ → ℕ)
    (terms : Fin s × Bool → List (K × List Λ))
    (C : Fin s × Bool → Matrix X X K)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (grid : ∀ g : ↥bad, ∃ i : Matrix ((H × A) × I) X ℂ,
      ∃ p : Matrix X ((H × A) × I) ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ bound) ∧ (∀ x y, ‖p x y‖ ≤ bound) ∧
      ∀ l, (i * V g.val l * p - repeatedBlock I (Matrix.blockDiagonal
        (fun u => ((digit l).map fun j => block g j u).prod))).rank ≤
        digitCost (Fintype.card ((H × A) × I) - Fintype.card X) digit (error g) (charge g) l)
    (ho : ∀ (v : K →+* ℂ) i j, ‖v (out i j)‖ ≤ R)
    (hx : ∀ (v : K →+* ℂ) i j, ‖v (input i j)‖ ≤ R)
    (hY : 1 ≤ Y) (hv : ∀ g : ↥bad, ∀ l i j, ‖V g.val l i j‖ ≤ Y)
    (hstat : ∀ (v : K →+* ℂ) j a b, stationCost (Fintype.card X) Y
        ((terms j).map fun c => (v c.1,c.2)) * Y + ‖v (C j a b)‖ ≤ R)
    (hst : ∀ (v : K →+* ℂ) (m : ℕ) (P : ℝ), 0 ≤ P → ∀ j,
      stationCost m P ((terms j).map fun c => (v c.1,c.2)) ≤
        ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((m : ℝ) * 2 * P)))
    (hlen : ∀ l, (digit l).length ≤ n)
    (hblock : ∀ g j a i l, ‖block g j a i l‖ ≤ B)
    (len : ∀ j, (terms j).length = (waveIndices x).card ∧ ∀ c ∈ terms j, c.2.length = 1)
    (hc : ∀ j (v : K →+* ℂ), ((C j).map v).rank ≤ r)
    (hcost : ∀ g l, digitCost (Fintype.card ((H × A) × I) - Fintype.card X)
      digit (error g) (charge g) l ≤ D g)
    (hW : 1 ≤ W₁) (hkw : 6*W₁ ≤ (k:ℝ)) (hX : (Fintype.card X : ℝ) ≤ (2:ℝ)^W₁)
    (hU₀ : 0 ≤ bound) (hU : bound ≤ (2:ℝ)^W₁)
    (hR₀ : 0 ≤ R) (hR : R ≤ (2:ℝ)^W₁)
    (hT : let Z := max 1 (((Fintype.card H : ℝ)*B)^n);
          ((waveIndices x).card : ℝ)*((1+2/(2:ℝ)^bits)*((Fintype.card H : ℝ)*2*Z))*Z ≤ (2:ℝ)^W₁)
    (hB₀ : 0 ≤ B)
    (hk : lossExp ≤ k)
    (hN : b+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ N)
    (hBW : R + 1 ≤ 2^W₀)
    (ht : t ≤ 2^L) (hs : s+2 ≤ 2^L)
    (hn : Fintype.card (↥bad × Bool) ≤ 2^L)
    (hcard : Fintype.card (Entry s d) ≤ 2^J)
    (hw : Fintype.card (AssignedWidth (fun _ : ↥bad × Bool => Fintype.card A)
      (fun _ => I) (fun _ => H)) ≤ 2^L)
    (hi : Fintype.card (Fin (Fintype.card A) × (I × H)) ≤ 2^L)
    (hr : ∀ i, r + (waveIndices x).card * D i ≤ 2^L)
    (hb : U^380+2*L+k+W₀*t+3+J+L+(2*k+2*L+5)*(s+1)+k+2*L+6 ≤ b)
    (hN' : N ≤ 2^L)
    (hchain : Fintype.card (ChainEntries s d t) ≤ 2^J₀)
    (hcut : J₀+2*L+6+(5*L+6)*(s+2)*t+U^380 ≤ cut) :
    let model := orbitSelectionModel τ terms C (word ∘ reversedBits s) out input V
    let f := orbitEmbedding (F := F) τ
    (∀ i : ↥bad, arrayNorm (model i.val) + 1 ≤ R + 1) →
    ∀ ξ : K, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2:ℝ)^lossExp) →
    ∃ p : (↥bad × Bool) → ChainEntries s d t → Polynomial GaussianInt,
      (∀ j, (∑ i, p i j).natDegree ≤ 2*N) ∧
      (∀ i ω, Nonempty (AssignedData (systemValue G d t ω) scale cost (p i))) ∧
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ) t
        (fun j => ∑ i, p i j) N cut lossExp ((2:ℝ)^(-((U:ℝ)^380)))) := by
  intro model f hmodel
  let v := fun g : ↥bad => (f g.val).toRingHom
  let ρ := fun g : ↥bad => r + (waveIndices x).card * D g
  have hbnd := blockEnvelope (n:=n) (bits:=bits) (x:=x) (B:=B) digit block terms v hB₀ hlen hblock hst
  let Z : ℝ := max 1 (((Fintype.card H : ℝ)*B)^n)
  let T : ℝ := ((waveIndices x).card : ℝ)*((1+2/(2:ℝ)^bits)*((Fintype.card H : ℝ)*2*Z))*Z
  have height := physicalHeight (T:=T) (X:=X) hW hkw hX hU₀ hU hU₀ hU hR₀ hR hT
  have hρ := digitRankFamily v terms C (Fintype.card ((H × A) × I) - Fintype.card X) digit error charge r (waveIndices x).card D len hc hcost
  refine physical_grid (I:=I) (A:=A) (X:=X) (H:=H) (s:=s) (d:=d) f model bad G scale cost t N b k cut L J W₀ U J₀
    (R+1) lossExp ρ sys digit (fun g => V g.val) block error charge
    (fun g j => (terms j).map fun c => (v g c.1,c.2)) (fun g j => (C j).map (v g))
    (fun g => out.map (v g)) (fun g => input.map (v g)) bound bound R T Y Z
    ?_ grid (fun g => ho (v g)) (fun g => hx (v g)) hY hbnd.1 hv hbnd.2.1
    (fun g => hstat (v g)) hbnd.2.2 height.1 height.2.1 height.2.2.1 height.2.2.2 hρ hk hN (add_nonneg hR₀ zero_le_one) hBW
    ht hs hn hcard hw hi hr hb hN' hchain hcut hmodel
  intro g
  rfl

end Q484.Upper
