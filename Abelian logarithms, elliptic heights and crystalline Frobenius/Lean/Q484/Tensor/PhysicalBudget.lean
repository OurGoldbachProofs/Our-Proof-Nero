import Q484.Tensor.CompressedSystems
import Q484.Tensor.PhysicalStepBudget
import Q484.Tensor.PhysicalLossBudget
import Q484.Tensor.PhysicalNormBudget
import Q484.Tensor.CompressedCost
import Q484.Tensor.CompressedSample

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Q484.Criterion Q484.Smooth Q484.Compression Polynomial
open scoped Classical

set_option maxHeartbeats 7800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private theorem physical_degree {s t b k N : ℕ}
    (h : b+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ N) :
    t*(b+s*(b+b)+b)+b ≤ N ∧
    N+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ 2*N := by
  constructor
  · have h₁ : t*(b+s*(b+b)+b) ≤ t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) := by
      gcongr <;> omega
    omega
  · omega

theorem physical_budget {W K Γ : Type} [Field K] [NumberField K] [DecidableEq Γ]
    {X H A I Λ Ξ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {s d : ℕ} (f : Γ → K →ₐ[ℚ] ℂ) (model : Γ → Entry s d → ℂ) (bad : Finset Γ)
    (G : W → OrdinarySystem (ChainSites s)) (scale : ℝ) (cost : ℕ → ℝ)
    (t N b k cut L J W₀ target : ℕ) (B lossExp : ℝ)
    (ρ : ↥bad → ℕ)
    (sys : ∀ i : ↥bad, ∀ ω, PhysicalSystem s d t (Fintype.card A) (ρ i) I H (G ω) scale cost)
    (digit : Λ → List Ξ) (V : ↥bad → Λ → Matrix X X ℂ)
    (block : ↥bad → Ξ → A → Matrix H H ℂ) (error : ↥bad → Ξ → Matrix X X ℂ)
    (charge : ↥bad → Ξ → ℕ)
    (terms : ↥bad → Fin s × Bool → List (ℂ × List Λ))
    (C : ↥bad → Fin s × Bool → Matrix X X ℂ)
    (out : ↥bad → Matrix (ChainEnd s d) X ℂ) (input : ↥bad → Matrix X (ChainEnd s d) ℂ)
    (U U' R T Y Z : ℝ)
    (hmodel : ∀ g : ↥bad, model g.val = orbitSlice
      (fun u => station (V g) (terms g u) + C g u)
      (fun w => word (reversedBits s w)) (out g) (input g))
    (grid : ∀ g : ↥bad, ∃ i : Matrix ((H × A) × I) X ℂ,
      ∃ p : Matrix X ((H × A) × I) ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ U) ∧ (∀ x y, ‖p x y‖ ≤ U') ∧
      ∀ l, (i * V g l * p - repeatedBlock I (Matrix.blockDiagonal
        (fun u => ((digit l).map fun j => block g j u).prod))).rank ≤
        digitCost (Fintype.card ((H × A) × I) - Fintype.card X) digit (error g) (charge g) l)
    (ho : ∀ g x y, ‖out g x y‖ ≤ R) (hx : ∀ g x y, ‖input g x y‖ ≤ R)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hv : ∀ g l x y, ‖V g l x y‖ ≤ Y)
    (hblock : ∀ g l u x y, ‖((digit l).map fun j => block g j u).prod x y‖ ≤ Z)
    (hstat : ∀ g u x y, stationCost (Fintype.card X) Y (terms g u) * Y + ‖C g u x y‖ ≤ R)
    (hterms : ∀ g u, stationCost (Fintype.card H) Z (terms g u) * Z ≤ T)
    (hT : T ≤ 2^k) (hD : (Fintype.card X : ℝ)^2 * U * R * U' + T ≤ 2^k)
    (hl : (Fintype.card X : ℝ) * R * U' ≤ 2^k)
    (hR : (Fintype.card X : ℝ) * R * U ≤ 2^k)
    (rank : ∀ g u, (C g u).rank + (((terms g u).map fun v => if v.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
      ((terms g u).map fun v => (v.2.map (digitCost
        (Fintype.card ((H × A) × I) - Fintype.card X) digit (error g) (charge g))).sum).sum) ≤ ρ g)
    (hk : lossExp ≤ k)
    (hN : b+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ N)
    (hB : 0 ≤ B) (hBW : B ≤ 2^W₀)
    (ht : t ≤ 2^L) (hs : s+2 ≤ 2^L)
    (hn : Fintype.card (↥bad × Bool) ≤ 2^L)
    (hcard : Fintype.card (Entry s d) ≤ 2^J)
    (hw : Fintype.card (AssignedWidth (fun _ : ↥bad × Bool => Fintype.card A)
      (fun _ => I) (fun _ => H)) ≤ 2^L)
    (hi : Fintype.card (Fin (Fintype.card A) × (I × H)) ≤ 2^L)
    (hr : ∀ i, ρ i ≤ 2^L)
    (hb : target+2*L+k+W₀*t+3+J+L+(2*k+2*L+5)*(s+1)+k+2*L+6 ≤ b) :
    let mass := assignedMassBound (fun _ : ↥bad × Bool => Fintype.card A) (fun _ => I)
      (fun _ => H) (fun j => ρ j.1) s t (fun _ => b) (fun _ => k)
      (fun _ => 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ))
    (∀ i : ↥bad, arrayNorm (model i.val) + 1 ≤ B) →
    Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ)*mass^2/(2^(cut+1))^2) ≤ (2:ℝ)^(-(target:ℝ)-2) →
    ∀ ξ : K, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2:ℝ)^lossExp) →
    ∃ p : (↥bad × Bool) → ChainEntries s d t → Polynomial GaussianInt,
      (∀ j, (∑ i, p i j).natDegree ≤ 2*N) ∧
      (∀ i ω, Nonempty (AssignedData (systemValue G d t ω) scale cost (p i))) ∧
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ) t
        (fun j => ∑ i, p i j) N cut lossExp ((2:ℝ)^(-(target:ℝ)))) := by
  intro mass hmodelB hmass ξ hξ
  let prec := target+2*L+k+W₀*t+3
  let bits := prec+J+L+(2*k+2*L+5)*(s+1)
  obtain ⟨hN₁,hdeg⟩ := physical_degree hN
  obtain ⟨ha,hy,hstep,ha₀,he,hstep',hw',hu⟩ :=
    physicalStepBudget _ _ ρ k b bits L hw hi hr hb
  obtain ⟨hd,hbudget,hδ⟩ := physicalNormBudget s d k L J prec hcard hs
  have hprec : prec ≤ b := by unfold prec; omega
  have hn' : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2:ℝ)^(L:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hn
  exact compressed_systems f model bad G scale cost t N b k cut bits
    ((2:ℝ)^(2*k+2*L+5)) B prec L ((L:ℝ)+W₀*t) lossExp _
    ((2:ℝ)^(-((bits:ℝ)+L))) ((2:ℝ)^(-((prec:ℝ)+J)))
    ρ sys digit V block error charge terms C out input U U' R T Y Z
    hmodel grid ho hx hY hZ hv hblock hstat hterms hT hD hl hR rank hk hN₁ hdeg
    (by positivity) (Nat.cast_nonneg _) hn' (physicalHH hB hBW ht)
    (fun _ => ha) hy hstep ha₀ he hstep' hw' hu hd hbudget hδ hmodelB
    (physicalLoss (P := target) (t := t) hB hBW hn hk le_rfl hprec hmass) ξ hξ

end Q484.Tensor
