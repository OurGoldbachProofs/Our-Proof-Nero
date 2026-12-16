import Q484.Tensor.SignedSystems
import Q484.Tensor.CompressedCost
import Q484.Tensor.CompressedSample

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Q484.Criterion Q484.Smooth Q484.Compression Polynomial
open scoped Classical

set_option maxHeartbeats 7800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem compressed_systems {W K Γ : Type} [Field K] [NumberField K] [DecidableEq Γ]
    {X H A I Λ Ξ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {s d : ℕ} (f : Γ → K →ₐ[ℚ] ℂ) (model : Γ → Entry s d → ℂ) (bad : Finset Γ)
    (G : W → OrdinarySystem (ChainSites s)) (scale : ℝ) (cost : ℕ → ℝ)
    (t N b k cut bits : ℕ) (M B prec D E lossExp err a δ : ℝ)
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
    (hN : t*(b+s*(b+b)+b)+b ≤ N)
    (hdeg : N+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ 2*N)
    (hm : 0 ≤ M) (hp : 0 ≤ prec)
    (hb : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2 : ℝ)^D) (hh : (t : ℝ)*B^(t-1) ≤ (2 : ℝ)^E)
    (ha : ∀ i : ↥bad, (Fintype.card (Fin (Fintype.card A) × (I × H)) : ℝ)*((2:ℝ)^k+1/2^b) ≤ M)
    (hy : (2:ℝ)^k+1/2^b ≤ M)
    (hs : ∀ i : ↥bad, (Fintype.card (Fin (Fintype.card A) × (I × H)) : ℝ) *
        (2^k + ρ i * ((2:ℝ)^k * 2^k) + assignedDigitError (ρ i) b k) ≤ M)
    (hr : 0 ≤ a) (he : 1/(2:ℝ)^b ≤ a) (hstep : ∀ i, assignedDigitError (ρ i) b k ≤ a)
    (hw : (Fintype.card (AssignedWidth (fun _ : ↥bad × Bool => Fintype.card A) (fun _ => I) (fun _ => H)) : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)))
    (hu : a ≤ (2 : ℝ)^(-(bits : ℝ))) (hd : 0 ≤ δ)
    (hbudget : ((s : ℝ)+2)*M^(s+1)*(2 : ℝ)^(-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2 : ℝ)^(-prec)) :
    let mass := assignedMassBound (fun _ : ↥bad × Bool => Fintype.card A) (fun _ => I)
      (fun _ => H) (fun j => ρ j.1) s t (fun _ => b) (fun _ => k)
      (fun _ => 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ))
    (∀ i : ↥bad, arrayNorm (model i.val) + 1 ≤ B) →
    (2 : ℝ)^(-prec+D+lossExp+E) + (Fintype.card (↥bad × Bool) : ℝ)*(1/2^b)*B^t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ)*mass^2/(2^(cut+1))^2) ≤ err →
    ∀ ξ : K, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2:ℝ)^lossExp) →
    ∃ p : (↥bad × Bool) → ChainEntries s d t → Polynomial GaussianInt,
      (∀ j, (∑ i, p i j).natDegree ≤ 2*N) ∧
      (∀ i ω, Nonempty (AssignedData (systemValue G d t ω) scale cost (p i))) ∧
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ) t
        (fun j => ∑ i, p i j) N cut lossExp err) := by
  intro mass ht loss ξ hξ
  choose i p hip hi hq hletter using grid
  choose c P Q L R' hc hP hQ hL hR' heq using fun g : ↥bad =>
    compressed_sample (i g) (p g) (hip g) (V g)
      (fun l u => ((digit l).map fun j => block g j u).prod)
      (terms g) (C g) (out g) (input g) k U U' R T Y Z
      (hi g) (hq g) (ho g) (hx g) hY hZ (hv g) (hblock g) (hstat g) (hterms g)
      hT hD hl hR (compressedCost (i g) (p g) (V g) (block g) digit (error g) (charge g)
        (terms g) (C g) (hletter g) (rank g))
  exact signed_systems (A := fun _ => Fintype.card A) (I := fun _ => I) (H := fun _ => H)
    (ρ := ρ) f model bad G scale cost c P Q L R' t N b k cut bits M B prec D E lossExp err a δ
    sys hc hP hQ hL hR' (fun g => (hmodel g).trans (heq g)) hk hN hdeg hm hp hb hh
    ha hy hs hr he hstep hw hu hd hbudget hδ ht loss ξ hξ

end Q484.Tensor
