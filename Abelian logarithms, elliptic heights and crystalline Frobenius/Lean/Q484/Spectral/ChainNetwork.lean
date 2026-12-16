import Q484.Spectral.TransferOutput
import Q484.Spectral.TransferFactors
import Q484.Spectral.FlatPower

namespace Q484.Spectral
open scoped Classical

variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

noncomputable def chainFactor
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    (Fin s ⊕ Bool) → ((i : ExtendedSites s) → transferInput s d C H i) → ℂ :=
  transferFactor (pathSplit s C H) (fun u => M (wordAt u)) R L leftWord rightWord

set_option maxHeartbeats 800000 in
theorem chainNetwork (t : ℕ)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    ∃ B : ∀ i, Matrix (extendedBasis s d t i)
        (Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) ℂ,
      extendTensor (chainOutput M R L) = contractSites B
        (siteProduct (d := fun _ => transferInput s d C H)
          (fun r : Fin t × (Fin s ⊕ Bool) => chainFactor M R L r.2)) := by
  let A := fun i => matchingMaps (pathState s C H) (transferOutput s d) i *
    diagonalProductMap (Fin s ⊕ Bool) (transferInput s d C H) i
  obtain ⟨B, hB⟩ := flatPower (Fin t) (J := Fin s ⊕ Bool) (d := transferInput s d C H)
    (e := transferOutput s d) A (chainFactor M R L)
  refine ⟨fun i => Matrix.of (fun z => B i (outputCopies s d t i z)), ?_⟩
  funext y
  refine Eq.trans ?_ (hB (fun i => outputCopies s d t i (y i))).symm
  unfold extendTensor chainOutput
  refine Finset.prod_congr rfl fun k _ => ?_
  exact (transferFactorMatch (pathSplit s C H)
    (fun u : LocalWord s d => M (wordAt u)) R L leftWord rightWord
    (fun i => outputCopies s d t i (y i) k)).symm

end Q484.Spectral
