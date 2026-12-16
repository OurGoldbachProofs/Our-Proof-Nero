import Q484.Main.SectionDimension
import Q484.Criterion.StoppedJetFrequency
import Q484.Scales.Paper

namespace Q484.Main
open Q484.Readout Q484.Criterion Q484.Stopping Q484.Upper Q484.Scales
open Module MvPolynomial Filter Asymptotics
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The division degree is a unit at the receiving place before any
invariance of the characteristic-zero equation space is established. -/
theorem selected_prime_to_level {k p b d r j q : ℕ} {τ : ℂ}
    {U : Matrix ι ι ℂ} {v : ι → ℂ} (hp : Nat.Prime p)
    (hs : SelectedAt k τ U v p b d r j q) :
    let F := stageSystem k τ U v d (level b d) (cutoff b) r j
    let P := primeWindowSet (window b r j)
    ¬ p ∣ sampledIndex F P q ^ k := by
  intro F P
  choose B hB using fun l : ↥P =>
    Submodule.exists_isCompl (reducedEquationLattice l.val F)
  let z : ∀ l : ↥P, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F := fun _ => 0
  obtain ⟨_,_,_,_,_,_,_,_,hall⟩ := hs.sampling
  obtain ⟨_,hprime,_⟩ := hall (fun l => pulledGraph (hB l) (z l))
    (fun l => pulledGraph_complement (hB l) (z l))
  exact fun h => hprime (hp.dvd_of_dvd_pow h)

end Q484.Main
