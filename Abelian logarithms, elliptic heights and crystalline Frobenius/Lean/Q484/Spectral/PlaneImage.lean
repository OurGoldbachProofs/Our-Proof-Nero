import Q484.Spectral.SystemBounds
import Q484.Spectral.AssignedFromSystems

namespace Q484.Spectral
open Real
open scoped Classical

noncomputable section
variable {s d t : ℕ} {Γ : Type*}

/-- Restrict a whole-plane system to the actual tensor format.  Its image
has small universe even when the collection of systems does not. -/
def planeImage (G : Γ → OrdinarySystem (ChainSites s)) (d t : ℕ) :=
  ↥(Set.range (fun γ => (G γ).value (siteBasis s d t)))

instance planeImageNonempty [Nonempty Γ] (G : Γ → OrdinarySystem (ChainSites s))
    (d t : ℕ) : Nonempty (planeImage G d t) := by
  obtain ⟨γ⟩ := ‹Nonempty Γ›
  exact ⟨⟨_, γ, rfl⟩⟩

def planeRepresentative (G : Γ → OrdinarySystem (ChainSites s))
    (ω : planeImage G d t) : Γ := Classical.choose ω.property

theorem planeRepresentative_spec (G : Γ → OrdinarySystem (ChainSites s))
    (ω : planeImage G d t) :
    (G (planeRepresentative G ω)).value (siteBasis s d t) = ω.val :=
  Classical.choose_spec ω.property

def imageSystem (G : Γ → OrdinarySystem (ChainSites s)) (d t : ℕ)
    (ω : planeImage G d t) := G (planeRepresentative G ω)

theorem planeImage_eq (G : Γ → OrdinarySystem (ChainSites s)) (a : ℝ)
    (X : ChainEntries s d t → ℝ) :
    planeValue (systemValue (imageSystem G d t) d t) a X =
      planeValue (fun γ => (G γ).value (siteBasis s d t)) a X := by
  unfold planeValue
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨planeRepresentative G ω, rfl⟩
  · rintro ⟨γ, rfl⟩
    let ω : planeImage G d t := ⟨_, γ, rfl⟩
    refine ⟨ω, ?_⟩
    exact congrArg (fun f : SiteTensor s d t → ℝ =>
      a * (log (f (grouped s d t X)) / log 2)) (planeRepresentative_spec G ω)

end
end Q484.Spectral
