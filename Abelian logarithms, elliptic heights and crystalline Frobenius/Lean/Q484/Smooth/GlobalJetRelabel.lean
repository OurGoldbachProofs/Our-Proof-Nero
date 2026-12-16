import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalSignedResidue

namespace Q484.Smooth
open Q484.Compression
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]

theorem globalJet_relabel (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (q q' : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (h : ∀ r a j, ∑ i, q' r a i * g i j = (κ : ZMod N) * q r a j)
    (τ : K →+* ℂ) (ζ ζ' : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (hζ' : τ ζ' = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) :
    globalJet full m L J v χ (ζ ^ s) q l =
      globalJet full m L J v χ (ζ' ^ s) q' (globalRelabel κ g l) := by
  have he (a : α × β → G) :
      (ζ ^ s) ^ (globalResidue l (fun r => q r (a r))).val =
      (ζ' ^ s) ^ (globalResidue (globalRelabel κ g l) (fun r => q' r (a r))).val := by
    apply τ.injective
    exact (globalSignedResidue κ g l (fun r => q r (a r)) (fun r => q' r (a r))
      (fun r => h r (a r)) τ ζ hζ s).trans (globalSignedRoot τ ζ' hζ' s _).symm
  unfold globalJet
  simp only [he]

end Q484.Smooth
