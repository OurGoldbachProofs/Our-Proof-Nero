import Q484.Smooth.GlobalResidueOption
import Q484.Smooth.GlobalSignedResidue
import Q484.Smooth.GlobalResidueExp

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping
set_option synthInstance.maxSize 4096

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Field K] {N d : ℕ} [NeZero N]

theorem globalResidueIdeal (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (x : α × β → Fin d → ℕ) (y : α × β → Fin d → ZMod N)
    (hy : ∀ r j, y r j = (x r j : ZMod N)) :
    τ ((ζ ^ (-s)) ^ (globalResidue l y).val) =
      Complex.exp ((s : ℂ) * (∑ a : α → Option (β × Fin d),
        (∏ t, (a t).elim 1 (fun p => (x (t,p.1) p.2 : ℂ))) *
          (-(2 * (Real.pi : ℂ) * Complex.I * (l (optionSelection a)).val / N)))) := by
  rw [globalSignedRoot τ ζ hζ (-s), globalResidueOption,
    globalResidueExp_signed x (fun a => l (optionSelection a)) s]
  have hn (u : ZMod N) : ZMod.stdAddChar (-u) ^ s = ZMod.stdAddChar u ^ (-s) := by
    rw [← AddChar.map_zsmul_eq_zpow, ← AddChar.map_zsmul_eq_zpow, smul_neg, neg_smul]
  simp only [hy, hn]

end Q484.Smooth
