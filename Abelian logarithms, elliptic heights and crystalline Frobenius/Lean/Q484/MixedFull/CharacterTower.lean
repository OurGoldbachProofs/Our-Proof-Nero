import Q484.MixedFull.CharacterFrequency
import Q484.Readout.GlobalLetter

namespace Q484.Mixed
open Q484.Readout Q484.Smooth Q484.Main Matrix
variable {F I E Γ : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group Γ] [AddCommGroup E] [DistribMulAction Γ E] {N : ℕ} [NeZero N] {d : ℕ}
local notation "G" => Multiplicative (Fin d → ZMod N)

set_option maxHeartbeats 1600000 in
theorem divisionCharacterTower (α β : Type) (σ : F →+* ℂ) (ζ : F)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (index : Fin d ≃ Letter I)
    (label : (I → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q)
    (τ : Γ → F →+* ℂ) :
    let q : α × β → G → Fin d → ZMod N := divisionQ
    let g := fun γ => reindexUnit index (globalLetter label hi ho Q hf γ)
    ∃ χ : α × β → G → G →* Fˣ,
      (∀ r, Function.Bijective (q r)) ∧ (∀ r, Function.Injective (χ r)) ∧
      (∀ r a b, q r (a*b) = q r a + q r b) ∧ (∀ r a b, χ r (a*b) = χ r a * χ r b) ∧
      (∀ r a y, (χ r a y : F) = ζ ^ (dotProduct (q r a) y.toAdd).val) ∧
      ∀ γ : Γ, ∃ κ : (ZMod N)ˣ, τ γ ζ = ZMod.stdAddChar κ.val ∧
        ∀ r, let q' := globalFrequencies κ (↑(g γ)⁻¹) q r
        Function.Bijective q' ∧
        (∀ a j, ∑ i, q' a i * (g γ).val i j = κ.val * q r a j) ∧
        ∀ a (v : Letter I → ZMod N),
          τ γ (χ r a (Multiplicative.ofAdd (v ∘ index)) : F) =
            ZMod.stdAddChar (dotProduct (q' a) (globalLetter label hi ho Q hf γ v ∘ index)) := by
  intro q g
  obtain ⟨χ,hinj,hm,hval⟩ := divisionCharacter d σ ζ hζ hroot
  refine ⟨fun _ => χ, divisionQ_bijective, fun _ => hinj, divisionQ_mul,
    fun _ => hm, fun _ => hval, ?_⟩
  intro γ
  obtain ⟨κ,hκ,hs⟩ := divisionFrequencies (α := α) (β := β) σ ζ hζ hroot χ hval (τ γ) (g γ)
  refine ⟨κ,hκ,?_⟩
  intro r q'
  obtain ⟨hb,hrow,hphase⟩ := hs r
  refine ⟨hb,hrow,?_⟩
  intro a v
  rw [← reindexUnit_mulVec]
  exact hphase a (Multiplicative.ofAdd (v ∘ index))

end Q484.Mixed
