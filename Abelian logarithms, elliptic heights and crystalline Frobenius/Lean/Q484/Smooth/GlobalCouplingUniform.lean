import Q484.Smooth.GlobalBothCoefficient
import Q484.Smooth.GlobalCouplingGrid
import Q484.Smooth.GlobalActiveUniform
import Q484.Smooth.GlobalPassiveAction

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping Q484.Upper
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 9600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {β κ G K : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {N d k m r : ℕ} [NeZero N]
variable (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d) (p : Fin m)

def uniformGridOffset (J : ℕ)
    (w : (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) → ZMod N) × ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))) :=
  activeOptionOffset idx (targetGridKey e coord p) (w.2.2 ∘ activeRestEquiv (activeEmbedding idx (targetGridKey e coord p))) (activeJetDigits idx w.2.1)

theorem globalCoupling_uniform (τ : K →+* ℂ) (m₀ L J : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (s : Finset (Fin k))
    (u : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) :
      Set ((Fin k → Fin d) → ZMod N))) × (Fin k × β → JetIndex d J × G)) :
    let sign := (-1 : ℤ)^(k-s.card)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    globalJetIdeal τ (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L J (((-sign : ℤ) : ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) (ζ ^ (-sign))
      (fun a => M a.1) q u.1.val u.2 =
    phaseAction (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L (couplingPhase Finset.univ
      (coordinatePhase (gridCoefficient (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p))
      s (globalPassiveLabels (targetGridLabels e S β) fr u)) := by
  intro sign fr
  obtain ⟨l,f⟩ := u
  obtain ⟨⟨⟨z,w⟩,i⟩,rfl⟩ := fr.surjective f
  simp only [globalPassiveLabels, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  exact globalCoupling_grid τ (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L J v (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) hv ζ hζ (fun a => M a.1) q l.val
    (fr ((z,w),i)) (globalActiveX q _) (globalActiveX_mod q _) (globalActiveX_node q _ _)
    (targetGridEmbedding e coord) (globalLabelValue S coord) (globalDirectionValue M h e coord)
    (globalBothRest M h S) (uniformGridOffset e coord idx p J) p s (targetGridLabels e S β l).1
    ((targetGridLabels e S β l).2,(z,w)) i
    (globalActiveX_uniform q hq idx (targetGridKey e coord p) z w i)
    (globalBothCoefficient M h e S coord l (z,w))

end
end Q484.Smooth


