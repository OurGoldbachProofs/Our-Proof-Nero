import Q484.Tensor.ProbeOriginalEquiv
import Q484.Tensor.ProbeRescale
import Q484.Spectral.IncidentProduct

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {S J : Type} [Fintype S] {r : ℕ} (R : ℕ) (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))

private def originalDecode (i : S)
    (z : latticeSiteAlphabet (originalPorts R e support A ha) (e i)) : D i :=
  (read i).symm fun j h =>
    (originalLetter A ha j).symm (z ⟨j,(originalPorts_mem R e support A ha j i).mpr h⟩)

private def originalSiteEquiv (s : Fin r) :
    latticeSiteAlphabet (originalPorts R e support A ha) s ≃ incidenceBasis e D s := by
  refine Equiv.ofBijective (incidenceRead (E := latticeSiteAlphabet (originalPorts R e support A ha))
    e D (originalDecode R e support A ha D read) s) ⟨?_, ?_⟩
  · intro z w h
    funext j
    obtain ⟨j,hj⟩ := j
    obtain ⟨i,hi,rfl⟩ := (originalPorts_site R e support A ha j s).mp hj
    have he := congrFun h ⟨i,rfl⟩
    change originalDecode R e support A ha D read i z =
      originalDecode R e support A ha D read i w at he
    unfold originalDecode at he
    exact (originalLetter A ha j).symm.injective
      (congrFun (congrFun ((read i).symm.injective he) j) hi)
  · intro y
    by_cases hs : s ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hs
      refine ⟨fun j => originalLetter A ha j.val (read i (y ⟨i,rfl⟩) j.val
        ((originalPorts_mem R e support A ha j.val i).mp j.property)), ?_⟩
      funext k
      obtain ⟨k,hk⟩ := k
      have hki : k = i := e.injective hk
      subst k
      apply (read i).injective
      simp [incidenceRead, originalDecode]
    · refine ⟨fun j => False.elim (hs (originalPorts_range R e support A ha j.val j.property)), ?_⟩
      funext k
      exact False.elim (hs ⟨k.val,k.property⟩)

theorem probeOriginalNatural [Fintype J] [∀ i, Fintype (D i)]
    {p : S → ℝ × ℝ} {x : Fin r → ℝ × ℝ} {cost : ProbeGlobalCost}
    {Q : OrdinarySystem (Fin r)} {t : ℝ}
    (hp : ∀ i, x (e i) = p i) (normal : ProbeNormal cost x Q t)
    (V : (∀ i, D i) → ℝ) (hV : V ≠ 0) :
    cost (Fin r) x (latticeSiteAlphabet (originalPorts R e support A ha))
      (fun z => (V ((originalEquiv R e support A ha D read).symm z) : ℂ)) =
    cost S p D (fun i => (V i : ℂ)) := by
  have hn : (fun i => (V i : ℂ)) ≠ 0 := by
    intro h
    exact hV (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h i))
  have hn' : (fun z => (V ((originalEquiv R e support A ha D read).symm z) : ℂ)) ≠ 0 := by
    intro h
    apply hn
    funext i
    have hi := congrFun h (originalEquiv R e support A ha D read i)
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using hi
  rw [normal.value _ _ hn', ← show (fun i => x (e i)) = p from funext hp,
    normal.placed e D _ hn]
  apply congrArg (fun a => t * (Real.log a / Real.log 2))
  unfold OrdinarySystem.placed
  have aux (B : Fin r → Type) (fin : ∀ i, Fintype (B i))
      (f : ∀ i, latticeSiteAlphabet (originalPorts R e support A ha) i ≃ B i)
      (T : (∀ i, B i) → ℂ) :
      Q.value (latticeSiteAlphabet (originalPorts R e support A ha))
        (fun z => T (fun i => f i (z i))) = @OrdinarySystem.value _ _ Q B fin T := by
    letI : ∀ i, Fintype (B i) := fin
    exact Q.relabel f T
  refine (Eq.trans ?_ (aux _ _ (originalSiteEquiv R e support A ha D read)
    (incidenceTensor e D (fun i => (V i : ℂ)))))
  rfl

end
end Q484.Tensor
