import Q484.Arch.ExponentialContinuous
import Q484.Arch.ExponentialInverse
import Q484.Arch.OpenLogLift
import Q484.Arch.CompactLogCover
import Q484.Geometry.BaireExp

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread
attribute [local instance] VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2600000

theorem complexExponential.compactLift (h : complexExponential E exp)
    (onto : Function.Surjective exp) [T2Space (E.ambientPoints ℂ)]
    [LocallyCompactSpace (E.ambientPoints ℂ)]
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (s : X → E.ambientPoints ℂ) (hs : Continuous s) :
    ∃ (J : Type) (_ : Fintype J) (D : J → Set X) (l : J → Fin n → X → ℂ),
      (∀ j, IsCompact (D j)) ∧ (∀ x, ∃ j, x ∈ D j) ∧
      (∀ j i, ContinuousOn (l j i) (D j)) ∧
      ∀ j x, x ∈ D j → exp (e (fun i => l j i x)) = s x := by
  letI := E.ambientTopologicalAddGroup ℂ
  let t := baseCoordinates ℂ C good
  let a : (Fin n → ℂ) →+ E.ambientPoints ℂ := exp.comp t.symm.toLinearMap.toAddMonoidHom
  have hc : Continuous a := h.continuous t
  have ha : Function.Surjective a := onto.comp t.symm.surjective
  have ho := complexExp_isOpenMap a hc ha
  obtain ⟨_, _, _, _, _, hi⟩ := h.inverse C good t (fun _ => rfl)
  apply compact_log_cover (fun z => exp (e z)) s
  intro x
  obtain ⟨l, U, hu, hx, hl, he⟩ := openLogLift a hc ho ha hi s hs x
  let r := t.symm.trans e.symm
  refine ⟨fun y => r (l y), U, hu, hx, r.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn hl, ?_⟩
  intro y hy
  change exp (e (e.symm (t.symm (l y)))) = s y
  rw [e.apply_symm_apply]
  exact he y hy

end Q484.Arch
