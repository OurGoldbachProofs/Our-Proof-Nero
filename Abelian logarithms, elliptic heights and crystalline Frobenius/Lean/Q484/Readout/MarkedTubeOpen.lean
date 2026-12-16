import Q484.Readout.SectionTubeOpen
import Q484.Readout.AnalyticGridChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

set_option maxHeartbeats 3200000 in
theorem markedTube_open {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (hQ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u))
    (hl : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (x : FullGrid (Fin n) N) (j : Option (Fin n)) (i : ρ)
    {R : ℝ} (v : Fin n → ℂ) (hv : ‖v‖ < R) :
    let t := baseCoordinates ℂ c good
    let y := fun w => exp (t.symm (gridLog e t u x j)) + exp (t.symm w)
    (∀ w : Fin n → ℂ, ‖w‖ < R → (y w).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    sectionTube C c good (conjugateEmbedding K L Ω 1).toRingHom (gridBlock Q label x j)
      (C.coord i) v (sectionAt C (C.coord i) (y v)) := by
  intro t y hm
  let σ := conjugateEmbedding K L Ω 1
  have h (w : Fin n → ℂ) :
      restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j) + exp (t.symm w) = y w := by
    have h' := grid_tube E e exp ker t u Q label hi ho hf hQ hl 1 x j w
    rw [map_one, Equiv.Perm.one_apply, map_add, map_add] at h'
    exact h'
  rw [← h v]
  refine sectionTube_open C c good σ.toRingHom σ.commutes exp hexp _ _ v hv ?_
  intro w hw
  have hw' := hm w hw
  rw [← h w] at hw'
  exact hw'

end Q484.Readout

