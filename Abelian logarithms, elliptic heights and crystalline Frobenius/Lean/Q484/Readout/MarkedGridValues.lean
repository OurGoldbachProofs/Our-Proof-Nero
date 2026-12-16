import Q484.Readout.MarkedTubeOpen
import Q484.Readout.RowHeightEquiv
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

set_option maxHeartbeats 3200000 in
theorem markedGridValues {K L Ω : Type} [Field K] [Field L] [Field Ω]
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
    (x : FullGrid (Fin n) N) {R W : ℝ} (hR : 0 < R) (hW : 2 ≤ W) :
    let t := baseCoordinates ℂ c good
    let y := fun j w => exp (t.symm (gridLog e t u x j)) + exp (t.symm w)
    let τ := (conjugateEmbedding K L Ω 1).toRingHom
    (∀ j (w : Fin n → ℂ), ‖w‖ < R → (y j w).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) →
    (∀ j i, ‖sectionAt C (C.coord i) (y j 0)‖ ≤ W) →
    chartKeep C Q label x ∧ rowHeight C Q label x τ ≤ W ∧
    ∀ j i (v : Fin n → ℂ), ‖v‖ < R →
      sectionTube C c good τ (gridBlock Q label x j) (C.coord i) v
        (sectionAt C (C.coord i) (y j v)) := by
  intro t y τ hm hb
  let σ := conjugateEmbedding K L Ω 1
  have he (j : Option (Fin n)) :
      restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j) = y j 0 := by
    have h := grid_tube E e exp ker t u Q label hi ho hf hQ hl 1 x j (0 : Fin n → ℂ)
    simpa only [map_one, Equiv.Perm.one_apply, map_zero, add_zero, σ, y] using h
  have hmem (j : Option (Fin n)) :
      (restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j)).toMul.left
        (⊥ : PrimeSpectrum ℂ) ∈ C.U := by
    rw [he j]
    exact hm j 0 (by simpa using hR)
  have keep : chartKeep C Q label x := by
    intro j
    have h := hmem j
    change (gridBlock Q label x j).toMul.left
      ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum ℂ)) ∈ C.U at h
    rw [Subsingleton.elim ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum ℂ)) (⊥ : PrimeSpectrum L)] at h
    exact h
  refine ⟨keep,rowHeight_le C Q label x τ hW ?_,?_⟩
  · intro hx j i
    have h := hb j i
    rw [← he j,sectionAt,dif_pos (hmem j)] at h
    change ‖C.eval (restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j)).toMul (hmem j) i‖ ≤ W at h
    rw [chartOrbit_eval C σ (gridBlock Q label x j) (hx j) i] at h
    exact h
  · intro j i v hv
    exact markedTube_open C c good e exp hexp ker u Q label hi ho hf hQ hl x j i v hv (hm j)

end Q484.Readout


