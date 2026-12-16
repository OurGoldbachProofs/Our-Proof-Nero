import Q484.Readout.GridChart
import Q484.Readout.TranslatedChart

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
  {A : AbelianVariety K} {n N : ℕ} [NeZero N]

set_option maxHeartbeats 2200000 in
theorem analyticGridChart (E : VectorExtension A)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (hQ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u))
    (hl : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (x : FullGrid (Fin n) N) (j : Option (Fin n))
    (hx : (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (g : L ≃ₐ[K] L) (i : ρ) :
    let y := fun z => exp (t.symm (gridLog e t u (fullGridPerm label hi ho Q hf g x) j + z))
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
      f 0 = conjugateEmbedding K L Ω g (C.eval (gridBlock Q label x j).toMul hx i) ∧
      ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∃ hz : (y z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
        f z = C.eval (y z).toMul hz i := by
  intro y
  let σ := conjugateEmbedding K L Ω g
  obtain ⟨f,ha,hf'⟩ := translatedChart hexp t C _ (chartOrbit_mem C σ _ hx) i
  refine ⟨f,ha,?_,?_⟩
  · have hzero := hf'.self_of_nhds
    simp only [map_zero, add_zero] at hzero
    obtain ⟨hz,he⟩ := hzero
    exact he.trans (chartOrbit_eval C σ _ hx i)
  · filter_upwards [hf'] with z hz
    have he : restrictPoints E.total (embeddingArrow σ) (gridBlock Q label x j) +
        exp (t.symm z) = y z := grid_tube E e exp ker t u Q label hi ho hf hQ hl g x j z
    rw [← he]
    exact hz

end Q484.Readout
