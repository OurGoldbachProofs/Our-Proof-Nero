import Q484.Readout.AlgebraicJet
import Q484.Readout.SectionFlow
import Q484.Readout.ChartOrbit
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

def sectionJet (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left, C.U)) :=
  algebraicJet D (fun a => sectionValue C.U a x.toMul.left hx) s

set_option maxHeartbeats 2100000

include h hD in
theorem sectionJet_hasSum (σ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left, C.U)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Fin n → ℂ, ‖z‖ < r →
      HasSum (fun k => σ (sectionJet C D x hx s k) * ∏ i, z i ^ k i)
        (sectionAt C s (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z))) := by
  let y := restrictPoints E.total (embeddingArrow σ) x
  have hy := chartOrbit_mem C σ x hx
  refine algebraicJet_series σ.toRingHom D (fun a => sectionValue C.U a x.toMul.left hx)
    (fun a z => sectionAt C a (y + exp (t.symm z))) ?_
    (sectionAt_directional C h t y hy D hD) s (sectionAt_analytic C h t y hy s)
  intro a
  simp only [map_zero, add_zero, sectionAt, y, dif_pos hy]
  exact sectionValue_embedding σ.toRingHom C.U a x.toMul.left hx

include h hD in
theorem sectionJet_grid {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {N : ℕ} [NeZero N]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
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
    (x : FullGrid (Fin n) N) (j : Option (Fin n))
    (hx : (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (g : L ≃ₐ[K] L) (i : ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Fin n → ℂ, ‖z‖ < r →
      HasSum (fun k => conjugateEmbedding K L Ω g
        (sectionJet C D (gridBlock Q label x j) hx (C.coord i) k) * ∏ l, z l ^ k l)
        (sectionAt C (C.coord i) (exp (t.symm
          (gridLog e t u (fullGridPerm label hi ho Q hf g x) j + z)))) := by
  obtain ⟨r,hr,hs⟩ := sectionJet_hasSum C h t D hD (conjugateEmbedding K L Ω g)
    (gridBlock Q label x j) hx (C.coord i)
  refine ⟨r,hr,fun z hz => ?_⟩
  rw [← grid_tube E e exp ker t u Q label hi ho hf hQ hl g x j z]
  exact hs z hz

end
end Q484.Readout
