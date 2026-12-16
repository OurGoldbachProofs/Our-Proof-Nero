import Q484.Projection.HeightIdeal
import Q484.Projection.TotalDifference
import Q484.AddChange.RowHeight

open CategoryTheory AlgebraicGeometry NumberField Q484.Geometry Q484.Local Q484.Readout
open Q484.Projection.ProjectiveChart Q484.AddChange Q484.Smooth Q484.Tensor
open scoped CategoryTheory.MonObj NumberField
namespace Q484.Projection
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {K I M D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {V : A.variety.left.Opens} (δ : Γ(A.variety.left,V))
    (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)
    (t : M → Γ(A.variety.left,V)) (w : D → Γ(A.variety.left,V))

def letterValues {L : Type} [Field L] [Algebra K L] (Y : E.ambientPoints L)
    (hy : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) :
    (M ⊕ D ⊕ Unit) ⊕ Fin E.degree → L :=
  let φ := ambientEval V (Y.toMul ≫ E.projection) ((A.variety.left.basicOpen_le δ) hy)
  Sum.elim (Sum.elim (fun j => φ (t j))
    (Sum.elim (fun j => φ (w j)) (fun _ : Unit => (φ δ)⁻¹)))
    (fun j => (Scheme.ΓSpecIso (.of L)).hom
      (E.torsorDifference Y.toMul (totalBasePoint E δ Y.toMul hy ≫ restrictedSection E δ s hs)
        (by rw [Category.assoc, restrictedSection_projection, totalBasePoint_projection]) j))

theorem letter_height [NumberField K] [Fintype I] [Fintype M] [Fintype D]
    (hV : IsAffineOpen V) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) (hu : e ⁻¹ᵁ U K i = A.variety.left.basicOpen δ)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L]
      (Y : E.ambientPoints L) (N j : ℕ), 0 < N → j ≤ N →
      N • Y = j • restrictPoints E.total (fieldPointArrow K L) R →
      ∀ hy : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
      let x := letterValues E δ s hs t w Y hy
      let H := C * (1 + Real.log N)
      ∃ J : Ideal (𝓞 L), J ≠ ⊥ ∧ normalizedLogNorm J ≤ H ∧
        (∀ k, IdealClears J (x k)) ∧ jointEnvelope (K := L) (fun z => ∃ k, x k = z) H ∧
        ∀ {W : Type} (P : W → MvPolynomial ((M ⊕ D ⊕ Unit) ⊕ Fin E.degree) L) (d : ℕ) (B : ℝ),
          (∀ u, (P u).totalDegree ≤ d) →
          jointEnvelope (K := L) (fun z => ∃ u m, (P u).coeff m = z) B →
          jointEnvelope (K := L) (fun z => ∃ u, MvPolynomial.eval x (P u) = z)
            (B + H * d + Real.log (((d : ℝ) + 1) ^ Fintype.card ((M ⊕ D ⊕ Unit) ⊕ Fin E.degree))) := by
  classical
  obtain ⟨C,hC,h⟩ := row_height E e he i (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (by rw [hu]) (totalCoords E hV δ s hs (localizedFamily δ t w)) R hsil
  refine ⟨C,hC,?_⟩
  intro L _ _ _ Y N j hn hj heq hy
  have hb : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i := by
    rw [hu]
    exact hy
  obtain ⟨_,f,a,hf,ha,hxf,hxa,hc⟩ := h L Y N j hn hj heq hb
  have eq : letterValues E δ s hs t w Y hy =
      fun k => ambientEval _ Y.toMul hy (totalCoords E hV δ s hs (localizedFamily δ t w) k) :=
    (totalCoords_difference E hV δ s hs Y.toMul hy t w).symm
  dsimp only
  rw [eq]
  obtain ⟨J,hJ,hN,cl,env,eval⟩ := heightIdeal _ f a hf ha hxf hxa hc
  exact ⟨J,hJ,hN,cl,env,fun P d B => eval P d B⟩

end
end Q484.Projection
