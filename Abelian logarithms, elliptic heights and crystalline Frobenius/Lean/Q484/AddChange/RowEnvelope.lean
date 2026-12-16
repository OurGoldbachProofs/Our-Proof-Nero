import Q484.AddChange.RowHeight
import Q484.Local.JetEnvelope
import Q484.Readout.RowFiniteIdeal

open Q484.Readout Q484.Smooth Q484.Tensor
open scoped NumberField
open NumberField Filter Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

variable [Fintype I] [NumberField K] [Finite D] (f : D → Γ(E.total.left,V))

include he hV in
theorem row_envelope (R : E.points) (hsil : SilvermanHeight (K := K) A) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (Y : E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      n • Y = j • restrictPoints E.total (fieldPointArrow K F) R →
      (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i →
      ∃ (hb : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ V) (J : Ideal (𝓞 F)),
      let x := fun k => ambientEval V Y.toMul hb (f k)
      let H := C * (1 + Real.log n)
      J ≠ ⊥ ∧ normalizedLogNorm J ≤ H ∧ (∀ k, IdealClears J (x k)) ∧
      jointEnvelope (K := F) (fun z => ∃ k, x k = z) H ∧
      ∀ [Fintype D] {W : Type} (P : W → MvPolynomial D F) (d : ℕ) (B : ℝ),
        (∀ w, (P w).totalDegree ≤ d) →
        jointEnvelope (K := F) (fun z => ∃ w a, (P w).coeff a = z) B →
        jointEnvelope (K := F) (fun z => ∃ w, MvPolynomial.eval x (P w) = z)
          (B + H * d + Real.log (((d : ℝ) + 1) ^ Fintype.card D)) := by
  obtain ⟨C,hC,h⟩ := row_height E e he i V hV f R hsil
  refine ⟨C,hC,?_⟩
  intro F _ _ _ Y n j hn hj heq hy
  obtain ⟨hb,a,b,ha,hb',hf,hi,hcost⟩ := h F Y n j hn hj heq hy
  obtain ⟨J,hJ,hN,hclear⟩ := rowFiniteIdeal a b ha hb' hcost
  refine ⟨hb,J,hJ,hN,fun k => hclear _ (fun v => hf v k),?_⟩
  have hx : jointEnvelope (K := F) (fun z => ∃ k, ambientEval V Y.toMul hb (f k) = z)
      (C * (1 + Real.log n)) := by
    refine ⟨a,b,ha,hb',?_,?_,hcost⟩
    · rintro v _ ⟨k,rfl⟩
      exact hf v k
    · rintro v _ ⟨k,rfl⟩
      exact hi v k
  refine ⟨hx,?_⟩
  intro _ W P d B hd hcoeff
  exact jetEnvelope P (fun k => ambientEval V Y.toMul hb (f k)) _ d B _ hd hcoeff hx
    (fun _ hz => hz)

end Q484.AddChange
