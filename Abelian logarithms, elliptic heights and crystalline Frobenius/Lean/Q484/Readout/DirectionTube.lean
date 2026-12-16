import Q484.Readout.SectionPolynomialL
import Q484.Readout.SectionProduct

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Spread Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000 in
theorem sectionJet_tube {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hD : SectionDirectionsL (E := E) C c good D)
    (ψ : L →+* ℂ) (x : fieldRows E.total L) (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (s : Γ(E.total.left,C.U)) (v : Fin n → ℂ) (z : ℂ) (ht : sectionTube C c good ψ x s v z) :
    HasSum (fun k => ψ (sectionJet C D x hx s k) * ∏ l, v l ^ k l) z := by
  letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
  let σ : L →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
  obtain ⟨exp,h,R,W,hr,hm,hb,hz⟩ := ht
  rw [hz]
  refine sectionJet_radius C h (baseCoordinates ℂ c good) D ?_ σ x hx s hm hb v hr
  intro y hy a i
  have hw : baseTangentBasis ℂ c good i = (baseCoordinates ℂ c good).symm (Pi.single i 1) := by
    change (baseCoordinates ℂ c good).symm (Pi.basisFun ℂ (Fin n) i) = _
    rw [Pi.basisFun_apply]
  rw [← hw]
  exact hD.2 ℂ y hy a i

end Q484.Readout
