import Q484.FourierCut.LiftProjective
import Q484.FourierCut.MarkedCount
import Q484.FourierCut.TubeRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}

variable {Idx : Type} [Fintype Idx]
theorem lift_projective_count
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (hd : 0 < d) (L : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (hL : Function.Surjective L)
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (eta : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * eta ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * eta →
      (siteTube N eta {x | projectiveNorm (projectPoint E e (exp (t.symm (L (complexify x))))) i < eta}).card *
        W ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  classical
  cases d with
  | zero => omega
  | succ g =>
    let f := fun x => projectiveNorm (projectPoint E e (exp (t.symm (L (complexify x))))) i
    have hn : ∃ x, f x ≠ 0 := by
      simpa only [f,zero_add] using lift_projective_real hexp hs t L hL e i hi 0
    have hloc := lift_projective_local hexp t L e i 0
    simp only [zero_add] at hloc
    obtain ⟨c,C,hc,hC,h⟩ := marked_count f hn hloc 41 (by norm_num)
    apply rows_siteTube_count f
    refine ⟨c,C,hc,hC,?_⟩
    intro N R eta hN hR he hm a ha H _ grid
    apply h N R eta hN hR he hm H grid
    intro j hj
    obtain ⟨y,r,_,hy,hf⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨y,hy,by simpa only [smul_zero,add_zero] using hf⟩

end Q484.FourierCut
