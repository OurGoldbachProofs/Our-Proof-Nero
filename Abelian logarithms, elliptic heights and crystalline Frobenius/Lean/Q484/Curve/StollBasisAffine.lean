import Q484.Curve.AffineGood
import Q484.Geometry.BasisChart

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module

theorem stollBasisAffine {k : Type} [Field k] {ι : Type} [Fintype ι]
    (A : AbelianVariety k) (b : Basis ι k (lieSpace A.variety A.origin)) :
    ∃ C : A.parameters ι, A.goodParameters C ∧
      (∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) ∧ IsAffineOpen C.U := by
  have := b.finiteDimensional_of_finite
  obtain ⟨C,hz,hc⟩ := chart_of_differentials A.variety A.origin b.coord
  have he (v : lieSpace A.variety A.origin) (i : ι) :
      Lie.eval A.variety A.origin v (C.germ i) = b.repr v i := LinearMap.congr_fun (hc i) v
  have good : A.goodParameters C := by
    refine ⟨hz,?_⟩
    have eq : (fun v : lieSpace A.variety A.origin => fun i =>
        Lie.eval A.variety A.origin v (C.germ i)) = b.equivFun := funext fun v => funext (he v)
    rw [eq]
    exact b.equivFun.bijective
  obtain ⟨D,hd,ha,_,hg⟩ := affine_good_restrict A C good
  refine ⟨D,hd,?_,ha⟩
  intro v i
  rw [hg]
  exact he v i

end Q484.Curve
