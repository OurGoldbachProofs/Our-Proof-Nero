import Q484.Crystal.AlgebraicSample
import Q484.Crystal.ModelRelations

namespace Q484.Crystal
open Polynomial

private theorem sample_change {R K L ι : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (x : ι → L) (P : MvPolynomial ι R) :
    MvPolynomial.eval₂Hom (algebraMap K L) x (MvPolynomial.map (algebraMap R K) P) =
      MvPolynomial.eval₂Hom (algebraMap R L) x P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,
      IsScalarTower.algebraMap_apply R K L a]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | mul_X _ i h =>
    rw [map_mul,map_mul,map_mul,h,MvPolynomial.map_X]
    simp

theorem spread_arbitrary (k : Type*) [Field k] [IsAlgClosed k]
    {L ι : Type*} [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [Fintype ι] (x : ι → L) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ z : ι → k, ∀ P : MvPolynomial ι k[X],
        MvPolynomial.eval₂Hom (algebraMap k[X] L) x P = 0 →
        MvPolynomial.eval₂Hom (Polynomial.evalRingHom j) z P = 0 := by
  obtain ⟨y,hy⟩ := algebraic_sample (RatFunc k) x
  obtain ⟨f,hf,hs⟩ := spread_relations k y
  refine ⟨f,hf,fun j hj => ?_⟩
  obtain ⟨z,hz⟩ := hs j hj
  refine ⟨z,fun P hP => hz P ?_⟩
  rw [← sample_change (K := RatFunc k)]
  apply hy
  rw [sample_change]
  exact hP

end Q484.Crystal

