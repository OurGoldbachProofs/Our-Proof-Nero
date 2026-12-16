import Q484.Crystal.UniversalCertificate
import Q484.Crystal.ModelFactor
import Q484.Crystal.WitnessModel
import Q484.Crystal.FiniteModel

namespace Q484.Crystal
open Polynomial

/-- A universally quantified implication between polynomial equations
on the geometric generic fibre persists at all parameter values outside
a finite set, after choosing a point of the coefficient model. -/
theorem spread_universal_law (k : Type*) [Field k] [IsAlgClosed k]
    {σ I J S L : Type*} [Finite σ] [Fintype I] [Fintype J]
    [CommRing S] [Algebra k[X] S] [Algebra.FiniteType k[X] S]
    [Field L] [IsAlgClosed L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L]
    (g : S →ₐ[k[X]] L) (P : I → MvPolynomial σ S) (D : MvPolynomial σ S)
    (H : J → MvPolynomial σ S) (law : validOn g.toRingHom P D H) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ s : S →+* k, (∀ p : k[X], s (algebraMap k[X] S p) = p.eval j) ∧
        validOn s P D H := by
  classical
  obtain ⟨n,_,a,ha⟩ := generic_certificate g.toRingHom P D H law
  obtain ⟨m,c,hc⟩ := model_generators (k := k) (B := S)
  obtain ⟨B,hB,inc,U,hU⟩ := witness_model k (Finset.univ.image (g ∘ c))
    (fun u : J × I => a u.1 u.2)
  obtain ⟨φ,hφ⟩ := model_factor g B c hc (fun i => inc _ (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ i,rfl⟩))
  obtain ⟨_,b,hb⟩ := model_generators (k := k) (B := B)
  obtain ⟨f,hf,hs⟩ := finite_model_points k B.val b hb
  refine ⟨f,hf,fun j hj => ?_⟩
  obtain ⟨s,hs⟩ := hs j hj
  refine ⟨s.comp φ.toRingHom,fun p => ?_,?_⟩
  · change s (φ (algebraMap k[X] S p)) = _
    rw [φ.commutes,hs]
  · refine specialize_certificate g.toRingHom φ.toRingHom B.val.toRingHom
      Subtype.val_injective (congrArg AlgHom.toRingHom hφ) s P D H n
      (fun j i => U (j,i)) ?_
    intro l
    rw [ha]
    apply Finset.sum_congr rfl
    intro i _
    rw [hU]

end Q484.Crystal

