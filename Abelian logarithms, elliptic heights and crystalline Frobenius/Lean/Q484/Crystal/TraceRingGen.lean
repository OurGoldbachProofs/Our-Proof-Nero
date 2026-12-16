import Q484.Crystal.TraceOpenMorphism
import Q484.Crystal.TraceLocalizationGen

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
variable {B : Type*} [CommRing B]

theorem trace_ring_gen (W : WeierstrassCurve.Affine B) (d : W.CoordinateRing) :
    ∃ H : MvPolynomial Bool B, d = MvPolynomial.aeval (traceRingCoords W) H := by
  let u := AdjoinRoot.of W.polynomial X
  let v := AdjoinRoot.root W.polynomial
  let S := Algebra.adjoin B ({u,v} : Set W.CoordinateRing)
  have eq : AdjoinRoot.ofAlgHom B W.polynomial = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have mem (p : B[X]) : algebraMap B[X] W.CoordinateRing p ∈ S := by
    change AdjoinRoot.ofAlgHom B W.polynomial p ∈ S
    rw [eq]
    exact Algebra.adjoin_mono (show ({u} : Set W.CoordinateRing) ⊆ {u,v} by simp)
      (aeval_mem_adjoin_singleton B u)
  have hd : d ∈ S := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq d
    change p • (1 : W.CoordinateRing) + q • AdjoinRoot.root W.polynomial ∈ S
    rw [Algebra.smul_def,Algebra.smul_def,mul_one]
    exact S.add_mem (mem p) (S.mul_mem (mem q) (show v ∈ S from Algebra.subset_adjoin (by simp)))
  obtain ⟨H,hH⟩ := trace_pair_polynomial (R := B) (traceRingCoords W)
    (x := u) (y := v) rfl rfl d hd
  exact ⟨H,hH.symm⟩

end Q484.Crystal
