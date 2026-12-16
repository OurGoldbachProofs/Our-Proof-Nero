import Q484.Crystal.FrobTwist

namespace Q484.Crystal
open WeierstrassCurve

variable {k M : Type*} [Field k] [Field M] [Algebra k M] (W : Affine k)
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP W.FunctionField p]

noncomputable def relativeFrobPull :
    (W.map (frobeniusEquiv k p).toRingHom).FunctionField →ₐ[k] W.FunctionField where
  toRingHom := (frobenius W.FunctionField p).comp
    (curveFieldEquiv W (frobeniusEquiv k p)).symm.toRingHom
  commutes' := by
    intro a
    change (curveFieldEquiv W (frobeniusEquiv k p)).symm
      (algebraMap k (W.map (frobeniusEquiv k p).toRingHom).FunctionField a) ^ p =
        algebraMap k W.FunctionField a
    have h := curveFieldEquiv_constant W (frobeniusEquiv k p)
      ((frobeniusEquiv k p).symm a)
    rw [RingEquiv.apply_symm_apply] at h
    rw [← h, RingEquiv.symm_apply_apply, ← map_pow]
    exact congrArg (algebraMap k W.FunctionField) ((frobeniusEquiv k p).apply_symm_apply a)

theorem relative_frob_pull_factor (δ : M →ₐ[k] W.FunctionField)
    (fin : letI := δ.toRingHom.toAlgebra; Module.Finite M W.FunctionField)
    (insep : letI := δ.toRingHom.toAlgebra; ¬ Algebra.IsSeparable M W.FunctionField) :
    ∃! y : M →ₐ[k] (W.map (frobeniusEquiv k p).toRingHom).FunctionField,
      (relativeFrobPull W p).comp y = δ := by
  letI := δ.toRingHom.toAlgebra
  have tower : IsScalarTower k M W.FunctionField :=
    IsScalarTower.of_algebraMap_eq (fun a => (δ.commutes a).symm)
  have finite : Module.Finite M W.FunctionField := fin
  obtain ⟨y,hy,uniq⟩ := frob_weierstrass_twist (M := M) W p insep
  refine ⟨y, AlgHom.ext hy, ?_⟩
  intro g hg
  exact uniq g (fun x => DFunLike.congr_fun hg x)

end Q484.Crystal
