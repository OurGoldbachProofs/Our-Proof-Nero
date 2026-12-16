import Q484.Crystal.TraceAtlasArtin

namespace Q484.Crystal

theorem trace_point_factor {P Q R : Type*} [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup R] (π : P →+ Q) (surj : Function.Surjective π)
    (φ : P →+ R) (kill : ∀ p, π p = 0 → φ p = 0) :
    ∃! δ : Q →+ R, δ.comp π = φ := by
  have surj' := surj
  choose s hs using surj'
  have e (p : P) : φ (s (π p)) = φ p := by
    rw [← sub_eq_zero, ← map_sub]
    exact kill _ (by rw [map_sub, hs, sub_self])
  let δ : Q →+ R :=
    { toFun := fun q => φ (s q)
      map_zero' := kill _ (hs 0)
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := surj x
        obtain ⟨b,rfl⟩ := surj y
        rw [← map_add, e, e, e, map_add] }
  refine ⟨δ, AddMonoidHom.ext e, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro q
  obtain ⟨a,rfl⟩ := surj q
  exact (DFunLike.congr_fun hg a).trans (e a).symm

set_option maxHeartbeats 1000000 in
theorem TraceAtlas.point_factor {L : Type*} [Field L] [DecidableEq L]
    {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq S.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas S) (C : TraceAtlas W)
    (π : V.Point →+ S.Point) [Finite π.ker] (surj : Function.Surjective π)
    (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker)
    (hom : ∀ P z, A.τ P (pull z) = pull (B.τ (π P) z))
    (φ : V.Point →+ W.Point) (kill : ∀ P, π P = 0 → φ P = 0)
    (f : W.FunctionField →ₐ[L] V.FunctionField)
    (hf : ∀ P z, A.τ P (f z) = f (C.τ (φ P) z)) :
    ∃ (δ : S.Point →+ W.Point) (ψ : W.FunctionField →ₐ[L] S.FunctionField),
      δ.comp π = φ ∧ pull.comp ψ = f ∧ ∀ Q z, B.τ Q (ψ z) = ψ (C.τ (δ Q) z) := by
  obtain ⟨δ,hδ,_⟩ := trace_point_factor π surj φ kill
  obtain ⟨ψ,hψ,_⟩ := A.artin_factor B C π pull degree (fun P => hom P _)
    (fun P => hom P _) φ kill f (fun P => hf P _) (fun P => hf P _)
  refine ⟨δ, ψ, hδ, AlgHom.ext hψ, ?_⟩
  intro Q z
  obtain ⟨P,rfl⟩ := surj Q
  have eq : δ (π P) = φ P := DFunLike.congr_fun hδ P
  apply (show Function.Injective pull from pull.injective)
  rw [← hom, hψ, hf, hψ, eq]

end Q484.Crystal
