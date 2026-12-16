import Q484.Crystal.TraceEndFactor

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L O M : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V S : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq S.FunctionField]
    [Ring O] [Module.Free ℤ O] [AddCommGroup M]

set_option maxHeartbeats 1200000 in
theorem trace_end_scalar (p : ℕ) [Fact p.Prime] (A : TraceAtlas V) (B : TraceAtlas S)
    (π : V.Point →+ S.Point) [Finite π.ker]
    (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker)
    (ev : tracePullEval A π pull)
    (F : S.Point ≃+ V.Point) (fp : V.FunctionField →ₐ[L] S.FunctionField)
    (frobenius : tracePullEval B F.toAddMonoidHom fp) (fv : ∀ P, F (π P) = p • P)
    (insep : ∀ ψ : V.FunctionField →ₐ[L] S.FunctionField,
      (letI := ψ.toRingHom.toAlgebra; ¬ Algebra.IsSeparable V.FunctionField S.FunctionField) →
      ∃ g, fp.comp g = ψ)
    (fiber : ∀ (δ : S.Point →+ V.Point) (ψ : V.FunctionField →ₐ[L] S.FunctionField),
      tracePullEval B δ ψ → (letI := ψ.toRingHom.toAlgebra;
      Algebra.IsSeparable V.FunctionField S.FunctionField →
      Field.finSepDegree V.FunctionField S.FunctionField = Nat.card δ.ker))
    (noSep : ∀ d, 0 < d → ¬ TraceSep S V d)
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (ρ : O →+* AddMonoid.End V.Point) (faithful : Function.Injective ρ)
    (restrict : ∀ x, act x = 0 → ∀ P, p • P = 0 → ρ x P = 0)
    (rational : ∀ x, x ≠ 0 → Finite (ρ x).ker ∧
      ∃ f : V.FunctionField →ₐ[L] V.FunctionField, tracePullEval A (ρ x) f)
    (extend : ∀ (y : V.Point →+ V.Point) (g : V.FunctionField →ₐ[L] V.FunctionField),
      tracePullEval A y g → ∃ z, ρ z = y)
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  refine verschiebung_scalar p (Fact.out : p.Prime).one_lt act t ht ?_ x
  intro u hu hne
  obtain ⟨hfin,f,ef⟩ := rational u hne
  rcases trace_end_factor p A B π pull degree ev F fp frobenius fv insep fiber
      (ρ u) (restrict u hu) f ef with ⟨d,hd,h⟩ | ⟨y,g,eg,hy⟩
  · exact (noSep d hd h).elim
  obtain ⟨z,hz⟩ := extend y g eg
  refine ⟨z,faithful ?_⟩
  rw [map_nsmul,hz]
  exact hy

end Q484.Crystal
