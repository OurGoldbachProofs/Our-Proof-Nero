import Q484.Crystal.TraceKernelShift

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]

theorem trace_kernel_rational (K : Subfield L) (T : WeierstrassCurve K)
    (V W : WeierstrassCurve.Affine L) (hV : V = T.map K.subtype)
    (φ : V.Point →+ W.Point) [Finite φ.ker] (d : ℕ) (hd : Nat.card φ.ker = d)
    (torsion : ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q) :
    ∀ Q, φ Q = 0 → Q ≠ 0 → ∀ b, affineCoords V Q b ∈ K := by
  subst V
  intro Q hQ _ b
  have kill : d • Q = 0 := by
    rw [← hd]
    have h : Nat.card φ.ker • (⟨Q,hQ⟩ : φ.ker) = 0 := card_nsmul_eq_zero'
    have e := congrArg φ.ker.subtype h
    rw [map_nsmul, map_zero] at e
    exact e
  obtain ⟨P,rfl⟩ := torsion Q kill
  cases P with
  | zero => exact K.zero_mem
  | some x y hp =>
    cases b
    · exact x.property
    · exact y.property

end Q484.Crystal
