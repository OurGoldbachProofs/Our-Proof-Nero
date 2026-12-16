import Q484.Crystal.TraceTransportRelated

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {W : WeierstrassCurve.Affine R} [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5000000

/-- Cancellation of the pole order takes place only after lifting through
all levels. In particular the argument works when the residue characteristic is 3. -/
theorem transport_cancel_pole (k : TraceFrobRelated p r W W)
    (hx : ¬ IsUnit (p:R))
    (degree : ∀ n : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1)))
      (p^(n+1)) (W.map (Ideal.Quotient.mk (J^(n+1)))) (W.map (Ideal.Quotient.mk (J^(n+1))))
      (p^r), -3 * P.matrix.det = -3 * (p : R ⧸ J^(n+1))^r) :
    (k.matrix hx).det = (p:R)^r := by
  apply mul_left_cancel₀ (show (-3:R) ≠ 0 by norm_num)
  suffices (fun _ : Unit => (-3:R) * (k.matrix hx).det) =
      (fun _ : Unit => (-3:R) * (p:R)^r) from congrFun this ()
  apply IsHausdorff.funext' J
  intro n _
  cases n with
  | zero => exact Ideal.Quotient.eq.mpr (by simp)
  | succ n =>
    obtain ⟨P⟩ := trace_transport_matrix_reduction W W hx r k.1 k.2.1 k.2.2.1
      k.2.2.2.1 k.2.2.2.2 n
    have red := trace_complete_frob_reduce W W hx r k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 n _ P
    have he : Ideal.Quotient.mk (J^(n+1)) (k.matrix hx).det = P.matrix.det :=
      ((Ideal.Quotient.mk (J^(n+1))).map_det (k.matrix hx)).trans (congrArg Matrix.det red)
    change Ideal.Quotient.mk (J^(n+1)) ((-3:R) * (k.matrix hx).det) =
        Ideal.Quotient.mk (J^(n+1)) ((-3:R) * (p:R)^r)
    rw [map_mul,map_mul,he,map_neg,map_ofNat,map_pow,map_natCast]
    exact degree n P

end Q484.Crystal

