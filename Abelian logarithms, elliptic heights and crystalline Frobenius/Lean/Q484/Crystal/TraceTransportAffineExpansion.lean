import Q484.Crystal.TraceTransportFrobBasis

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
variable {S : Type*} [CommRing S] (W : WeierstrassCurve.Affine S)
local notation "ι₀" => algebraMap S W.CoordinateRing

private theorem trace_affine_smul (P Q : S[X]) :
    aeval (traceFrobX W) P +
      (2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃) * aeval (traceFrobX W) Q =
    (P + (C W.a₁ * X + C W.a₃) * Q) • (1 : W.CoordinateRing) +
      (2*Q) • traceFrobY W := by
  have ha : aeval (traceFrobX W) = AdjoinRoot.ofAlgHom S W.polynomial :=
    Polynomial.algHom_ext (aeval_X _)
  simp only [Algebra.smul_def, map_add, map_mul, map_ofNat, mul_one]
  have hb (p : S[X]) : algebraMap S[X] W.CoordinateRing p = aeval (traceFrobX W) p := by
    rw [ha]
    rfl
  simp only [hb, aeval_X, aeval_C]
  ring

variable [Algebra ℚ S]
private theorem trace_affine_two (S : Type*) [CommRing S] [Algebra ℚ S] :
    IsUnit (2 : S[X]) := by
  simpa only [map_ofNat] using
    (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ S[X])

theorem trace_transport_affine_expansion (z : W.CoordinateRing) :
    ∃ P Q : S[X], z = aeval (traceFrobX W) P +
      (2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃) * aeval (traceFrobX W) Q := by
  obtain ⟨p,q,h⟩ := CoordinateRing.exists_smul_basis_eq z
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (trace_affine_two S)
  refine ⟨p - (C W.a₁ * X + C W.a₃) * (d*q),d*q,?_⟩
  rw [trace_affine_smul, sub_add_cancel, ← mul_assoc (2:S[X]), hd, one_mul]
  exact h.symm

theorem trace_transport_affine_detect (P Q : S[X])
    (h : aeval (traceFrobX W) P +
      (2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃) * aeval (traceFrobX W) Q = 0) :
    P = 0 ∧ Q = 0 := by
  rw [trace_affine_smul] at h
  obtain ⟨hp,hq⟩ := CoordinateRing.smul_basis_eq_zero (W' := W) h
  have zero : Q = 0 := (trace_affine_two S).mul_left_cancel (hq.trans (mul_zero _).symm)
  exact ⟨by simpa [zero] using hp,zero⟩

end Q484.Crystal
