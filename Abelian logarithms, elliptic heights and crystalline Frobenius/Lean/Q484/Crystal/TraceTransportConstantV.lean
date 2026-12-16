import Q484.Crystal.TraceTransportRelated

namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [NormedField K]

theorem trace_transport_constant_v_dvd (F : Matrix (Fin 2) (Fin 2) R)
    (q : ℕ) (hd : F.det ∣ (q:R)) (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ V : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V i j‖ ≤ 1) ∧
      V * F.map f = (q:K) • 1 := by
  obtain ⟨a,ha⟩ := hd
  refine ⟨(a • F.adjugate).map f, fun i j => hf _, ?_⟩
  rw [← Matrix.map_mul, smul_mul_assoc, Matrix.adjugate_mul, smul_smul,
    mul_comm a, ← ha]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply,hij]

variable {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A : WeierstrassCurve.Affine R} [A.IsElliptic]

theorem trace_transport_constant_v_unit (h : TraceFrobRelated p r A A)
    (hu : ¬ IsUnit (p:R)) (hd : ∃ u : Rˣ, (h.matrix hu).det = (p:R)^r * ↑u)
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ V : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V i j‖ ≤ 1) ∧
      V * (h.matrix hu).map f = ((p^r : ℕ):K) • 1 := by
  apply trace_transport_constant_v_dvd _ _ _ f hf
  obtain ⟨u,hd⟩ := hd
  refine ⟨(↑u⁻¹ : R), ?_⟩
  rw [Nat.cast_pow, hd, mul_assoc, Units.mul_inv, mul_one]

theorem trace_transport_constant_v (h : TraceFrobRelated p r A A)
    (hu : ¬ IsUnit (p:R)) (hd : (h.matrix hu).det = (p:R)^r)
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ V : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V i j‖ ≤ 1) ∧
      V * (h.matrix hu).map f = ((p^r : ℕ):K) • 1 :=
  trace_transport_constant_v_unit h hu ⟨1,by simp [hd]⟩ f hf

end Q484.Crystal
