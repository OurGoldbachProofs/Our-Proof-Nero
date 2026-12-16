import Q473Plus.Volume.LogJacobian

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [IsLocalRing S] [Algebra ℂ S] {d : ℕ}

theorem other_parameters_units (D : Fin d → Derivation ℂ S S) (z : Fin d → S)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0)
    (j : Fin d) (parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j})
    (k : Fin d) (hk : k ≠ j) : IsUnit (z k) := by
  have hj : IsLocalRing.residue S (z j) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, parameter, Ideal.mem_span_singleton]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro h
  rw [IsLocalRing.residue_eq_zero_iff, parameter, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  have he := hz k
  rw [ht, (D k).leibniz, ho k j hk.symm, smul_zero, add_zero, smul_eq_mul] at he
  have hr := congrArg (IsLocalRing.residue S) he
  rw [map_mul, hj, zero_mul, map_one] at hr
  exact zero_ne_one hr

end Q473Plus.Volume.Cartier
