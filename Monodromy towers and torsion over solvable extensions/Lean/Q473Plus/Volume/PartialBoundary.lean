import Q473Plus.Volume.UnitCanonical

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [Algebra ℂ S] [IsDomain S] [IsLocalRing S] {d : ℕ}

/-- Smooth stratum coordinates can be included in the determinant
calculation and then cancelled from the two boundary products. -/
theorem partial_boundary_power (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0)
    (hm : ∀ j, IsLocalRing.residue S (z j) = 0)
    (hw : (Matrix.of fun i j => (w i j : ℤ)).det ≠ 0)
    (s : Finset (Fin d))
    (smooth : ∀ j ∉ s, toricCoordinates w z (fun k => ↑(u k)) j = z j)
    (m : ℕ) :
    ∃ b : Sˣ, (Matrix.of fun i j =>
      D j (toricCoordinates w z (fun k => ↑(u k)) i)).det ^ m * (∏ j ∈ s, z j) ^ m =
      (∏ i ∈ s, toricCoordinates w z (fun k => ↑(u k)) i) ^ m * (b : S) ^ m := by
  obtain ⟨b, h⟩ := unit_log_power D w z u hz ho hm hw m
  have hn : (∏ j ∈ sᶜ, z j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hzero
    have he := hz j
    rw [hzero, map_zero] at he
    exact zero_ne_one he
  have eq : (∏ j ∈ sᶜ, toricCoordinates w z (fun k => ↑(u k)) j) = ∏ j ∈ sᶜ, z j :=
    Finset.prod_congr rfl fun j hj => smooth j (Finset.mem_compl.mp hj)
  rw [← Finset.prod_mul_prod_compl s z,
    ← Finset.prod_mul_prod_compl s (toricCoordinates w z (fun k => ↑(u k))),
    eq, mul_pow, mul_pow] at h
  refine ⟨b, mul_right_cancel₀ (pow_ne_zero m hn) ?_⟩
  convert h using 1 <;> ring

end Q473Plus.Volume.Cartier
