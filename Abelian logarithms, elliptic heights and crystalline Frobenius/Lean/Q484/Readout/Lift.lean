import Mathlib

namespace Q484.Readout

variable {E A V G : Type*} [AddCommGroup E] [AddCommGroup A] [AddCommGroup V]
  [Module ℚ V] [Group G] [DistribMulAction G E] [DistribMulAction G A]

/-- The vector kernel has no nonzero torsion in characteristic zero. -/
theorem extension_eq_of_projection (π : E →+ A) (i : V →+ E)
    (inj : Function.Injective i) (exactAt : ∀ x, π x = 0 → ∃ a, i a = x)
    {n : ℕ} (hn : n ≠ 0) {x y : E} (hm : n • x = n • y) (hp : π x = π y) :
    x = y := by
  obtain ⟨a, ha⟩ := exactAt (x - y) (by rw [map_sub, hp, sub_self])
  have hz : n • a = 0 := by
    apply inj
    rw [map_nsmul, ha, smul_sub, hm, sub_self, map_zero]
  have hq : (n : ℚ) • a = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using hz
  have ha0 : a = 0 := (smul_eq_zero.mp hq).resolve_left (by exact_mod_cast hn)
  exact sub_eq_zero.mp (ha.symm.trans (by rw [ha0, map_zero]))

/-- L1304–1317. Bertrand's orbit input applies to the projection on A.
The equality of N-multiples and equivariance uniquely determine the lifts. -/
theorem liftKummerOrbit (π : E →+ A) (i : V →+ E)
    (inj : Function.Injective i) (exactAt : ∀ x, π x = 0 → ∃ a, i a = x)
    (equivariant : ∀ (g : G) x, π (g • x) = g • π x)
    {N ℓ : ℕ} (hN : N ≠ 0) (hℓ : ℓ ≠ 0) {R : E} (hR : ∀ g : G, g • R = R)
    (orbit : ∀ q : A, ℓ • q = π R → ∀ u : A, ℓ • u = 0 →
      ∃ g : G, (∀ y : A, N • y = 0 → g • y = y) ∧ g • q = q + u) :
    ∀ Q : E, ℓ • Q = R → ∀ t : E, ℓ • t = 0 →
      ∃ g : G, (∀ y : E, N • y = 0 → g • y = y) ∧ g • Q = Q + t := by
  intro Q hQ t ht
  obtain ⟨g, fixed, moved⟩ := orbit (π Q) (by rw [← map_nsmul, hQ]) (π t)
    (by rw [← map_nsmul, ht, map_zero])
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    apply extension_eq_of_projection π i inj exactAt hN
    · rw [smul_comm N g, hy, smul_zero]
    · rw [equivariant, fixed _ (by rw [← map_nsmul, hy, map_zero])]
  · apply extension_eq_of_projection π i inj exactAt hℓ
    · rw [smul_comm ℓ g, smul_add, hQ, ht, add_zero, hR]
    · rw [equivariant, moved, map_add]

end Q484.Readout
