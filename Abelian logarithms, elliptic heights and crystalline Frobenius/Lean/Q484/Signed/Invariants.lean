import Mathlib

namespace Q484.Signed

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V]

/- Lines 3662–3665. Only the finite image needs to be a p-group.
   Additivity of the action suffices. -/
theorem nonzero_fixed_vector [DistribMulAction G V] [Nontrivial V]
    (hg : IsPGroup p G) : ∃ v : V, v ≠ 0 ∧ ∀ g : G, g • v = v := by
  have hv := ZModModule.isAddPGroup p V
  obtain ⟨n, hn, hcard⟩ := hv.nontrivial_iff_card.mp inferInstance
  have hd : p ∣ Nat.card V := hcard.symm ▸ dvd_pow_self p hn.ne'
  have hz : (0 : V) ∈ MulAction.fixedPoints G V := fun g => smul_zero g
  obtain ⟨v, hfix, hne⟩ :=
    hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd hz
  exact ⟨v, Ne.symm hne, hfix⟩

theorem no_torsion_of_no_invariants {H : Type*} [Group H] [DistribMulAction H V]
    (ρ : G →* H) {n : ℕ} (hcard : Nat.card ρ.range = p ^ n)
    (hbase : ∀ v : V, (∀ g : G, ρ g • v = v) → v = 0) :
    Subsingleton V := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact h
  · letI : Nontrivial V := h
    obtain ⟨v, hn, hf⟩ := nonzero_fixed_vector (V := V) (IsPGroup.of_card hcard)
    exact False.elim (hn (hbase v (fun g => hf (ρ.rangeRestrict g))))

end Q484.Signed
