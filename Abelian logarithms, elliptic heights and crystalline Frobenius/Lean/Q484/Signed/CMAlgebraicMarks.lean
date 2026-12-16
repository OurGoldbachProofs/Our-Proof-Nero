import Q484.Signed.CMAssignments
import Q484.Signed.CMPointData

namespace Q484.Signed

/-- Same-block marks use the isogeny formula. Mixed marks use the
algebraic local parameter, whose error is smaller than the logarithm. -/
theorem cm_algebraic_marks {I V F K : Type*} [AddCommGroup V] [Module ℚ V]
    [Field F] [IsAlgClosed F] [NormedField K] [IsUltrametricDist K]
    (ι : F →+* K) (v : I → V) (hv : LinearIndependent ℚ v)
    (same : I ⊕ Sym2 I → Prop) (q : I ⊕ Sym2 I → K)
    (R d param : I ⊕ Sym2 I → F) (n : I ⊕ Sym2 I → ℕ)
    (S s e : I ⊕ Sym2 I → K)
    (hsame : ∀ i, same i →
      S i ^ 2 = ι (R i) * s i ^ (2 * n i) * e i ∧ ‖e i - 1‖ < 1 ∧
      ‖s i‖ = ‖ι (d i)‖ ∧ ‖S i - q i‖ < ‖q i‖)
    (hmixed : ∀ i, ¬same i → ‖ι (param i) - q i‖ < ‖q i‖) :
    ∃ D : V → F, ∀ i, ‖ι (D (cmMark v i))‖ = ‖q i‖ ∧
      (same i → D (cmMark v i)^2 = R i * d i ^ (2 * n i)) ∧
      (¬same i → D (cmMark v i) = param i) := by
  classical
  have make (i : I ⊕ Sym2 I) : ∃ a : F, ‖ι a‖ = ‖q i‖ ∧
      (same i → a^2 = R i * d i ^ (2 * n i)) ∧ (¬same i → a = param i) := by
    by_cases h : same i
    · obtain ⟨hS,he,hs,hq⟩ := hsame i h
      obtain ⟨r,hr,hn⟩ := sigma_algebraic_denominator ι (R i) (d i) (l := 1) (z := q i)
        hS he hs (by simpa using hq)
      exact ⟨r * d i ^ n i, by simpa using hn, fun _ => by
        rw [mul_pow, hr, ← pow_mul, Nat.mul_comm (n i) 2], fun hh => (hh h).elim⟩
    · exact ⟨param i, sigma_disc_norm (hmixed i h), fun hh => (h hh).elim, fun _ => rfl⟩
  choose a ha using make
  obtain ⟨D,hD⟩ := cmMark_extend hv a 0
  exact ⟨D, fun i => by rw [hD]; exact ha i⟩

end Q484.Signed
