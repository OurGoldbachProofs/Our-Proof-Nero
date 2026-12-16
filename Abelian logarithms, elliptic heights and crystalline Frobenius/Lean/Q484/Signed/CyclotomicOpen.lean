import Q484.Signed.GaloisPoint

namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

theorem cyclotomic_open (n k : ℕ) (hn : 0 < n) :
    IsOpen {σ : Γ | ∀ x : Ω, x ^ n = 1 → (σ ^ k) x = x} := by
  classical
  have hopen (x : Ω) : IsOpen {σ : Γ | (σ ^ k) x = x} := by
    have ho := stabilizer_isOpen_of_isIntegral (K := ℚ) x
    exact ho.preimage (continuous_id.pow k)
  let S := Polynomial.nthRootsFinset n (1 : Ω)
  have he (x : Ω) : x ∈ S ↔ x ^ n = 1 := Polynomial.mem_nthRootsFinset hn _
  rw [show {σ : Γ | ∀ x : Ω, x ^ n = 1 → (σ ^ k) x = x} =
      ⋂ x : S, {σ : Γ | (σ ^ k) x.val = x.val} by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h x => h x.val ((he _).mp x.property), fun h x hx => h ⟨x,(he x).mpr hx⟩⟩]
  exact isOpen_iInter_of_finite fun x => hopen x.val

end Q484.Signed
