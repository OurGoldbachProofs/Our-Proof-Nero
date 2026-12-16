import Q484.Signed.GaloisPoint

namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ" => (Ω ≃ₐ[ℚ] Ω)

theorem cyclotomic_closed (n k : ℕ) :
    IsClosed {σ : Γ | ∀ x : Ω, x ^ n = 1 → (σ ^ k) x = x} := by
  have closed (x : Ω) : IsClosed {σ : Γ | (σ ^ k) x = x} := by
    let H := MulAction.stabilizer Γ x
    have ho : IsOpen (H : Set Γ) := stabilizer_isOpen_of_isIntegral (K := ℚ) x
    have hc : IsClosed (H : Set Γ) := H.isClosed_of_isOpen ho
    exact hc.preimage (continuous_id.pow k)
  rw [show {σ : Γ | ∀ x : Ω, x ^ n = 1 → (σ ^ k) x = x} =
      ⋂ x : {x : Ω // x ^ n = 1}, {σ : Γ | (σ ^ k) x.val = x.val} by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x,hx⟩⟩]
  exact isClosed_iInter fun x => closed x.val

end Q484.Signed
