import Mathlib

namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ

theorem cyclotomicAction_comm (σ τ : Ω ≃ₐ[ℚ] Ω) {n : ℕ} (hn : 0 < n)
    (x : Ω) (hx : x^n = 1) : σ (τ x) = τ (σ x) := by
  letI : NeZero n := ⟨hn.ne'⟩
  lift x to Ωˣ using IsUnit.of_pow_eq_one hx hn.ne'
  let ζ : rootsOfUnity n Ω := ⟨x,(mem_rootsOfUnity' n x).mpr hx⟩
  obtain ⟨a,ha⟩ := map_rootsOfUnity_eq_pow_self σ ζ
  obtain ⟨b,hb⟩ := map_rootsOfUnity_eq_pow_self τ ζ
  change σ (x : Ω) = (x : Ω)^a at ha
  change τ (x : Ω) = (x : Ω)^b at hb
  rw [hb,ha,map_pow,map_pow,ha,hb,← pow_mul,← pow_mul,mul_comm a b]

end Q484.Signed
