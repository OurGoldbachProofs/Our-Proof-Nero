import Q484.Signed.CyclotomicAction
import Q484.Signed.CyclotomicClosed

namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)

theorem cyclotomic_mul_pow (σ τ : G) {n : ℕ} (hn : 0 < n)
    (x : Ω) (hx : x^n = 1) (k : ℕ) :
    ((σ * τ)^k) x = (σ^k) ((τ^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' σ, pow_succ' τ]
    change σ (τ (((σ * τ)^k) x)) = σ ((σ^k) (τ ((τ^k) x)))
    rw [ih, cyclotomicAction_comm τ (σ^k) hn ((τ^k) x) (by rw [← map_pow,hx,map_one])]

/-- The fixed subgroup for the degree-p^i layer of the cyclotomic
ℤp-extension. Raising to p−1 removes the tame part at odd primes. -/
def cyclotomicLayer (p : ℕ) [Fact p.Prime] (i : ℕ) : Subgroup G where
  carrier := {σ | ∀ x : Ω, x^(p^(i+1)) = 1 → (σ^(p-1)) x = x}
  one_mem' := by intro x _; simp
  mul_mem' := by
    intro σ τ hs ht x hx
    change ((σ*τ)^(p-1)) x = x
    rw [cyclotomic_mul_pow σ τ (pow_pos (Fact.out : p.Prime).pos _) x hx,ht x hx,hs x hx]
  inv_mem' := by
    intro σ hs x hx
    change (σ⁻¹^(p-1)) x = x
    apply (σ^(p-1)).injective
    rw [inv_pow,hs x hx]
    change ((σ^(p-1)) * (σ^(p-1))⁻¹) x = x
    rw [mul_inv_cancel]
    rfl

instance cyclotomicLayer_normal (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (cyclotomicLayer p i).Normal where
  conj_mem σ hs τ := by
    intro x hx
    have hn := pow_pos (Fact.out : p.Prime).pos (i+1)
    change ((τ * σ * τ⁻¹)^(p-1)) x = x
    have hy : ((τ⁻¹^(p-1)) x) ^ (p^(i+1)) = 1 := by rw [← map_pow,hx,map_one]
    rw [cyclotomic_mul_pow _ _ hn x hx,cyclotomic_mul_pow _ _ hn _ hy,hs _ hy,inv_pow]
    change ((τ^(p-1)) * (τ^(p-1))⁻¹) x = x
    rw [mul_inv_cancel]
    rfl

theorem cyclotomicLayer_antitone (p : ℕ) [Fact p.Prime] : Antitone (cyclotomicLayer p) := by
  intro i j hij σ h x hx
  apply h x
  obtain ⟨r,hr⟩ := pow_dvd_pow p (Nat.add_le_add_right hij 1)
  rw [hr,pow_mul,hx,one_pow]

theorem cyclotomicLayer_closed (p : ℕ) [Fact p.Prime] (i : ℕ) :
    IsClosed (cyclotomicLayer p i : Set G) := cyclotomic_closed (p^(i+1)) (p-1)

theorem cyclotomicInfinity_normal (p : ℕ) [Fact p.Prime] :
    (⨅ i, cyclotomicLayer p i).Normal where
  conj_mem σ hs τ := by
    apply Subgroup.mem_iInf.mpr
    intro i
    exact (cyclotomicLayer_normal p i).conj_mem σ (Subgroup.mem_iInf.mp hs i) τ

end Q484.Signed
