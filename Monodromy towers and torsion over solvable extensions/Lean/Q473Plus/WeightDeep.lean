import Q473Plus.NearIdentity
namespace Q473Plus
open Exact.Words
variable {p n : ℕ} [Fact p.Prime]

theorem weight_deep {t : ℕ} (h : 2*n ≤ t)
    {Z : Matrix (Fin n) (Fin n) ℤ_[p]} (hz : Z ∈ weightSL (p : ℤ_[p]) n t) :
    ∃ a, Z = (p : ℤ_[p])^2 • a := by
  have div (i j : Fin n) : (p : ℤ_[p])^2 ∣ Z i j := by
    apply dvd_trans _ (hz.2 i j)
    apply pow_dvd_pow
    by_contra! b
    have e := (cost_le t i j 1).mp (by omega)
    omega
  choose a ha using div
  exact ⟨Matrix.of a,Matrix.ext fun i j => ha i j⟩
end Q473Plus
