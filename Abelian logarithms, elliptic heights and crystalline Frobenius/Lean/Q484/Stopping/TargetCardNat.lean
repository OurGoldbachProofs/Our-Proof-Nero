import Q484.Smooth.GlobalBoxesCard

namespace Q484.Stopping
open Q484.Smooth

theorem target_card_nat (Λ A R G : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [Fintype G] [DecidableEq R] {k m J d s t : ℕ} (hm : 1 ≤ m)
    (hl : Fintype.card Λ ≤ (m^k)^s) (ha : Fintype.card A ≤ m^(2*t))
    (hg : Fintype.card G ≤ (m^k)^d) (hj : J ≤ m^2) :
    Fintype.card (Λ × ((A × (R → G)) × (R → JetIndex d J))) ≤
      m^(k*s+2*t+Fintype.card R*k*d+Fintype.card R*2*d) := by
  have hjet := (jetIndex_card_le_pow d J).trans (Nat.pow_le_pow_left hj d)
  simp only [Fintype.card_prod, Fintype.card_fun]
  calc
    _ ≤ (m^k)^s * ((m^(2*t) * ((m^k)^d)^Fintype.card R) *
        ((m^2)^d)^Fintype.card R) :=
      Nat.mul_le_mul hl (Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.pow_le_pow_left hg _))
        (Nat.pow_le_pow_left hjet _))
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

end Q484.Stopping
