import Q473Plus.Lie.Stratum
namespace Q473Plus.Lie.Greenberg

theorem chart_detect {S : Type*} [CommRing S] (π : S)
    (unit : ∀ z, IsUnit (1+π*z)) {s : ℕ} (hs : 0 < s)
    {q δ a b : S} (hq : π^s = q*δ)
    (h : π^(12*s) ∣ a*b - q^2) : δ*a ∣ π^(2*s) := by
  have ht : π^(12*s) ∣ (δ*a)*(δ*b) - π^(2*s) := by
    rw [Nat.mul_comm 2 s,pow_mul π s 2,hq,
      show (δ*a)*(δ*b) - (q*δ)^2 = δ^2 * (a*b-q^2) by ring]
    exact dvd_mul_of_dvd_right h _
  have d := keep_detection unit (show 2*s+1 ≤ 12*s by omega) ht (dvd_refl _)
  exact (dvd_mul_right (δ*a) (δ*b)).trans d

theorem chart_scale {S : Type*} [CommRing S] (π : S)
    (unit : ∀ z, IsUnit (1+π*z)) {s : ℕ} (hs : 0 < s)
    {q a b : S} (hq : q ∣ π^s)
    (h : π^(12*s) ∣ a*b - q^2)
    {ι : Type*} (err : ι → S) (he : ∀ i, π^(12*s) ∣ err i) :
    ∃ δ, π^s = q*δ ∧ δ*a ∣ π^(2*s) ∧ ∀ i, π^(12*s) ∣ δ^2*err i := by
  obtain ⟨δ,hδ⟩ := hq
  exact ⟨δ,hδ,chart_detect π unit hs hδ h,fun i => dvd_mul_of_dvd_right (he i) _⟩

end Q473Plus.Lie.Greenberg
