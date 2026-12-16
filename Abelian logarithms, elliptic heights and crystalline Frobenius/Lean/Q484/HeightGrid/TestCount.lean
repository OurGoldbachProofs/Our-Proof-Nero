import Q484.Local.PlaceIndex
import Q484.Readout.GridComplete
import Q484.Main.SimultaneousBudget

namespace Q484.Main
open NumberField NumberField.InfinitePlace IsDedekindDomain Q484.Local Q484.Readout Module

theorem grid_test_count {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal] (n N : ℕ) [NeZero N]
    (hN : 6 * finrank ℚ K ≤ N) (hF : finrank K F ≤ N^(n^2+n+1)) :
    3 * (((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) ≤ N^(1 + (n^2+n+1) + (n^2+n+1)) := by
  classical
  have hp : place ≠ ⊥ := NeZero.ne _
  have hf : (receivingPlaces F place).card ≤ finrank K F := by
    rw [receivingPlaces_card, ← Ideal.sum_ramification_inertia (𝓞 F) K F hp]
    calc
      _ = ∑ _w ∈ primesOverFinset place (𝓞 F), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        haveI : w.IsPrime := ((mem_primesOverFinset_iff hp (𝓞 F)).mp hw).1
        haveI : w.LiesOver place := ((mem_primesOverFinset_iff hp (𝓞 F)).mp hw).2
        haveI : w.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal w place
        rw [Ideal.ramificationIdx'_eq_ramificationIdx place w hp,
          Ideal.inertiaDeg'_eq_inertiaDeg place w]
        exact Nat.mul_pos (w.ramificationIdx_pos (𝓞 K)) (w.inertiaDeg_pos (𝓞 K))
  have hi : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    have hd := card_add_two_mul_card_eq_rank F
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have hf' : (receivingPlaces F place).card ≤ finrank ℚ F := by
    rw [← finrank_mul_finrank ℚ K F]
    exact hf.trans (Nat.le_mul_of_pos_left _ finrank_pos)
  have hg : Fintype.card (FullGrid (Fin n) N) = N^(n^2+n+1) := by
    rw [Fintype.card_congr (fullGridEquiv (Fin n) N)]
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_prod]
    congr 1
    ring
  have hcount : 3 * ((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) ≤
      N * N^(n^2+n+1) := by
    calc
      _ ≤ 6 * finrank ℚ F := by omega
      _ = (6 * finrank ℚ K) * finrank K F := by rw [mul_assoc, finrank_mul_finrank]
      _ ≤ _ := Nat.mul_le_mul hN hF
  rw [← mul_assoc, hg, pow_add N (1 + (n^2+n+1)), pow_add N 1, pow_one]
  exact Nat.mul_le_mul_right _ hcount

theorem grid_simultaneous_budget {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal] (n N : ℕ) [NeZero N]
    (hN : 6 * finrank ℚ K ≤ N) (hF : finrank K F ≤ N^(n^2+n+1))
    {L q a c : ℕ} (hq : 1 < q) (hpow : N ≤ q^a)
    (hL : L^2 ≤ q) (hc : a*(1 + (n^2+n+1) + (n^2+n+1))*2 < c) :
    3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * L.choose c) < q^c :=
  simultaneous_test_budget hq hpow (grid_test_count place n N hN hF) hL hc

open Filter in
theorem grid_test_count_eventually (K : Type) [Field K] [NumberField K]
    (place : Ideal (𝓞 K)) [place.IsMaximal] (n : ℕ) :
    ∃ D : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {F : Type} [Field F] [NumberField F]
      [Algebra K F], finrank K F ≤ N^(n^2+n+1) →
      3 * (((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) ≤ N^D := by
  refine ⟨1 + (n^2+n+1) + (n^2+n+1), ?_⟩
  filter_upwards [eventually_ge_atTop (6 * finrank ℚ K)] with N hN
  intro _ F _ _ _ hF
  exact grid_test_count place n N hN hF

end Q484.Main
