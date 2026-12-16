import Q473Plus.Volume.ToricCenter
import Q473Plus.Volume.Rays
import Q473Plus.Volume.ShortRays

namespace Q473Plus.Volume

variable {G H : Type*} [Group G] [Group H]

/-- On a sign-refined cone all the boundary directions through the
centre of a finite ray have vanishing logarithms. -/
theorem finite_center_forms {V κ : Type*} [AddCommGroup V] [Module ℚ V]
    {r d : ℕ} (w : Fin r → Fin d → ℕ) (a : Fin d)
    (v : Fin r → V) (forms : κ → V →ₗ[ℚ] ℚ)
    (hsign : ∀ k, (∀ i, 0 ≤ forms k (v i)) ∨ (∀ i, forms k (v i) ≤ 0))
    (hz : ∀ k, forms k (∑ i, (w i a : ℚ) • v i) = 0)
    (i : Fin r) (hi : MvPolynomial.X i ∈ Cartier.toricCenter w a) :
    ∀ k, forms k (v i) = 0 := by
  let s := Finset.univ.filter (fun j => 0 < w j a)
  have eqsum : (∑ j ∈ s, (w j a : ℚ) • v j) = ∑ j, (w j a : ℚ) • v j := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro j hj hj'
    have h : ¬ 0 < w j a := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
    simp [Nat.eq_zero_of_not_pos h]
  refine positive_combination_face s v (fun j => (w j a : ℚ)) forms ?_ ?_ ?_ i ?_
  · intro j hj
    exact_mod_cast (Finset.mem_filter.mp hj).2
  · intro k
    exact (hsign k).imp (fun h j _ => h j) (fun h j _ => h j)
  · intro k
    rw [eqsum]
    exact hz k
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Cartier.X_mem_toricCenter_iff w a i).mp hi⟩

theorem finite_center_generators {V κ : Type*} [AddCommGroup V] [Module ℚ V]
    {r d : ℕ} (w : Fin r → Fin d → ℕ) (a : Fin d)
    (v : Fin r → V) (forms : κ → V →ₗ[ℚ] ℚ)
    (hsign : ∀ k, (∀ i, 0 ≤ forms k (v i)) ∨ (∀ i, forms k (v i) ≤ 0))
    (hz : ∀ k, forms k (∑ i, (w i a : ℚ) • v i) = 0)
    (T : Fin r → G) (b : ℕ) (hb : 0 < b)
    (log_zero : ∀ i, (∀ k, forms k (v i) = 0) → T i ^ b = 1)
    (i : Fin r) (hi : MvPolynomial.X i ∈ Cartier.toricCenter w a) :
    IsOfFinOrder (T i) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨b, hb, log_zero i (finite_center_forms w a v forms hsign hz i hi)⟩

/-- The sheets of the connected normal cover are indexed by its
monodromy image. Translation at any sheet has the full finite order. -/
theorem finite_normal_period (reduction : G →* H)
    (torsionFree : ∀ g : G, reduction g = 1 → IsOfFinOrder g → g = 1)
    (T : G) (hT : IsOfFinOrder T) (sheet : H) :
    Function.minimalPeriod (Equiv.mulLeft (reduction T)) sheet = orderOf T := by
  refine Eq.trans ?_ (finite_ray_order reduction torsionFree T hT)
  change Function.minimalPeriod (reduction T * ·) sheet =
    Function.minimalPeriod (reduction T * ·) 1
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, mul_left_iterate_apply,
    mul_eq_right, mul_one]

/-- For divisible m the pullback of the m/order correction divides the
coefficient of a regular m-canonical form in the logarithmic frame. -/
theorem finite_normal_correction_dvd {R : Type*} [CommMonoid R]
    (reduction : G →* H)
    (torsionFree : ∀ g : G, reduction g = 1 → IsOfFinOrder g → g = 1)
    (T : G) (hT : IsOfFinOrder T) (sheet : H)
    (m : ℕ) (hm : orderOf T ∣ m) (z residual : R) :
    (z ^ Function.minimalPeriod (Equiv.mulLeft (reduction T)) sheet) ^
      (m / orderOf T) ∣ z ^ m * residual := by
  rw [finite_normal_period reduction torsionFree T hT sheet, ← pow_mul,
    Nat.mul_div_cancel' hm]
  exact dvd_mul_right _ _

end Q473Plus.Volume
