import Q484.MovingCompare.JetAssemble
import Q484.MovingCompare.CostField
import Q484.MovingCompare.Family
namespace Q484.MovingCompare
open Q484.Scales Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem comparison_from_jets {F : Type} [Field F] [NumberField F]
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    [∀ n, Algebra F (K n)] [∀ n, IsScalarTower ℚ F (K n)]
    [∀ n, FiniteDimensional F (K n)] [∀ n, IsGalois F (K n)]
    [∀ n, Fintype (K n ≃ₐ[F] K n)]
    {d k : ℕ} (m : ℕ → ℕ) (D : ℕ → ℕ) (η : ℝ) (direction : Fin d → ℂ)
    (S : ∀ n, AddSubgroup ((Fin k → Fin d) → ZMod (m n ^ k)))
    (g : ∀ n, (K n ≃ₐ[F] K n) → (Matrix (Fin d) (Fin d) (ZMod (m n ^ k)))ˣ)
    (hη : 0 < η) (hd : 0 < d) (hk : 0 < k) (scale : PaperScale m D) (C : ℝ) (hC : 0 < C) (degree : ℕ)
    (h : ∀ᶠ n in atTop,
      let event := boxed (m := m n) (S n) (g n) direction (D n) η
      (badSet event).Nonempty →
      Nonempty (JetInput event (auxU k (m n)) (m n) degree ((m n : ℝ) * smoothR (m n)^C)
        (precision (exponent d k) (m n) (D n)))) :
    ∀ᶠ n in atTop,
      ((univ.filter (fun γ : K n ≃ₐ[F] K n =>
        γ ≠ 1 ∧ moving (m := m n) (S n) (g n) direction (D n) η γ)).card : ℝ) <
        (D n : ℝ) ^ (-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
  apply comparison_from_realizations m D η direction S g hη hd hk scale C
  filter_upwards [h,scale.m_top.eventually (field_cost hk degree),
    (scale.U_R k 1 hC).def zero_lt_one,
    scale.m_top.eventually (eventually_ge_atTop 1), ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 106)] with n hn hfield hu hm hU
  intro event he
  obtain ⟨v⟩ := hn he
  have hr := Real.rpow_pos_of_pos (smoothR_pos (m n)) C
  have hsmall : (auxU k (m n) : ℝ) ≤ smoothR (m n)^C := by
    simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul, abs_of_nonneg (show (0 : ℝ) ≤ auxU k (m n) by positivity),
      abs_of_pos hr] using hu
  have hw := hsmall.trans (le_mul_of_one_le_left hr.le
    (show (1 : ℝ) ≤ m n by exact_mod_cast hm))
  obtain ⟨_,hK,hf,hd',_⟩ := hfield (K n) 0 _ v.hK (Nat.zero_le _) v.hdisc hw
  exact v.realize hU hK hf hd'

end
end Q484.MovingCompare


