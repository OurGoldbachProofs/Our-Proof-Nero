import Q484.MovingCompare.OrbitFamily
import Q484.Upper.NodeGalois

namespace Q484.MovingCompare
open Q484.Scales Q484.Upper Finset Filter
open scoped Classical

set_option maxHeartbeats 3200000 in
theorem eventual_orbit_upper {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (degree : ℕ) :
    ∀ᶠ n in atTop, ∀ {F K Γ : Type} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
      [Fintype (K ≃ₐ[F] K)] (P : Q484.Spectral.PlanarInput Γ)
      (fw : Q484.Local.complexBallApproximation K) (event : (K ≃ₐ[F] K) → Prop),
      ((badSet event).Nonempty →
        Nonempty (OrbitStream event (auxU k (m n)) (m n) degree
          ((m n:ℝ)*smoothR (m n)^C) (smoothR (m n)) (precision a (m n) (D n)))) →
      ((badSet event).card:ℝ) < (D n:ℝ)^(-a)*(Module.finrank ℚ K:ℝ) ∧
      ((badSet event).card:ℝ)/(univ : Finset (K ≃ₐ[F] K)).card <
        (Module.finrank ℚ F:ℝ)*(D n:ℝ)^(-a) := by
  have hC' : 0 < C+1 := by positivity
  filter_upwards [moving_cost_profile scale hk ha (C+1),cost_slack scale hk hC' a,
    scale.m_top.eventually (grid_size hk degree),scale.m_top.eventually (field_cost hk degree),
    (scale.U_R k 1 hC').def zero_lt_one,scale.m_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 106),
    scale.m_top.eventually (U_pos k),scale.D_top.eventually (eventually_ge_atTop 1)]
    with n cost slack hdeg hfield hu hm hU hu' hD
  intro F K Γ _ _ _ _ _ _ _ _ _ P fw event h
  have upper : ((badSet event).card:ℝ) < (D n:ℝ)^(-a)*(Module.finrank ℚ K:ℝ) := by
    by_cases he : (badSet event).Nonempty
    · obtain ⟨v⟩ := h he
      have hs := v.stream
      rw [mul_assoc, ← Real.rpow_add_one (smoothR_pos _).ne'] at hs
      obtain ⟨s⟩ := hs
      obtain ⟨w⟩ := s.arithmetic (Q484.Division.discCover_of_fw fw)
      obtain ⟨y⟩ := w.shifts (by unfold precision; positivity) slack.1
        (by simpa only [Real.rpow_natCast] using slack.2)
      obtain ⟨b⟩ := y.budget
      obtain ⟨d⟩ := b.digits P (b.hK.trans hdeg)
      obtain ⟨j⟩ := d.raw.jets hu'
      have hr := Real.rpow_pos_of_pos (smoothR_pos (m n)) (C+1)
      have hsmall : (auxU k (m n):ℝ) ≤ smoothR (m n)^(C+1) := by
        simpa only [Real.norm_eq_abs,Real.rpow_one,one_mul,
          abs_of_nonneg (show (0:ℝ) ≤ auxU k (m n) by positivity),abs_of_pos hr] using hu
      have hw := hsmall.trans (le_mul_of_one_le_left hr.le
        (show (1:ℝ) ≤ m n by exact_mod_cast hm))
      obtain ⟨_,hK,hf,hd',_⟩ := hfield K 0 _ j.hK (Nat.zero_le _) j.hdisc hw
      obtain ⟨r⟩ := j.realize hU hK hf hd'
      exact NodeData.upper _ _ (Classical.choice (r.build cost he))
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero]
      exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < D n by omega)) _)
        (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
  refine ⟨upper,?_⟩
  rw [card_univ, div_lt_iff₀ (by positivity : 0 < (Fintype.card (K ≃ₐ[F] K):ℝ))]
  refine lt_of_lt_of_eq upper ?_
  rw [Q484.Quant.orbit_degree F K]
  ring

end Q484.MovingCompare

