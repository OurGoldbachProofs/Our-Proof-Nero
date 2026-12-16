import Q484.MixedFull.OrientedDivision
import Q484.Division.Bounds
import Q484.Scales.Paper

namespace Q484.OneEquation
open Filter Q484.Division Q484.Scales Q484.Mixed

theorem orientedCost {K L : Type} [Field K] [NumberField K] [Field L]
    [CharZero L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    [IsAlgClosed L] {m D : ℕ → ℕ} (scale : PaperScale m D) (k b : ℕ)
    (W : Finset ℕ) (F : ℕ → IntermediateField K L) [∀ r, NumberField (F r)]
    (imag : K) (himag : imag^2 = -1)
    (cost : ∀ᶠ r in atTop, (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * ((m r ^ k : ℕ) : ℝ) ^ (b + 1) ∧
      ∀ t : Lˣ, t ^ (m r ^ k) = 1 → ∃ a : (F r)ˣ,
        Units.map (algebraMap (F r) L).toMonoidHom a = t) :
    ∃ i : K, i ^ 2 = -1 ∧ ∀ᶠ r in atTop,
      (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*(b+1)+1) ∧
      ∃ σ : F r →ₐ[ℚ] ℂ, (∀ x : F r, σ x = algebraMap L ℂ (x : L)) ∧
        σ (algebraMap K (F r) i) = Complex.I ∧
        ∀ [NeZero (m r ^ k)], ∃ ζ : F r, σ ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
          ζ ^ (m r ^ k) = 1 := by
  obtain ⟨i,hi,hF⟩ := oriented_division (L := L) ⟨imag,himag⟩
  refine ⟨i,hi,?_⟩
  have grow : Tendsto (fun t => (m t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [cost, grow.eventually (eventually_ge_atTop (divisionBoundConstant K W))]
    with r hr hc
  obtain ⟨σ,hσ,hor,hζ⟩ := hF (F r)
  refine ⟨hr.1.trans ?_, σ,hσ,hor,fun [_] => hζ _ hr.2⟩
  rw [Nat.cast_pow, pow_succ _ (k*(b+1)), pow_mul, mul_comm _ (m r : ℝ)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

#print axioms orientedCost
end Q484.OneEquation
