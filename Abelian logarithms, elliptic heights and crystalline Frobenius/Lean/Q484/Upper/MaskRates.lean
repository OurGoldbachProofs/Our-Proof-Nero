import Q484.AddChange.IdealEnvelope
import Q484.AddChange.LetterSum
import Q484.Local.PlaceProduct
import Q484.PositiveSection.LetterRates

namespace Q484.Upper
open Q484.PositiveSection Q484.Local Q484.AddChange NumberField
open scoped NumberField

theorem maskRates {K F X S : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {W : ℝ} (Z : S → Matrix X X F)
    (right : S → Prop) (hrate : letterRates p place W Z) (hW : 0 ≤ W) :
    jointEnvelope (fun z => ∃ l, right l ∧ ∃ i j, Z l i j = z) (2*(W*Real.log 2)) ∧
    ∀ (τ : F →ₐ[ℚ] ℂ) l, right l → ∀ i j, ‖τ (Z l i j)‖ ≤ (2:ℝ)^W := by
  obtain ⟨_,ha,J,hJ,hcost,hclear⟩ := hrate
  refine ⟨?_,fun τ l _ => ha τ.toRingHom l⟩
  refine (ideal_joint_envelope J hJ (fun z => ∃ l, right l ∧ ∃ i j, Z l i j = z)
    ?_ (fun _ => W*Real.log 2) (fun _ => mul_nonneg hW (Real.log_nonneg (by norm_num))) ?_).mono
      (fun _ h => h) ?_
  · rintro _ ⟨l,_,i,j,rfl⟩
    exact hclear l i j
  · rintro v _ ⟨l,_,i,j,rfl⟩
    rw [mul_comm W, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact ha v.embedding l i j
  · rw [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, two_mul]
    exact add_le_add_left hcost _

end Q484.Upper
