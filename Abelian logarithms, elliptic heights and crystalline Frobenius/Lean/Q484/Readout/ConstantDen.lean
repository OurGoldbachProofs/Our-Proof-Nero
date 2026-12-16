import Q484.Criterion.CommonDenominator
import Q484.Smooth.Principal

namespace Q484.Readout
open NumberField Q484.Smooth

theorem constantDen {K ρ ι : Type} [Field K] [NumberField K] [Fintype ι]
    (P : ι → MvPolynomial ρ K) :
    ∃ c : ℕ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L]
      (i : ι) (m : ρ →₀ ℕ), m ∈ (P i).support →
      IdealClears (Ideal.span {(c : 𝓞 L)}) (algebraMap K L ((P i).coeff m)) := by
  classical
  obtain ⟨a,ha,h⟩ := Q484.Criterion.common_denominator
    (fun t : Σ i : ι, ↥(P i).support => (P t.1).coeff t.2.val)
  let I : Ideal (𝓞 K) := Ideal.span {a}
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp
    (show (I.absNorm : 𝓞 K) ∈ Ideal.span {a} from Ideal.absNorm_mem I)
  have hm := congrArg (algebraMap (𝓞 K) K) hd
  rw [map_natCast, map_mul] at hm
  refine ⟨I.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI), ?_⟩
  intro L _ _ _ i m hmem
  obtain ⟨b,hb⟩ := h ⟨i,⟨m,hmem⟩⟩
  change algebraMap (𝓞 K) K a * (P i).coeff m = algebraMap (𝓞 K) K b at hb
  have hint : IsIntegral ℤ ((I.absNorm : K) * (P i).coeff m) := by
    rw [hm, mul_comm _ (algebraMap (𝓞 K) K d), mul_assoc, hb, ← map_mul]
    exact RingOfIntegers.isIntegral_coe _
  have he : IsIntegral ℤ (algebraMap K L ((I.absNorm : K) * (P i).coeff m)) :=
    IsIntegral.map (IsScalarTower.toAlgHom ℤ K L) hint
  rw [map_mul, map_natCast] at he
  exact idealClears_natCast he

end Q484.Readout
