import Q484.TraceFull.Two
import Q484.Tensor.RoundedWords
import Q484.Smooth.IdealNorm

namespace Q484.CompareFull
open Q484.Smooth Q484.Tensor Q484.TraceFull
open scoped NumberField

variable {F T X Y : Type} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (places : Finset (Ideal (𝓞 F)))
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (indices : Finset ℕ) (coeff : T → ℕ → F) (corr : T → Matrix X X F)
    (out : Matrix Y X F) (input : Matrix X Y F) {bits : ℕ} {a : ℝ}
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (coeff t k))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (corr t i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))

include hover hnorm hint hunit hw hc ho hi

theorem principalPadicBits (hbits : (bits:ℝ)*2 ≤ a) :
    (∀ v i j, ‖embed v (out i j)‖ ≤ (2:ℝ)^a) ∧
    (∀ v i j, ‖embed v (input i j)‖ ≤ (2:ℝ)^a) ∧
    (∀ v t k, k ∈ indices → ‖embed v (coeff t k)‖ ≤ (2:ℝ)^a) ∧
    (∀ v t i j, ‖embed v (corr t i j)‖ ≤ (2:ℝ)^a) := by
  let D := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
  have hle : D^2 ≤ D := by rw [sq]; exact Ideal.mul_le_left
  have bound (v : ↥places) {x : F} (hx : IdealClears (D^2) x) :
      ‖embed v x‖ ≤ (2:ℝ)^a := by
    have ht := two_norm p (bits*2) places K embed hover hnorm hunit v
    rw [map_pow, norm_pow, Real.rpow_neg (by norm_num)] at ht
    have hden : 1 ≤ ‖embed v (2:F)‖^(bits*2) * (2:ℝ)^a := by
      have h₂ : (2:ℝ)^((bits*2:ℕ):ℝ) ≤ (2:ℝ)^a :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hbits)
      refine le_trans ?_ (mul_le_mul ht h₂ (by positivity) (by positivity))
      exact (inv_mul_cancel₀ (by positivity : (2:ℝ)^((bits*2:ℕ):ℝ) ≠ 0)).symm.le
    apply rounded_scalar (embed v) (hint v) hden
    rw [pow_mul, Nat.cast_pow]
    unfold D at hx
    rw [Ideal.span_singleton_pow] at hx
    simpa only [Nat.cast_pow] using hx
  exact ⟨fun v i j => bound v ((ho i j).restrict hle),
    fun v i j => bound v ((hi i j).restrict hle),
    fun v t k _ => bound v ((hw t k).restrict hle),
    fun v t i j => bound v (hc t i j)⟩

theorem principalPadic {U : ℕ} {G : Ideal (𝓞 F)} (hU : 1 ≤ U)
    (hheight : normalizedLogNorm G / Real.log 2 + ((bits*(8*U):ℕ):ℝ) ≤ a) :
    (∀ v i j, ‖embed v (out i j)‖ ≤ (2:ℝ)^a) ∧
    (∀ v i j, ‖embed v (input i j)‖ ≤ (2:ℝ)^a) ∧
    (∀ v t k, k ∈ indices → ‖embed v (coeff t k)‖ ≤ (2:ℝ)^a) ∧
    (∀ v t i j, ‖embed v (corr t i j)‖ ≤ (2:ℝ)^a) := by
  have hlog : 0 ≤ Real.log (Ideal.absNorm G : ℝ) := by
    rcases Nat.eq_zero_or_pos (Ideal.absNorm G) with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm G from h))
  have hpos : 0 ≤ normalizedLogNorm G / Real.log 2 :=
    div_nonneg (div_nonneg hlog (Nat.cast_nonneg _)) (Real.log_pos (by norm_num)).le
  apply principalPadicBits p places K embed hover hnorm hint hunit indices coeff corr
    out input hw hc ho hi
  refine le_trans ?_ ((le_add_of_nonneg_left hpos).trans hheight)
  exact_mod_cast Nat.mul_le_mul_left bits (show 2 ≤ 8*U by omega)

end Q484.CompareFull
