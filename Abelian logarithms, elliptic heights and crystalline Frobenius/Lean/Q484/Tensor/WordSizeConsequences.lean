import Q484.Tensor.SampledScale
import Q484.Smooth.IdealNorm

namespace Q484.Tensor
open Filter Q484.Scales Q484.Smooth
open scoped NumberField

theorem wordScaleMono {m₂ : ℕ} {P R c' C' : ℝ}
    (hm : (m₂:ℝ) ≤ P) (hR : 2 ≤ R) (hC : c' ≤ C') :
    (m₂:ℝ)*R^c' ≤ P*R^C' :=
  mul_le_mul hm (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) hC)
    (Real.rpow_nonneg (by linarith) _) ((Nat.cast_nonneg _).trans hm)

theorem wordSizeConsequences {m₂ U r D wave : ℕ} {R E c' : ℝ}
    (Z n P₀ M : ℕ)
    (hr₁ : r ≤ D / (8*U^500))
    (hbits : ((P₀+U+(2*U+2*M+(U+(U/2+Z+1)*n+1)+1)+4:ℕ):ℝ) ≤ (m₂:ℝ)*R^(E+1))
    (hwave : wave ≤ 2^U) (hd : D ≤ 2^(U/2)) (hR : 2 ≤ R) (hc : E+1 ≤ c') :
    let T₀ := U+(U/2+Z+1)*n+1
    let bits := P₀+U+(2*U+2*M+T₀+1)+4
    let B₀ := (2:ℝ)^((U/2+Z+1)*n)
    (U:ℝ) ≤ (m₂:ℝ)*R^c' ∧ (M:ℝ) ≤ (m₂:ℝ)*R^c' ∧
    (T₀:ℝ) ≤ (m₂:ℝ)*R^c' ∧ (bits:ℝ) ≤ (m₂:ℝ)*R^c' ∧
    1 ≤ bits ∧ r ≤ 2^U ∧ 0 ≤ B₀ ∧ (wave:ℝ)*B₀ ≤ 2^T₀ := by
  intro T₀ bits B₀
  have hb : (bits:ℝ) ≤ (m₂:ℝ)*R^c' := hbits.trans (wordScaleMono le_rfl hR hc)
  have bound (j : ℕ) (hj : j ≤ bits) : (j:ℝ) ≤ (m₂:ℝ)*R^c' :=
    (Nat.cast_le.mpr hj).trans hb
  refine ⟨bound U (by unfold bits; omega), bound M (by unfold bits; omega),
    bound T₀ (by unfold bits; omega), hb, by unfold bits; omega,
    hr₁.trans ((Nat.div_le_self _ _).trans
      (hd.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)))), ?_, ?_⟩
  · unfold B₀
    positivity
  · have hw : (wave:ℝ) ≤ 2^U := by exact_mod_cast hwave
    unfold B₀ T₀
    rw [pow_succ, pow_add]
    exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))

theorem wordIdealBound {F : Type} [Field F] [NumberField F] {m₂ n : ℕ}
    {R E c' : ℝ} (J : Ideal (𝓞 F)) (hR : 2 ≤ R) (hc : E+1 ≤ c')
    (hn : (n:ℝ) ≤ R * Real.log 2)
    (hJ : normalizedLogNorm J ≤ (m₂:ℝ)*R^E) :
    normalizedLogNorm (J^n) ≤ (m₂:ℝ)*R^c' * Real.log 2 := by
  have he : normalizedLogNorm (J^n) = (n:ℝ) * normalizedLogNorm J := by
    unfold normalizedLogNorm
    rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  have hr : 0 < R := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [he]
  calc
    _ ≤ (n:ℝ)*((m₂:ℝ)*R^E) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ (R * Real.log 2)*((m₂:ℝ)*R^E) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (m₂:ℝ)*R^(E+1)*Real.log 2 := by rw [Real.rpow_add hr, Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (wordScaleMono le_rfl hR hc) hl.le

theorem wordIdealEventually {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (k : ℕ) {E c' : ℝ} (hc : E+1 ≤ c') :
    ∀ᶠ i in atTop, ∀ {F : Type} [Field F] [NumberField F] (J : Ideal (𝓞 F)),
      normalizedLogNorm J ≤ (seq i:ℝ)*smoothR (seq i)^E →
      normalizedLogNorm (J^(k*(3*2^k))) ≤ (seq i:ℝ)*smoothR (seq i)^c' * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htop := smooth_top.comp scale.m_top
  filter_upwards [htop.eventually (eventually_ge_atTop 2),
    htop.eventually (eventually_ge_atTop (((k*(3*2^k):ℕ):ℝ)/Real.log 2))] with i hR hn
  intro F _ _ J hJ
  exact wordIdealBound J hR hc ((div_le_iff₀ hl).mp hn) hJ

end Q484.Tensor
