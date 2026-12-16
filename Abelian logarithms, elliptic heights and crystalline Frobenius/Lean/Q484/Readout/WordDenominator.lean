import Q484.Readout.AlgebraicJet
import Q484.Readout.JetClears

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

variable {F R : Type} [Field F] [NumberField F] {d B : ℕ}

theorem algebraicJet_clears (D : Fin d → R → R) (ev : R → F) (s : R)
    {I J : Ideal (𝓞 F)}
    (hw : ∀ n : ℕ, n ≤ B → ∀ a : Fin n → Fin d,
      IdealClears (I * J ^ n) (ev (wordDeriv D a s) / (n.factorial : F))) :
    JetClears I J 1 B (algebraicJet D ev s) := by
  intro k hk
  rw [pow_one]
  unfold algebraicJet wordCoefficient
  apply IdealClears.sum
  intro a _
  split
  · exact (hw _ hk a).restrict Ideal.mul_le_left
  · intro x _
    exact ⟨0, by simp⟩

theorem algebraicJet_clears_direct (D : Fin d → R → R) (ev : R → F) (s : R)
    {I J₀ : Ideal (𝓞 F)}
    (hw : ∀ n : ℕ, n ≤ B → ∀ a : Fin n → Fin d,
      IdealClears (I * J₀ ^ n) (ev (wordDeriv D a s))) :
    JetClears I J₀ 1 B (algebraicJet D ev s) := by
  have hf (n : ℕ) : IdealClears (Ideal.span {(n.factorial : 𝓞 F)}) (n.factorial : F)⁻¹ := by
    apply idealClears_natCast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    exact (integralClosure ℤ F).toSubring.one_mem
  intro k hk
  rw [pow_one]
  unfold algebraicJet wordCoefficient
  apply IdealClears.sum
  intro a _
  split
  · simp only [div_eq_mul_inv]
    exact (hw _ hk a).mul (hf _)
  · intro x _
    exact ⟨0, by simp⟩

theorem algebraicJet_clears_mul (D : Fin d → R → R) (ev : R → F) (s : R)
    {I J₀ P : Ideal (𝓞 F)}
    (hw : ∀ n : ℕ, n ≤ B → ∀ a : Fin n → Fin d,
      IdealClears (I * J₀ ^ n) (ev (wordDeriv D a s)))
    (hp : ∀ n : ℕ, n ≤ B → IdealClears (P ^ n) (n.factorial : F)⁻¹) :
    JetClears I (J₀ * P) 1 B (algebraicJet D ev s) := by
  apply algebraicJet_clears
  intro n hn a
  rw [mul_pow, ← mul_assoc, div_eq_mul_inv]
  exact (hw n hn a).mul (hp n hn)

theorem factorial_clears_pow {c n : ℕ} (hc : n.factorial ∣ c ^ n) :
    IdealClears (Ideal.span {(c : 𝓞 F)} ^ n) (n.factorial : F)⁻¹ := by
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow]
  obtain ⟨b, hb⟩ := hc
  rw [hb]
  apply idealClears_natCast
  have hn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.cast_mul, mul_comm (n.factorial : F), mul_assoc, mul_inv_cancel₀ hn, mul_one]
  let S := (integralClosure ℤ F).toSubring
  have h : b • (1 : F) ∈ S := S.toAddSubgroup.nsmul_mem S.one_mem b
  simpa only [nsmul_eq_mul, mul_one] using h

theorem algebraicJet_clears_factorial (D : Fin d → R → R) (ev : R → F) (s : R)
    {I J₀ : Ideal (𝓞 F)} {c : ℕ}
    (hw : ∀ n : ℕ, n ≤ B → ∀ a : Fin n → Fin d,
      IdealClears (I * J₀ ^ n) (ev (wordDeriv D a s)))
    (hc : ∀ n : ℕ, n ≤ B → n.factorial ∣ c ^ n) :
    JetClears I (J₀ * Ideal.span {(c : 𝓞 F)}) 1 B (algebraicJet D ev s) :=
  algebraicJet_clears_mul D ev s hw fun n hn => factorial_clears_pow (hc n hn)

end Q484.Readout



