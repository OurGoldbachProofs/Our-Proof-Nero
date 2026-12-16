import Q484.HeightGrid.MarkWord
import Q484.Smooth.Ideal

namespace Q484.HeightGrid
open MvPolynomial NumberField
open scoped Classical
noncomputable section

variable {I J F K X Y : Type} [Field F] [NormedField K] [Nonempty (MarkParam I J)]

def MarkSeries.constant (a : F) : MarkSeries I J F Unit where
  terms h := if h = 0 then {()} else ∅
  jet _ _ := C a
  index _ _ _ := Classical.arbitrary (MarkParam I J)

theorem MarkSeries.constant_layer (c : I → F) (a : F) (h : ℕ) :
    (MarkSeries.constant (J := J) a).layer c h =
      if h = 0 then C a else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [MarkSeries.layer, markedLayer, MarkSeries.constant]
  · simp [MarkSeries.layer, markedLayer, MarkSeries.constant, hh]

variable [NumberField F]

theorem MarkSeries.constant_integral (c : I → F) (a : F)
    {base N factor cut deg jet u v : ℕ} (hu : u ≤ deg+jet) (hv : v ≤ deg+jet)
    (hint : ∃ z : 𝓞 F, ((base^u*N^v : ℕ) : F) * a = algebraMap (𝓞 F) F z) :
    (MarkSeries.constant (J := J) a).layerIntegral c base N factor cut deg jet := by
  intro h _ b hb
  have hh : h = 0 := by
    by_contra hn
    simp [MarkSeries.constant, hn] at hb
  subst h
  refine ⟨[], 0, u, v, by simp, by simp, Nat.zero_le _, by simpa using hu,
    by simpa using hv, ?_⟩
  obtain ⟨z,hz⟩ := hint
  refine ⟨C z, ?_⟩
  simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.factorial_zero, mul_one,
    MarkSeries.term, MarkSeries.constant, Finset.univ_eq_empty, Finset.prod_empty,
    map_C, ← map_mul, hz]

theorem MatrixExpansion.constant (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (σ : F →+* K) (hφ : ∀ x, φ (C x) = σ x)
    (M : Matrix X Y F) {base N factor cut deg jet u v : ℕ} {B : ℝ}
    (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hB : 0 ≤ B)
    (hint : ∀ i j, ∃ z : 𝓞 F, ((base^u*N^v : ℕ) : F) * M i j = algebraMap (𝓞 F) F z)
    (hnorm : ∀ i j, ‖σ (M i j)‖ ≤ B) :
    MatrixExpansion c φ R base N factor cut deg jet B (M.map σ) := by
  refine ⟨Unit, fun i j => MarkSeries.constant (M i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine (hasSum_ite_eq (0 : ℕ) ((M.map σ) i j)).congr_fun ?_
    intro h
    by_cases hh : h = 0 <;> simp [MarkSeries.constant_layer, hh, hφ]
  · intro i j h
    rw [MarkSeries.constant_layer]
    by_cases hh : h = 0
    · simpa [hh, hφ] using hnorm i j
    · rw [if_neg hh, map_zero, norm_zero]
      positivity
  · intro i j h b hb
    have hh : h = 0 := by
      by_contra hn
      simp [MarkSeries.constant, hn] at hb
    subst h
    simpa [MarkSeries.constant, hφ] using hnorm i j
  · intro i j h _ b _
    simp [MarkSeries.constant]
  · exact fun i j => MarkSeries.constant_integral c (M i j) hu hv (hint i j)

theorem MatrixExpansion.constant_of_ideal (c : I → F)
    (φ : MvPolynomial (MarkParam I J) F →+* K) (R : MarkParam I J → ℝ)
    (σ : F →+* K) (hφ : ∀ x, φ (C x) = σ x)
    (M : Matrix X Y F) {base N factor cut deg jet u v : ℕ} {B : ℝ}
    (hu : u ≤ deg+jet) (hv : v ≤ deg+jet) (hB : 0 ≤ B)
    {D : Ideal (𝓞 F)} (hD : ((base^u*N^v : ℕ) : 𝓞 F) ∈ D)
    (hint : ∀ i j, Q484.Smooth.IdealClears D (M i j))
    (hnorm : ∀ i j, ‖σ (M i j)‖ ≤ B) :
    MatrixExpansion c φ R base N factor cut deg jet B (M.map σ) := by
  refine MatrixExpansion.constant c φ R σ hφ M hu hv hB ?_ hnorm
  intro i j
  simpa only [map_natCast] using hint i j _ hD

end
end Q484.HeightGrid
