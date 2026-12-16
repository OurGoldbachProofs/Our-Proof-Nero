import Q484.Tensor.WordMap
import Q484.Smooth.Family
import Q484.Criterion.SampleDenominator
import Q484.Readout.DiscCover
import Q484.Readout.NormInclusion

namespace Q484.Tensor
open NumberField Q484.Smooth Q484.Readout Q484.Criterion

variable {K I J W U α : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]

/-- Lines 810–818. The scalar weight and the endpoint cost one factor each. -/
theorem weightedWords_clear (den : α → Ideal (𝓞 K)) (a : Finset α)
    (s : Finset W) (w : W → K) (c : Matrix I J K) (letters : W → List U)
    (A : U → Matrix I I K) (E : W → Matrix I J K) (n : ℕ)
    (hl : ∀ k ∈ s, (letters k).length ≤ n)
    (hw : ∀ k ∈ s, ∃ r ∈ a, IdealClears (den r) (w k))
    (hc : ∀ i j, ∃ r ∈ a, IdealClears (den r) (c i j))
    (ha : ∀ u i j, ∃ r ∈ a, IdealClears (den r) (A u i j))
    (he : ∀ k ∈ s, ∀ i j, ∃ r ∈ a, IdealClears (den r) (E k i j))
    (i : I) (j : J) :
    IdealClears ((∏ r ∈ a, den r) ^ (n + 2)) (weightedWords s w c letters A E i j) := by
  classical
  have base : ∀ x : K, (∃ r ∈ a, IdealClears (den r) x) →
      IdealClears (∏ r ∈ a, den r) x := by
    rintro x ⟨r, hr, hx⟩
    apply hx.restrict
    rw [← Finset.mul_prod_erase a den hr]
    exact Ideal.mul_le_left
  have hsum : IdealClears ((∏ r ∈ a, den r) ^ (n + 2))
      (∑ k ∈ s, w k * (((letters k).map A).prod * E k) i j) := by
    refine IdealClears.sum fun k hk => ?_
    rw [pow_succ']
    apply (base _ (hw k hk)).mul
    refine pathEntry_clear den a (E k) j ((letters k).map A) i (n + 1)
      (by simpa using hl k hk) (fun b => he k hk b j) ?_
    intro M hM b d
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hM
    exact ha u b d
  intro z hz
  have hz' : z ∈ ∏ r ∈ a, den r := by
    rw [pow_succ'] at hz
    exact Ideal.mul_le_left hz
  obtain ⟨b,hb⟩ := base _ (hc i j) z hz'
  obtain ⟨d,hd⟩ := hsum z hz
  exact ⟨b+d, by rw [weightedWords, Matrix.of_apply, mul_add, hb, hd, map_add]⟩

/-- Simultaneous local lattice membership and global fractional norm bound
for any indexing of the cleared entries, including all samples at one place. -/
theorem wordDenominator_bounds {B : Type} (T : B → K) (ht : ∃ b, T b ≠ 0)
    (den : α → Ideal (𝓞 K)) (a : Finset α) (n : ℕ) (hne : ∀ r ∈ a, den r ≠ ⊥)
    (h : ∀ b, IdealClears ((∏ r ∈ a, den r) ^ (n + 2)) (T b)) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      normalizedLogNorm D = ((n + 2 : ℕ) : ℝ) * ∑ r ∈ a, normalizedLogNorm (den r) ∧
      (∀ R : Subring K, (∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ R) →
        ∀ z ∈ D, algebraMap (𝓞 K) K z ∈ sampleDenominator R T) ∧
      FractionalIdeal.absNorm (shiftFraction 0 T ht) ≤ (Ideal.absNorm D : ℚ) := by
  let D := (∏ r ∈ a, den r) ^ (n + 2)
  have hD : D ≠ ⊥ := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr hne)
  refine ⟨D, hD, normalizedLogNorm_prod_pow den a _ hne, ?_, ?_⟩
  · intro R hR z hz b
    obtain ⟨y, hy⟩ := h b z hz
    rw [hy]
    exact hR y
  · rw [← FractionalIdeal.coeIdeal_absNorm (K := K)]
    apply fractional_absNorm_antitone (FractionalIdeal.coeIdeal_ne_zero.mpr hD)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hz
    change algebraMap (𝓞 K) K y ∈ shiftIdeal 0 T
    rw [mem_shiftIdeal]
    intro b
    simpa only [pow_zero, one_mul] using h b y hy

end Q484.Tensor
