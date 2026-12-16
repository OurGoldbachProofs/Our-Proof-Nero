import Q484.Tensor.WordEval

namespace Q484.Tensor
open Q484.Smooth MvPolynomial
open scoped NumberField

variable {I J K V : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem wordClearScale (d : K) (L : List (Matrix I I K)) (E : Matrix I J K)
    {t : ℕ} (i : Fin t → I) (j : Fin t → J) :
    pathTensor (L.prod * (d • E)) i j = d ^ t * pathTensor (L.prod * E) i j := by
  rw [Matrix.mul_smul]
  simp [pathTensor, Finset.prod_mul_distrib]

theorem wordClearSample (d : K) (L : List (Matrix I I (MvPolynomial V K)))
    (D : Matrix I J (MvPolynomial V K)) (x : V → K)
    {t : ℕ} (i : Fin t → I) (j : Fin t → J) :
    pathTensor ((L.prod * ((C d : MvPolynomial V K) • D)).map (eval x)) i j =
      d ^ t * pathTensor ((L.prod * D).map (eval x)) i j := by
  rw [Matrix.mul_smul]
  simp [pathTensor, Finset.prod_mul_distrib]

variable [NumberField K]

/-- Clearing the unpowered chain once suffices. At every prime the
scaled tensor belongs to the indicated ring by localization at 1. -/
theorem wordClearHint {α : Type*} (den : α → Ideal (𝓞 K)) (r : Finset α)
    (L : List (Matrix I I K)) (E : Matrix I J K) (n : ℕ)
    (hlen : L.length + 1 ≤ n)
    (he : ∀ i j, ∃ a ∈ r, IdealClears (den a) (E i j))
    (hl : ∀ M ∈ L, ∀ i j, ∃ a ∈ r, IdealClears (den a) (M i j))
    (d : 𝓞 K) (hd : d ∈ (∏ a ∈ r, den a) ^ n)
    (R : Ideal (𝓞 K) → Subring K)
    (loc : ∀ m : Ideal (𝓞 K), m.IsMaximal → ∀ z u : 𝓞 K,
      u ∉ m → algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K u ∈ R m)
    (s : Finset (Ideal (𝓞 K))) (t : ℕ) :
    ∀ m : Ideal (𝓞 K), m.IsMaximal → m ∉ s → ∀ ij : (Fin t → I) × (Fin t → J),
      pathTensor (L.prod * (algebraMap (𝓞 K) K d • E)) ij.1 ij.2 ∈ R m := by
  intro m hm _ ij
  rw [Matrix.mul_smul]
  simp only [pathTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  apply Subring.prod_mem
  intro k _
  obtain ⟨b, hb⟩ := pathEntry_clear den r E (ij.2 k) L (ij.1 k) n hlen
    (fun a => he a (ij.2 k)) hl d hd
  rw [hb]
  have h1 : (1 : 𝓞 K) ∉ m := by
    intro h
    apply hm.ne_top
    apply top_unique
    intro z _
    simpa using m.mul_mem_left z h
  simpa using loc m hm b 1 h1

omit [NumberField K] in
theorem wordClearNonzero {α : Type*} (den : α → Ideal (𝓞 K)) (r : Finset α)
    (hne : ∀ a ∈ r, den a ≠ ⊥) (n : ℕ) :
    ∃ d : 𝓞 K, d ∈ (∏ a ∈ r, den a) ^ n ∧ d ≠ 0 := by
  have h : (∏ a ∈ r, den a) ^ n ≠ (0 : Ideal (𝓞 K)) :=
    pow_ne_zero n (Finset.prod_ne_zero_iff.mpr hne)
  exact Submodule.exists_mem_ne_zero_of_ne_bot h

end Q484.Tensor


