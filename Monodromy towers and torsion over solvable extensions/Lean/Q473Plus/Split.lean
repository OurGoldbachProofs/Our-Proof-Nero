import Q473Plus.Primary

namespace Q473Plus
variable {A : Type*} [AddCommGroup A] {P : Type*} [Fintype P]
variable (prime : P → ℕ)

theorem primarySum_surjective (tor : ∀ x : A, 0 < addOrderOf x)
    (support : ∀ p : ℕ, p.Prime → (∃ y : A, p • y = 0 ∧ y ≠ 0) → ∃ i, prime i = p) :
    Function.Surjective (primarySum (A := A) prime) := by
  classical
  intro x
  let R := (primarySum (A := A) prime).range
  let q := QuotientAddGroup.mk' R
  suffices h : q x = 0 from (QuotientAddGroup.eq_zero_iff _).mp h
  by_contra h
  have hne : addOrderOf (q x) ≠ 1 := by
    intro he
    have hz := addOrderOf_nsmul_eq_zero (q x)
    rw [he, one_smul] at hz
    exact h hz
  let p := (addOrderOf (q x)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hd : p ∣ addOrderOf (q x) := Nat.minFac_dvd _
  have hd' : addOrderOf (q x) ∣ addOrderOf x := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨i, hi⟩ := support p hp (primeWitness hp (hd.trans hd') (tor x))
  let m := (addOrderOf x).divMaxPow p
  have ht : m • x ∈ primaryPart A (prime i) := by
    rw [hi]
    refine ⟨padicValNat p (addOrderOf x), ?_⟩
    rw [← mul_smul, Nat.mul_comm, Nat.divMaxPow_mul_pow_padicValNat, addOrderOf_nsmul_eq_zero]
  have hm : m • x ∈ R := by
    refine ⟨Pi.single i ⟨m • x, ht⟩, ?_⟩
    change ∑ j, ((Pi.single i (⟨m • x, ht⟩ : primaryPart A (prime i)) :
      ∀ j, primaryPart A (prime j)) j).val = m • x
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  exact Nat.not_dvd_divMaxPow hp.one_lt (tor x).ne'
    (hd.trans (addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hm)))

end Q473Plus

namespace Q473Plus
variable {A : Type*} [AddCommGroup A] {P : Type*} [Fintype P]
variable (prime : P → ℕ)

def primaryLayers (F : ℕ → AddSubgroup A) (i : P) (h : ℕ) :
    AddSubgroup (primaryPart A (prime i)) :=
  (F h).comap (primaryPart A (prime i)).subtype

theorem primarySum_injective (hp : ∀ i, (prime i).Prime) (inj : Function.Injective prime) :
    Function.Injective (primarySum (A := A) prime) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  exact Subtype.ext (detectComponent prime hp inj x ⊥ hx i)

noncomputable def decompose (hp : ∀ i, (prime i).Prime) (inj : Function.Injective prime)
    (tor : ∀ x : A, 0 < addOrderOf x)
    (support : ∀ p : ℕ, p.Prime → (∃ y : A, p • y = 0 ∧ y ≠ 0) → ∃ i, prime i = p)
    (F : ℕ → AddSubgroup A) :
    FilteredEquiv F (productLayers (primaryLayers prime F)) := by
  apply FilteredEquiv.symm
  refine ⟨AddEquiv.ofBijective (primarySum prime)
    ⟨primarySum_injective prime hp inj, primarySum_surjective prime tor support⟩, ?_⟩
  intro h x
  constructor
  · exact fun hx i => detectComponent prime hp inj x (F h) hx i
  · exact fun hx => (F h).sum_mem (fun i _ => hx i)

end Q473Plus
