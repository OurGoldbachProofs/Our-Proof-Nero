import Q484.Criterion.LocalCRT

namespace Q484.Criterion
open NumberField Q484.Spectral
open scoped nonZeroDivisors

variable {F L : Type} [Field F] [NumberField F]

/-- The cleared ideal contains (2^q b) times a global sample denominator.
The local hypothesis says that its localization is contained in the
requested lattice. -/
theorem split_modulus (q : ℕ) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (D : ∀ m : Ideal (RingOfIntegers F), Ideal (RingOfIntegers F) → L → Submodule (R m) F)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (clear : ∀ v ∈ s, ∀ i : L, ∀ b : (RingOfIntegers F)⁰,
      ∃ H : Ideal (RingOfIntegers F), H ≠ 0 ∧
        ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ x u : RingOfIntegers F,
          u ∉ m → x * u ∈ H → localMultiple (2 ^ q) (D m v i : Set F)
            (algebraMap (RingOfIntegers F) F x / algebraMap (RingOfIntegers F) F b.val)) :
    ∀ v ∈ s, ∀ i : L, ∀ b : (RingOfIntegers F)⁰,
      ∃ I J : Ideal (RingOfIntegers F), I ⊔ J = ⊤ ∧
        (∀ x ∈ I, localMultiple (2 ^ q) (D v v i : Set F)
          (algebraMap (RingOfIntegers F) F x / algebraMap (RingOfIntegers F) F b.val)) ∧
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → v ≠ m → ∀ y ∈ J,
          localMultiple (2 ^ q) (D m v i : Set F)
            (algebraMap (RingOfIntegers F) F y / algebraMap (RingOfIntegers F) F b.val)) := by
  intro v hv i b
  obtain ⟨H,hH,hclear⟩ := clear v hv i b
  have hmax := hs v hv
  have hn : ¬ IsUnit v := fun h => hmax.ne_top (Ideal.isUnit_iff.mp h)
  obtain ⟨J,he,hnd⟩ := (FiniteMultiplicity.of_not_isUnit hn hH).exists_eq_pow_mul_and_not_dvd
  have hj : ¬ J ≤ v := fun h => hnd (Ideal.dvd_iff_le.mpr h)
  have hsup : v ⊔ J = ⊤ := by
    by_contra h
    exact hj (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
  refine ⟨v ^ multiplicity v H, J, Ideal.pow_sup_eq_top hsup, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,hu,huv⟩ := not_forall.mp (show ¬ ∀ u, u ∈ J → u ∈ v from hj) |>.imp (fun _ h => not_imp.mp h)
    apply hclear v hmax x u huv
    rw [he]
    exact Ideal.mul_mem_mul hx hu
  · intro m hm hne y hy
    have hnot : ¬ v ≤ m := fun h => hne (hmax.eq_of_le hm.ne_top h)
    obtain ⟨u,hu,hum⟩ := not_forall.mp (show ¬ ∀ u, u ∈ v → u ∈ m from hnot) |>.imp (fun _ h => not_imp.mp h)
    apply hclear m hm y (u ^ multiplicity v H)
    · exact fun h => hum (hm.isPrime.mem_of_pow_mem _ h)
    · rw [mul_comm y]
      apply (show v ^ multiplicity v H * J ≤ H from he.symm.le)
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) hy

/-- A single nonzero global denominator element for each sample suffices.
Its multiples by fractions integral at m belong to the local lattice. -/
theorem clear_sample_modulus (q : ℕ) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (D : ∀ m : Ideal (RingOfIntegers F), Ideal (RingOfIntegers F) → L → Submodule (R m) F)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (den : ∀ v ∈ s, ∀ i : L, ∃ a : RingOfIntegers F, a ≠ 0 ∧
      ∀ m : Ideal (RingOfIntegers F), m.IsMaximal →
        algebraMap (RingOfIntegers F) F a ∈ D m v i) :
    ∀ v ∈ s, ∀ i : L, ∀ b : (RingOfIntegers F)⁰,
      ∃ H : Ideal (RingOfIntegers F), H ≠ 0 ∧
        ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ x u : RingOfIntegers F,
          u ∉ m → x * u ∈ H → localMultiple (2 ^ q) (D m v i : Set F)
            (algebraMap (RingOfIntegers F) F x / algebraMap (RingOfIntegers F) F b.val) := by
  intro v hv i b
  obtain ⟨a,ha,hmem⟩ := den v hv i
  let φ := algebraMap (RingOfIntegers F) F
  have hb : φ b.val ≠ 0 := (IsLocalization.map_units F b).ne_zero
  have hb' : b.val ≠ 0 := fun h => hb (by rw [h, map_zero])
  refine ⟨Ideal.span {2 ^ q * b.val * a}, ?_, ?_⟩
  · change Ideal.span _ ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hb') ha
  intro m hm x u hu hx
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hx
  have hu' : φ u ≠ 0 := by
    intro h
    apply hu
    rw [show u = 0 from IsFractionRing.injective (RingOfIntegers F) F
      (h.trans (map_zero φ).symm)]
    exact m.zero_mem
  refine ⟨φ z / φ u * φ a, (D m v i).smul_mem (⟨_, loc m hm z u hu⟩ : R m)
    (hmem m hm), ?_⟩
  change φ x / φ b.val = 2 ^ q * (φ z / φ u * φ a)
  have he := congrArg φ hz
  simp only [map_mul, map_pow, map_ofNat] at he
  field_simp
  linear_combination he

end Q484.Criterion




