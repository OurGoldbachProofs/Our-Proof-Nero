import Q484.Criterion.LocalData

namespace Q484.Criterion
open NumberField Q484.Spectral
open scoped nonZeroDivisors

variable {F L : Type} [Field F] [NumberField F]

/-- Split the cleared modulus into its factor at v and its complementary
factor. Only the two localized inclusions are needed. -/
theorem finite_grid_lifts (q : ℕ) (ξ : F) (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (D : ∀ m : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R m) F)
    (splitModulus : ∀ v ∈ s, ∀ i : L, ∀ b : (RingOfIntegers F)⁰,
      ∃ I J : Ideal (RingOfIntegers F), I ⊔ J = ⊤ ∧
        (∀ x ∈ I, localMultiple (2 ^ q) (D v v i : Set F)
          (algebraMap (RingOfIntegers F) F x / algebraMap (RingOfIntegers F) F b.val)) ∧
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → v ≠ m → ∀ y ∈ J,
          localMultiple (2 ^ q) (D m v i : Set F)
            (algebraMap (RingOfIntegers F) F y / algebraMap (RingOfIntegers F) F b.val)))
    (c : Ideal (RingOfIntegers F) → L → F) :
    ∃ lift : Ideal (RingOfIntegers F) → L → F,
      (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
        localMultiple (2 ^ q) (D m v i : Set F) (lift v i)) ∧
      (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
        localMultiple (2 ^ q) (D m m i : Set F) (ξ * c m i - lift m i)) := by
  classical
  have each : ∀ v ∈ s, ∀ i : L, ∃ z : F,
      localMultiple (2 ^ q) (D v v i : Set F) (ξ * c v i - z) ∧
      ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → v ≠ m →
        localMultiple (2 ^ q) (D m v i : Set F) z := by
    intro v hv i
    obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (RingOfIntegers F)⁰ (ξ * c v i)
    let φ := algebraMap (RingOfIntegers F) F
    change ξ * c v i * φ b.val = φ a at hab
    have hb : φ b.val ≠ 0 := (IsLocalization.map_units F b).ne_zero
    obtain ⟨I,J,hIJ,hI,hJ⟩ := splitModulus v hv i b
    have ha : a ∈ I ⊔ J := by rw [hIJ]; exact Submodule.mem_top
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp ha
    refine ⟨φ y / φ b.val, ?_, fun m hm hne => hJ m hm hne y hy⟩
    have eq : ξ * c v i - φ y / φ b.val = φ x / φ b.val := by
      rw [(eq_div_iff hb).mpr hab, ← sub_div, ← hxy, map_add, add_sub_cancel_right]
    rw [eq]
    exact hI x hx
  choose z hz using each
  refine ⟨fun v i => if h : v ∈ s then z v h i else 0, ?_, ?_⟩
  · intro m hm v hv hne i
    simp only [dite_eq_left hv]
    exact (hz v hv i).2 m hm hne
  · intro m hm _ i
    simp only [dite_eq_left hm]
    exact (hz m hm i).1

/-- Simultaneously impose the other finitely many denominator conditions. -/
theorem split_finite_modulus {O : Type} [CommRing O] (I : Ideal O)
    (U : Finset (Ideal O)) (h : ∀ m ∈ U, I ⊔ m = ⊤) :
    ∃ J : Ideal O, I ⊔ J = ⊤ ∧ ∀ m ∈ U, J ≤ m := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | @insert m U hm ih =>
    obtain ⟨J,hJ,hsub⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨m ⊓ J, ?_, ?_⟩
    · have hm1 : (1 : O) ∈ I ⊔ m := by rw [h m (Finset.mem_insert_self _ _)]; simp
      have hJ1 : (1 : O) ∈ I ⊔ J := by rw [hJ]; simp
      obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hm1
      obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hJ1
      suffices hone : (1 : O) ∈ I ⊔ (m ⊓ J) by
        apply top_unique
        intro r _
        simpa only [mul_one] using (I ⊔ (m ⊓ J) : Ideal O).mul_mem_left r hone
      refine Submodule.mem_sup.mpr ⟨x + y*a, I.add_mem hx (I.mul_mem_left _ ha),
        y*b, ⟨m.mul_mem_right _ hy, J.mul_mem_left _ hb⟩, ?_⟩
      rw [add_assoc, ← mul_add, hab, mul_one, hxy]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact inf_le_left
      · exact inf_le_right.trans (hsub k hk)

end Q484.Criterion



