import Q484.Compression.CornerQuotient

noncomputable section
namespace Q484.Compression

open MvPolynomial

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- Each slot can have its own corner. -/
def cornerSlotsMatrix (ρ : σ → ι → ℂ) :
    Matrix (σ × Finset ι) (σ × Finset ι) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then cornerMatrix (ρ i.1) i.2 j.2 else 0

theorem cornerSlots_mul_neg (ρ : σ → ι → ℂ) :
    cornerSlotsMatrix ρ * cornerSlotsMatrix (-ρ) = 1 := by
  ext ⟨a,q⟩ ⟨b,c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · by_cases h : a = b
    · subst b
      have hm := congrArg (fun M : Matrix (Finset ι) (Finset ι) ℂ => M q c)
        (cornerMatrix_mul_neg (ρ a))
      simpa [cornerSlotsMatrix, Matrix.mul_apply, Matrix.one_apply] using hm
    · simp [cornerSlotsMatrix, h, Matrix.one_apply]
  · intro t _ ht
    simp [cornerSlotsMatrix, Ne.symm ht]

theorem cornerSlots_neg_mul (ρ : σ → ι → ℂ) :
    cornerSlotsMatrix (-ρ) * cornerSlotsMatrix ρ = 1 := by
  simpa only [neg_neg] using cornerSlots_mul_neg (-ρ)

theorem cornerSlots_fixed (ρ : σ → ι → ℂ) :
    ∀ i ∈ {i : σ × Finset ι | i.2 = Finset.univ},
      linearFormSub (cornerSlotsMatrix ρ) i = X i := by
  rintro ⟨a,q⟩ (hq : q = Finset.univ)
  subst q
  unfold linearFormSub
  rw [Finset.sum_eq_single_of_mem (a, Finset.univ) (Finset.mem_univ _)]
  · simp [cornerSlotsMatrix, cornerMatrix, cornerWeight]
  · rintro ⟨b,c⟩ _ h
    by_cases hab : a = b
    · subst b
      have hn : ¬ (Finset.univ : Finset ι) ⊆ c :=
        fun hs => h (Prod.ext rfl (Finset.Subset.antisymm (Finset.subset_univ c) hs))
      simp [cornerSlotsMatrix, cornerMatrix, cornerWeight, hn]
    · simp [cornerSlotsMatrix, hab]

def cornerSlotsQuotient (ρ : σ → ι → ℂ) (m : ℕ) :=
  fullTaylorSubstitution (cornerSlotsMatrix ρ) (cornerSlotsMatrix (-ρ))
    (cornerSlots_mul_neg ρ) (cornerSlots_neg_mul ρ)
    {i : σ × Finset ι | i.2 = Finset.univ} m (cornerSlots_fixed ρ) (cornerSlots_fixed (-ρ))

theorem corner_slots_quotient_conjugation (ρ : σ → ι → ℂ) (m : ℕ)
    (p : MvPolynomial (σ × Finset ι) ℂ)
    (x : MvPolynomial (σ × Finset ι) ℂ ⧸
      fullPowerIdeal {i : σ × Finset ι | i.2 = Finset.univ} m) :
    cornerSlotsQuotient ρ m
      (Ideal.Quotient.mk (fullPowerIdeal {i : σ × Finset ι | i.2 = Finset.univ} m) p *
        (cornerSlotsQuotient ρ m).symm x) =
    Ideal.Quotient.mk (fullPowerIdeal {i : σ × Finset ι | i.2 = Finset.univ} m)
      (aeval (linearFormSub (cornerSlotsMatrix ρ)) p) * x :=
  fullTaylorSubstitution_conj _ _ (cornerSlots_mul_neg ρ) (cornerSlots_neg_mul ρ)
    _ m (cornerSlots_fixed ρ) (cornerSlots_fixed (-ρ)) p x

end Q484.Compression
