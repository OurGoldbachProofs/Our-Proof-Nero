import Q484.Compression.CornerLinear
import Q484.Compression.SubstitutionTruncated

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem corner_fixed (ρ : ι → ℂ) :
    ∀ i ∈ ({Finset.univ} : Set (Finset ι)), linearFormSub (cornerMatrix ρ) i = X i := by
  intro i hi
  rw [Set.mem_singleton_iff] at hi
  rw [hi, cornerLinear_full]

def cornerQuotient (ρ : ι → ℂ) (m : ℕ) :=
  fullTaylorSubstitution (cornerMatrix ρ) (cornerMatrix (-ρ))
    (cornerMatrix_mul_neg ρ) (cornerMatrix_neg_mul ρ) {Finset.univ} m
    (corner_fixed ρ) (corner_fixed (-ρ))

theorem corner_quotient_conjugation (ρ : ι → ℂ) (m : ℕ)
    (p : MvPolynomial (Finset ι) ℂ)
    (x : MvPolynomial (Finset ι) ℂ ⧸ fullPowerIdeal {Finset.univ} m) :
    cornerQuotient ρ m
      (Ideal.Quotient.mk (fullPowerIdeal {Finset.univ} m) p *
        (cornerQuotient ρ m).symm x) =
    Ideal.Quotient.mk (fullPowerIdeal {Finset.univ} m)
      (aeval (linearFormSub (cornerMatrix ρ)) p) * x :=
  fullTaylorSubstitution_conj _ _ (cornerMatrix_mul_neg ρ) (cornerMatrix_neg_mul ρ)
    _ m (corner_fixed ρ) (corner_fixed (-ρ)) p x

end Q484.Compression
