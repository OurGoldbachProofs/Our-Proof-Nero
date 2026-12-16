import Q484.Signed.CyclotomicLayer
import Q484.Signed.CyclotomicOpen
import Q484.Signed.KummerEmbeddingsCont
namespace Q484.Signed

local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)

theorem cyclotomicLayer_open (p : ℕ) [Fact p.Prime] (i : ℕ) :
    IsOpen (cyclotomicLayer p i : Set G) :=
  cyclotomic_open _ _ (pow_pos (Fact.out : p.Prime).pos (i+1))

theorem cyclotomicLayer_finiteIndex (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (cyclotomicLayer p i).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  exact (cyclotomicLayer p i).quotient_finite_of_isOpen (cyclotomicLayer_open p i)

theorem cyclotomicLocal_finiteIndex (p : ℕ) [Fact p.Prime] (i : ℕ)
    (pl : RationalLocalData) (v : RationalPlace) :
    ((cyclotomicLayer p i).comap (pl.res v)).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  exact ((cyclotomicLayer p i).comap (pl.res v)).quotient_finite_of_isOpen
    ((cyclotomicLayer_open p i).preimage (pl.continuous_res v))

end Q484.Signed
