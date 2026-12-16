import Q484.Mixed.Points
import Q484.Geometry.Milne

namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

theorem unit_pow_onto (n : ℕ) (hn : 0 < n) (x : Lˣ) :
    ∃ y : Lˣ, y ^ n = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : L) hn
  have h : y ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hy
    exact x.ne_zero hy.symm
  refine ⟨Units.mk0 y h, Units.ext ?_⟩
  exact (map_pow (Units.coeHom L) (Units.mk0 y h) n).trans hy

theorem productPoints_divisible (A : AbelianVariety K) (Idx : Type)
    (h : A.MilneFiniteFlat) (n : ℕ) (hn : 0 < n) (x : productPoints A Idx L) :
    ∃ y : productPoints A Idx L, n • y = x := by
  obtain ⟨a, ha⟩ := A.milne_surjective_over L h n hn x.1
  choose b hb using fun i : Idx => unit_pow_onto n hn (x.2.toMul i)
  refine ⟨(a, Additive.ofMul b), Prod.ext ?_ ?_⟩
  · exact ha
  · apply Additive.toMul.injective
    change b ^ n = x.2.toMul
    funext i
    rw [Pi.pow_apply]
    exact hb i

end Q484.Mixed

