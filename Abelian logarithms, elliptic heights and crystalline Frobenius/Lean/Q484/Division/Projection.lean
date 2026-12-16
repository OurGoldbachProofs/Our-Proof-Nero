import Q484.Division.Lift
import Q484.Division.Stabilizer
import Q484.Geometry.Galois

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Division

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
  {A : AbelianVariety K} (E : VectorExtension A) {N : ℕ}

theorem divStabilizer_project (hN : 0 < N)
    (Q : schemePoints E.total (Over.mk (fieldSpecMap K Ω)))
    (hinv : ∀ σ : Ω ≃ₐ[K] Ω, σ • (N • Q) = N • Q) :
    divStabilizer K Ω N Q = divStabilizer K Ω N (E.project _ Q) := by
  ext σ
  have fixed : ∀ y : schemePoints E.total (Over.mk (fieldSpecMap K Ω)),
      σ • (N • y) = N • y → (σ • y = y ↔ σ • E.project _ y = E.project _ y) :=
    fun y h => fixed_division_iff E _ hN (galoisArrow σ) y h
  rw [mem_divStabilizer, mem_divStabilizer, fixed Q (hinv σ)]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h x hx
    obtain ⟨y, ⟨hy, hp⟩, _⟩ := lift_division_unique E (fieldSpecMap K Ω) hN 0 x
      (hx.trans (map_zero (E.project _)).symm)
    rw [← hp]
    exact (fixed y (by rw [hy, smul_zero])).mp (h y hy)
  · intro h y hy
    apply (fixed y (by rw [hy, smul_zero])).mpr
    exact h _ (by rw [← map_nsmul, hy, map_zero])

end Q484.Division
