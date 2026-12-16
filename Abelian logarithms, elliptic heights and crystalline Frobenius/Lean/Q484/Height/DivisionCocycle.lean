import Q484.Height.VectorTorsion

namespace Q484.Height

variable {G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]

private def divisionAction (g : G) : E →+ E where
  toFun y := g • y
  map_zero' := smul_zero g
  map_add' := smul_add g

theorem divisionDifference_mem (N : ℕ) (P Q : E) (hQ : N • Q = P)
    (hP : ∀ g : G, g • P = P) (g : G) : g • Q - Q ∈ killedBy N E := by
  change N • (divisionAction g Q - Q) = 0
  rw [smul_sub, ← map_nsmul, hQ, sub_eq_zero]
  exact hP g

def divisionCocycle (N : ℕ) (P Q : E) (hQ : N • Q = P)
    (hP : ∀ g : G, g • P = P) (g : G) : killedBy N E :=
  ⟨g • Q - Q, divisionDifference_mem N P Q hQ hP g⟩

theorem divisionCocycle_mul (N : ℕ) (P Q : E) (hQ : N • Q = P)
    (hP : ∀ g : G, g • P = P) (g h : G) :
    (divisionCocycle N P Q hQ hP (g*h)).val =
      (divisionCocycle N P Q hQ hP g).val + g • (divisionCocycle N P Q hQ hP h).val := by
  simp only [divisionCocycle, mul_smul, smul_sub]
  abel

theorem divisionRepresentative (g : G) (x : ℤ) (y Q : E) :
    g • y - x • Q = g • (y - x • Q) + x • (g • Q - Q) := by
  change divisionAction g y - x • Q =
    divisionAction g (y - x • Q) + x • (divisionAction g Q - Q)
  rw [map_sub, map_zsmul, smul_sub]
  abel

theorem divisionDifference_scale (g : G) (n₀ : ℤ) (Q R' : E) (h : Q = n₀ • R') :
    g • Q - Q = n₀ • (g • R' - R') := by
  change divisionAction g Q - Q = n₀ • (divisionAction g R' - R')
  rw [h, map_zsmul, smul_sub]

theorem divisionCocycle_scale (N : ℕ) (n₀ : ℤ) (R R' : E)
    (hR' : N • R' = R) (hR : ∀ g : G, g • R = R) (g : G) :
    ∃ (hQ : N • (n₀ • R') = n₀ • R) (hP : ∀ g : G, g • (n₀ • R) = n₀ • R),
      divisionCocycle N (n₀ • R) (n₀ • R') hQ hP g =
        n₀ • divisionCocycle N R R' hR' hR g := by
  have hQ : N • (n₀ • R') = n₀ • R := by
    rw [smul_comm, hR']
  have hP (s : G) : s • (n₀ • R) = n₀ • R := by
    change divisionAction s (n₀ • R) = _
    rw [map_zsmul, show divisionAction s R = R from hR s]
  exact ⟨hQ,hP,Subtype.ext (divisionDifference_scale g n₀ _ R' rfl)⟩

end Q484.Height
