import Q473Plus.Lie.TripleBasis
import Q473Plus.Lie.MatrixRows
import Q473Plus.Lie.GenericTriple

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

variable {r : ℕ} {σ K : Type} [Field K]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (ev : MvPolynomial σ ℤ →+* K)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j)
    (x y : Fin (3*r) → K)
include hb

theorem differential_entry (t : Fin 3) (k : Fin r) :
    pack3 (differential B (unpack3 x) (unpack3 y)) (pos3 t k) =
    coordBracket b ev (t+1) (t+2) k x y + coordBracket b ev (t+1) (t+2) k y x -
      (weight t : K) * y (pos3 (mate t) k) := by
  fin_cases t <;>
    simp [pack3,unpack3,differential,coordBracket,hb,mate,weight,
      show (1:Fin 3)+1 = 2 by decide,show (1:Fin 3)+2 = 0 by decide,
      show (2:Fin 3)+1 = 0 by decide,show (2:Fin 3)+2 = 1 by decide]

theorem boundary_entry (v : Fin 3) (j h : Fin r) :
    boundary B (unpack3 x) (unpack3 (Pi.single (pos3 v j) 1)) h =
    ∑ i, ev (poly id (b h i j)) * x (pos3 v i) := by
  have eq (a c : Fin 3) (i l : Fin r) :
      pos3 a i = pos3 c l ↔ a = c ∧ i = l := by
    simp [pos3]
  fin_cases v <;> simp [boundary,unpack3,hb,Pi.single_apply,eq,mul_ite]

end Q473Plus.Lie.Grid
