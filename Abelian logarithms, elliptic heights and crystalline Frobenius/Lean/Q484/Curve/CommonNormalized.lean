import Q484.Curve.CommonTuple
import Q484.Curve.CommonAlgebraic
import Q484.Rank.FamilyGeometry

namespace Q484.Curve
open Q484.Geometry MvPolynomial
open scoped Classical CategoryTheory.MonObj

variable {k E F : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k]
  [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsAlgClosed E] [Algebra k E]
  [NontriviallyNormedField F] [CharZero F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
  {A : AbelianVariety k} {n : ℕ}

theorem normalized_common_parameters (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [NormedAlgebra ℚ_[p] E] [NormedAlgebra ℚ_[q] F]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z}) (hd' : Dense {z : F | IsAlgebraic ℚ_[q] z})
    (L : A.points →+ (Fin n → E)) (N : A.points →+ (Fin n → F))
    (hL : A.normalizedLog p D L) (hN : A.normalizedLog q D N)
    (S : Set A.points) (hS : S.Finite) :
    ∃ (d : ℕ) (M : Matrix (Fin n) S (MvPolynomial (Fin d) k))
        (x : Fin d → E) (y : Fin d → F),
        AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
        M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
        M.map (aeval y) = Matrix.of (fun i (j : S) => N j i) := by
  let := hS.fintype
  obtain ⟨B⟩ := Q484.Rank.family_geometry A (fun j : S => j.val)
  obtain ⟨x,hx,ex⟩ := B.generic main p hd D hg L hL
  obtain ⟨y,hy,ey⟩ := B.generic main q hd' D hg N hN
  refine ⟨B.d,Matrix.of (fun i j => ∑ s, C (B.columns D s (i,j)) * X s),x,y,hx,hy,?_,?_⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, aeval_C, aeval_X]
    exact (ex i j).symm
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, aeval_C, aeval_X]
    exact (ey i j).symm

theorem common_tuple_normalized (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → E)) (hL : A.normalizedLog p D L) :
    ∃ (r : ℕ) (g : Fin r → A.points), Set.range g ⊆ Γ ∧ LinearIndependent E (L ∘ g) ∧
      Submodule.span E (L '' Set.range g) = Submodule.span E (L '' (Γ : Set A.points)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q D N →
        LinearIndependent T (N ∘ g) ∧
        Submodule.span T (N '' Set.range g) = Submodule.span T (N '' (Γ : Set A.points)) ∧
        logPreimage Γ L E = logPreimage Γ N T ∧
        ∀ v : Fin n → k, algebraMap k E ∘ v ∈ Submodule.span E (L '' (Γ : Set A.points)) ↔
          algebraMap k T ∘ v ∈ Submodule.span T (N '' (Γ : Set A.points)) := by
  obtain ⟨r,g,hg',hi,hs,places⟩ := common_tuple_generic (k := k) Γ L
  refine ⟨r,g,hg',hi,hs,?_⟩
  intro q _ T _ _ _ _ _ _ hd' N hN
  have params := normalized_common_parameters main D hg p q hd hd' L N hL hN
  obtain ⟨i,s,e⟩ := places T N params
  exact ⟨i,s,e,common_algebraic_vectors Γ L N params⟩

end Q484.Curve
