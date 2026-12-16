import Q484.Curve.CommonNormalized

namespace Q484.Curve
open Q484.Geometry Q484.Rank MvPolynomial
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {k E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsAlgClosed E] [Algebra k E]
  {A : AbelianVariety k} {n r : ℕ} {g : Fin r → A.points}

def stollMatrix (D : A.parameters (Fin n)) (B : FamilyGeometry A g) :
    Matrix (Fin n) (Fin r) (MvPolynomial (Fin B.d) k) :=
  Matrix.of fun i j => ∑ s, C (B.columns D s (i,j)) * X s

theorem stoll_matrix_at (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) (B : FamilyGeometry A g)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → E)) (hL : A.normalizedLog p D L)
    (hs : Submodule.span E (L '' Set.range g) = Submodule.span E (L '' (Γ : Set A.points))) :
    ∃ x : Fin B.d → E, AlgebraicIndependent k x ∧
      (∀ i j, aeval x (stollMatrix D B i j) = L (g j) i) ∧
      columnsAt (stollMatrix D B) x = Submodule.span E (L '' (Γ : Set A.points)) := by
  obtain ⟨x,hx,ex⟩ := B.generic main p hd D hg L hL
  have eq : ∀ i j, aeval x (stollMatrix D B i j) = L (g j) i := by
    intro i j
    simp only [stollMatrix, Matrix.of_apply, map_sum, map_mul, aeval_C, aeval_X]
    exact (ex i j).symm
  refine ⟨x,hx,eq,?_⟩
  unfold columnsAt
  rw [← hs, ← Set.range_comp]
  exact congrArg (fun f => Submodule.span E (Set.range f)) (funext fun j => funext fun i => eq i j)

theorem stoll_normalized_family (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → E)) (hL : A.normalizedLog p D L) :
    ∃ (m : ℕ) (a : Fin m → A.points) (B : FamilyGeometry A a) (x : Fin B.d → E),
      Set.range a ⊆ Γ ∧ LinearIndependent E (L ∘ a) ∧ AlgebraicIndependent k x ∧
      (∀ i j, aeval x (stollMatrix D B i j) = L (a j) i) ∧
      columnsAt (stollMatrix D B) x = Submodule.span E (L '' (Γ : Set A.points)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q D N →
        logPreimage Γ L E = logPreimage Γ N T ∧
        (∀ (X : Type) (f : X → A.points), commonZeros Γ f L E = commonZeros Γ f N T) ∧
        ∃ y : Fin B.d → T, AlgebraicIndependent k y ∧
          (∀ i j, aeval y (stollMatrix D B i j) = N (a j) i) ∧
          columnsAt (stollMatrix D B) y = Submodule.span T (N '' (Γ : Set A.points)) := by
  obtain ⟨m,a,ha,hi,hs,h⟩ := common_tuple_normalized main D hg Γ p hd L hL
  obtain ⟨B⟩ := family_geometry A a
  obtain ⟨x,hx,eq,span⟩ := stoll_matrix_at main D hg B Γ p hd L hL hs
  refine ⟨m,a,B,x,ha,hi,hx,eq,span,?_⟩
  intro q _ T _ _ _ _ _ _ ht N hn
  obtain ⟨_,hs',he,_⟩ := h q T ht N hn
  refine ⟨he,?_,stoll_matrix_at main D hg B Γ q ht N hn hs'⟩
  intro X f
  rw [commonZeros_eq,commonZeros_eq,he]

end
end Q484.Curve
