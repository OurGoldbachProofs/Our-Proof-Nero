import Q484.Curve.StollNormalized
import Q484.Rank.AffineUnique
import Q484.Rank.AffineRelations

namespace Q484.Curve
open Q484.Geometry Q484.Rank MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {k E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsAlgClosed E] [Algebra k E]
  {A : AbelianVariety k} {n r : ℕ} {g : Fin r → A.points}

def stollAugmentedSpace (D : A.parameters (Fin n)) (B : FamilyGeometry A g)
    (a : A.points) (H : FamilyGeometry A (fun j : Option (Fin r) => j.elim a g)) :
    Submodule k ((Fin B.d → k) × (Fin n → k)) :=
  let base : Matrix (Fin n × Fin r) (Fin B.d) k := Matrix.of fun ij s => B.columns D s ij
  let first : Matrix (Fin n × Fin r) (Fin H.d) k :=
    Matrix.of fun ij s => H.columns D s (ij.1,some ij.2)
  let last : Matrix (Fin n) (Fin H.d) k := Matrix.of fun i s => H.columns D s (i,none)
  (LinearMap.range (first.mulVecLin.prod last.mulVecLin)).comap
    (base.mulVecLin.prodMap (LinearMap.id : (Fin n → k) →ₗ[k] (Fin n → k)))

set_option maxHeartbeats 1200000 in
theorem stoll_augmented_data (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) (B : FamilyGeometry A g)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → E)) (hL : A.normalizedLog p D L)
    (x : Fin B.d → E) (hx : AlgebraicIndependent k x)
    (eq : ∀ i j, aeval x (stollMatrix D B i j) = L (g j) i)
    (hs : columnsAt (stollMatrix D B) x = Submodule.span E (L '' (Γ : Set A.points)))
    (a : A.points) (ha : a ∈ logPreimage Γ L E)
    (H : FamilyGeometry A (fun j : Option (Fin r) => j.elim a g)) :
    (∀ y, ∃ z, (y,z) ∈ stollAugmentedSpace D B a H) ∧
    (∃ (m : ℕ) (N : Matrix (Fin n) (Option (Fin r)) (MvPolynomial (Fin m) k)) (u : Fin m → E),
      AlgebraicIndependent k u ∧
      (∀ i j, aeval u (N i (some j)) = aeval x (stollMatrix D B i j)) ∧
      (fun i => aeval u (N i none)) ∈ columnsAt (stollMatrix D B) x ∧
      ∀ y z, (y,z) ∈ stollAugmentedSpace D B a H → ∃ v : Fin m → k,
        (∀ i j, aeval v (N i (some j)) = aeval y (stollMatrix D B i j)) ∧
        ∀ i, aeval v (N i none) = z i) := by
  obtain ⟨u,hu,eu⟩ := H.generic main p hd D hg L hL
  let base : Matrix (Fin n × Fin r) (Fin B.d) k := Matrix.of fun ij s => B.columns D s ij
  let first : Matrix (Fin n × Fin r) (Fin H.d) k :=
    Matrix.of fun ij s => H.columns D s (ij.1,some ij.2)
  let last : Matrix (Fin n) (Fin H.d) k := Matrix.of fun i s => H.columns D s (i,none)
  constructor
  · let t : Fin n × Fin r → E := fun ij => L (g ij.2) ij.1
    have h₁ : t = fun ij => ∑ s, algebraMap k E (base ij s) * x s := by
      funext ij
      have e := (eq ij.1 ij.2).symm
      simp only [stollMatrix,Matrix.of_apply,map_sum,map_mul,aeval_C,aeval_X] at e
      exact e
    have h₂ : t = fun ij => ∑ s, algebraMap k E (first ij s) * u s := by
      funext ij
      exact eu ij.1 (some ij.2)
    have h := affine_unique base first 0 0 t (linear_relations base t x hx h₁).1
      (linear_relations first t u hu h₂).1
    intro y
    have mem : (0 : Fin n × Fin r → k) + base *ᵥ y ∈
        Set.range (fun v => (0 : Fin n × Fin r → k) + first *ᵥ v) := by
      rw [← h]
      exact ⟨y,rfl⟩
    obtain ⟨v,hv⟩ := mem
    exact ⟨last *ᵥ v,v,Prod.ext (add_left_cancel hv) rfl⟩
  · let N : Matrix (Fin n) (Option (Fin r)) (MvPolynomial (Fin H.d) k) :=
      Matrix.of fun i j => ∑ s, C (H.columns D s (i,j)) * X s
    refine ⟨H.d,N,u,hu,?_,?_,?_⟩
    · intro i j
      rw [eq]
      simp only [N,Matrix.of_apply,map_sum,map_mul,aeval_C,aeval_X]
      exact (eu i (some j)).symm
    · have e : (fun i => aeval u (N i none)) = L a := by
        funext i
        simp only [N,Matrix.of_apply,map_sum,map_mul,aeval_C,aeval_X]
        exact (eu i none).symm
      rw [e,hs]
      exact ha
    · intro y z hz
      obtain ⟨v,hv⟩ := hz
      change (first *ᵥ v,last *ᵥ v) = (base *ᵥ y,z) at hv
      refine ⟨v,?_,?_⟩
      · intro i j
        have e := congrFun (congrArg Prod.fst hv) (i,j)
        simpa [N,stollMatrix,first,base,mulVec,dotProduct] using e
      · intro i
        have e := congrFun (congrArg Prod.snd hv) i
        simpa [N,last,mulVec,dotProduct] using e

end
end Q484.Curve
