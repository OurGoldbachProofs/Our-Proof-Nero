import Q484.Geometry.BasisNatural
import Q484.Geometry.GeometricBasis
import Q484.Geometry.BasisScalar
import Q484.Rank.ComplexPadic
import Q484.Rank.StructuralChart

namespace Q484.Rank
open Q484.Geometry Q484.Spread CategoryTheory Module
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

variable (A B : AbelianVariety ℚ) {n m : ℕ} {J : Type} [Fintype J]
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (c : Basis (Fin m) ℚ (lieSpace B.variety B.origin)) (p : ℕ) [Fact p.Prime]

def basisLogMatrix (P : J → A.points) : Matrix (Fin n) J ℚ_[p] :=
  Matrix.of fun i j => A.basisLog b p ℚ_[p] (P j) i

def tangentColumns (f : J → (B.variety ⟶ A.variety)) [∀ j, IsMonHom (f j)]
    (D : A.parameters (Fin n)) :
    lieSpace B.variety B.origin →ₗ[ℚ] (Fin n × J → ℚ) where
  toFun v z := Lie.eval B.variety B.origin v
    ((D.pull (f z.2) (MonObj.one_comp (X := fieldSource ℚ) (f z.2))).germ z.1)
  map_add' v w := by funext z; simp only [map_add, Pi.add_apply]
  map_smul' r v := by funext z; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

private theorem scaledBasisRange {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (d : V →ₗ[ℚ] W) (u : Basis (Fin m) ℚ V)
    (a : ℚ) (ha : a ≠ 0) :
    Submodule.span ℚ (Set.range fun s => a⁻¹ • d (u s)) = LinearMap.range d := by
  let S := Submodule.span ℚ (Set.range fun s => a⁻¹ • d (u s))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact (LinearMap.range d).smul_mem _ ⟨u s,rfl⟩
  · have h : (⊤ : Submodule ℚ V) ≤ S.comap d := by
      rw [← u.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      have hs : a⁻¹ • d (u s) ∈ S := Submodule.subset_span (Set.mem_range_self s)
      change d (u s) ∈ S
      simpa only [smul_inv_smul₀ ha] using S.smul_mem a hs
    rintro _ ⟨v,rfl⟩
    exact h (Submodule.mem_top (x := v))

include c in
theorem basisStructuralRank (main : allPlacesAbelianLogarithm)
    (P : J → A.points) (Q : B.points) (f : J → (B.variety ⟶ A.variety))
    [∀ j, IsMonHom (f j)] (a : ℕ) (ha : 0 < a)
    (hf : ∀ j, Additive.ofMul (Q.toMul ≫ f j) = a • P j)
    (hQ : DenseRange (fun z : ℤ => pointSupport (baseChangeAbelian (AlgebraicClosure ℚ) B).variety
      (z • (baseChangeModel (AlgebraicClosure ℚ) B.variety).extend
        (baseChange_respectsAdd (AlgebraicClosure ℚ) B.variety) Q).toMul))
    (D : A.parameters (Fin n)) (hD : A.goodParameters D)
    (ed : ∀ v i, Lie.eval A.variety A.origin v (D.germ i) = b.repr v i) :
    let Y := basisLogMatrix A b p P
    structuralRank ℚ Y = Y.rank ∧
      Y.rank = matrixSpaceRank ℚ (LinearMap.range (tangentColumns A B f D)) := by
  intro Y
  let padicEmbedding := complexPadicAlgebra p
  let x := B.basisLog c p ℂ_[p] Q
  have hi : AlgebraicIndependent ℚ x :=
    (B.geometric_basisLog_independent c p ℂ_[p] (complexPadic_dense p) main Q hQ).restrictScalars
      (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  let d := tangentColumns A B f D
  let T := fun s => (a : ℚ)⁻¹ • d (c s)
  have hy (i : Fin n) (j : J) :
      algebraMap ℚ_[p] ℂ_[p] (Y i j) = ∑ s, algebraMap ℚ ℂ_[p] (T s (i,j)) * x s := by
    have hn := B.basisLog_natural A c b p ℂ_[p] (f j) D hD ed Q
    rw [hf, map_nsmul] at hn
    have he : (∑ s, algebraMap ℚ ℂ_[p] (d (c s) (i,j)) * x s) =
        (a : ℂ_[p]) * A.basisLog b p ℂ_[p] (P j) i := by
      exact (congrFun hn i).trans (nsmul_eq_mul a (A.basisLog b p ℂ_[p] (P j) i))
    change algebraMap ℚ_[p] ℂ_[p] (A.basisLog b p ℚ_[p] (P j) i) = _
    rw [A.basisLog_algebraMap]
    simp only [T, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast, mul_assoc,
      ← Finset.mul_sum]
    rw [he, inv_mul_cancel_left₀ (by exact_mod_cast ha.ne' : (a : ℂ_[p]) ≠ 0)]
  have hr := rational_structuralRank_specialization Y T x hi hy
  have hs : Submodule.span ℚ (Set.range T) = LinearMap.range d :=
    scaledBasisRange d c a (by exact_mod_cast ha.ne')
  rw [hs] at hr
  exact hr

theorem tangentColumns_maximum (f : J → (B.variety ⟶ A.variety)) [∀ j, IsMonHom (f j)]
    (D : A.parameters (Fin n)) :
    IsGreatest (Set.range fun v => (Matrix.of fun i j => tangentColumns A B f D v (i,j)).rank)
      (matrixSpaceRank ℚ (LinearMap.range (tangentColumns A B f D))) := by
  let d := tangentColumns A B f D
  constructor
  · obtain ⟨_,⟨v,rfl⟩,hv⟩ := matrixSpaceRank_attained ℚ (LinearMap.range d)
    exact ⟨v,hv⟩
  · rintro _ ⟨v,rfl⟩
    exact (matrixSpaceRank_le_iff ℚ (LinearMap.range d) _).mp le_rfl _ ⟨v,rfl⟩

end
end Q484.Rank


