import Q484.AddSection.StandardPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddGraph
open Q484.AddSection Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 900000

variable {K B L : Type} [Field K] [CommRing B] [Algebra K B] [Field L] [Algebra K L]
    {n : ℕ} (φ : B →ₐ[K] L) (z : Fin n → L)

def fiberEval : MvPolynomial (Fin n) B →ₐ[K] L where
  toRingHom := MvPolynomial.eval₂Hom φ.toRingHom z
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K B (MvPolynomial (Fin n) B)]
    change MvPolynomial.eval₂Hom φ.toRingHom z (MvPolynomial.C (algebraMap K B k)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact φ.commutes k

theorem fiberEval_C (b : B) : fiberEval φ z (MvPolynomial.C b) = φ b :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem fiberEval_X (j : Fin n) : fiberEval φ z (MvPolynomial.X j) = z j := by
  change MvPolynomial.eval₂Hom φ.toRingHom z (MvPolynomial.X j) = _
  rw [MvPolynomial.eval₂Hom_X']

private theorem fiberPull :
    chartPull (fiberEval φ z) ≫
      chartPull (IsScalarTower.toAlgHom K B (MvPolynomial (Fin n) B)) = chartPull φ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (fiberEval φ z).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (IsScalarTower.toAlgHom K B (MvPolynomial (Fin n) B)).toRingHom) =
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun b => fiberEval_C φ z b)

variable {A : AbelianVariety K} (E : VectorExtension A)

private theorem universalAux (f : Over.mk (chartBase K B) ⟶ A.variety)
    (s : Over.mk (chartBase K B) ⟶ E.total) (hs : s ≫ E.projection = f) :
    ∃ (u : Over.mk (chartBase K (MvPolynomial (Fin E.degree) B)) ⟶ E.total)
      (q : Over.mk (chartBase K (MvPolynomial (Fin E.degree) B)) ⟶ Over.mk (chartBase K B)),
      u ≫ E.projection = q ≫ f ∧
      ∀ (L : Type) [Field L] [Algebra K L] (φ : B →ₐ[K] L) (z : Fin E.degree → L),
        Additive.ofMul (chartPull (fiberEval φ z) ≫ u) =
          E.ambientKernel L z + Additive.ofMul (chartPull φ ≫ s) := by
  let R := MvPolynomial (Fin E.degree) B
  let T := Over.mk (chartBase K R)
  let q := chartPull (IsScalarTower.toAlgHom K B R)
  let v : Fin E.degree → Γ(T.left, ⊤) :=
    fun j => (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j)
  have hk : E.project T (E.kernel T v) = 0 := by
    rw [← AddMonoidHom.mem_ker, E.project_kernel]
    exact ⟨v, rfl⟩
  refine ⟨(E.kernel T v + Additive.ofMul (q ≫ s)).toMul, q, ?_, ?_⟩
  · apply Additive.ofMul.injective
    change E.project T (E.kernel T v + Additive.ofMul (q ≫ s)) = _
    rw [map_add, hk, zero_add]
    change Additive.ofMul ((q ≫ s) ≫ E.projection) = _
    rw [Category.assoc, hs]
  · intro L _ _ φ z
    let t := chartPull (fiberEval φ z)
    have hv (j : Fin E.degree) : t.left.appTop (v j) = (Scheme.ΓSpecIso (.of L)).inv (z j) := by
      have hj : t.left.appTop (v j) =
          (Scheme.ΓSpecIso (.of L)).inv (fiberEval φ z (MvPolynomial.X j)) :=
        ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (fiberEval φ z).toRingHom)).symm
          (MvPolynomial.X j)
      rw [fiberEval_X] at hj
      exact hj
    change restrictPoints E.total t (E.kernel T v + Additive.ofMul (q ≫ s)) = _
    rw [map_add, E.natural, funext hv]
    have ht : t ≫ q = chartPull φ := fiberPull φ z
    have ht' : restrictPoints E.total t (Additive.ofMul (q ≫ s)) =
        Additive.ofMul (chartPull φ ≫ s) := by
      change Additive.ofMul (t ≫ q ≫ s) = _
      rw [← Category.assoc, ht]
    rw [ht']
    rfl

theorem universal {I : Type} (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (i : I) (s : standardObject A e i ⟶ E.total)
    (hs : s ≫ E.projection = standardMap A e i) :
    ∃ (u : Over.mk (chartBase K (MvPolynomial (Fin E.degree) (rings A e (fun _ => i) 0))) ⟶ E.total)
      (q : Over.mk (chartBase K (MvPolynomial (Fin E.degree) (rings A e (fun _ => i) 0))) ⟶
        standardObject A e i),
      u ≫ E.projection = q ≫ standardMap A e i ∧
      ∀ (L : Type) [Field L] [Algebra K L] (φ : rings A e (fun _ => i) 0 →ₐ[K] L)
        (z : Fin E.degree → L), Additive.ofMul (chartPull (fiberEval φ z) ≫ u) =
          E.ambientKernel L z + Additive.ofMul (chartPull φ ≫ s) :=
  universalAux (B := rings A e (fun _ => i) 0) E (standardMap A e i) s hs

end
end Q484.AddChange
