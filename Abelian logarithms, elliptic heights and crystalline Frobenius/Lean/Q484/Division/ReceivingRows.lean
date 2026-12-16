import Q484.Division.Torsion
import Q484.Readout.ComplexTower
import Q484.Readout.Kummer
import Q484.Geometry.SmallChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Division
open Q484.Geometry Q484.Readout
noncomputable section

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)

def receivingArrow (σ : D →ₐ[K] L) :
    Over.mk (fieldSpecMap K L) ⟶ Over.mk (fieldSpecMap K D) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K D)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact σ.commutes x)

abbrev receivingPoints (σ : D →ₐ[K] L) : E.ambientPoints D →+ E.ambientPoints L :=
  restrictPoints E.total (receivingArrow σ)

theorem receivingPoints_injective (σ : D →ₐ[K] L) :
    Function.Injective (receivingPoints E σ) := by
  letI : Algebra D L := σ.toRingHom.toAlgebra
  have : Epi (receivingArrow σ).left := fieldSpecMap_epi D L
  exact restrictPoints_injective E.total _

theorem restrict_base {U V : Type} [Field U] [Field V] [Algebra K U] [Algebra K V]
    (f : Over.mk (fieldSpecMap K V) ⟶ Over.mk (fieldSpecMap K U)) (R : E.points) :
    restrictPoints E.total f (restrictPoints E.total (fieldPointArrow K U) R) =
      restrictPoints E.total (fieldPointArrow K V) R := by
  have h : f ≫ fieldPointArrow K U = fieldPointArrow K V := by
    apply Over.OverMorphism.ext
    exact Over.w f
  change Additive.ofMul (f ≫ fieldPointArrow K U ≫ R.toMul) =
    Additive.ofMul (fieldPointArrow K V ≫ R.toMul)
  rw [← Category.assoc, h]

variable (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω L] [IsScalarTower K Ω L]
    [IsAlgClosed Ω] [CharZero Ω] [CharZero L] {N : ℕ}

theorem receiving_torsion_descends (hM : A.MilneFiniteFlat) (hn : 0 < N)
    (y : E.ambientPoints L) (hy : N • y = 0) :
    ∃ b : E.ambientPoints Ω, towerPoints K Ω L E.total b = y := by
  obtain ⟨a, ha⟩ := torsion_descends Ω A hM hn.ne'
    (E.project (Over.mk (fieldSpecMap K L)) y) (by rw [← map_nsmul, hy, map_zero])
  have h : N • a = 0 := by
    apply towerPoints_injective K Ω L A.variety
    rw [map_nsmul, ha, ← map_nsmul, hy, map_zero, map_zero]
  obtain ⟨b, hb, hp⟩ := vector_torsion_lift Ω E hn.ne' a h
  refine ⟨b, Q484.Mixed.vector_project_injective E hn.ne' ?_ ?_⟩
  · rw [← map_nsmul, hb, map_zero, hy]
  · rw [← ha, ← hp]
    exact congrArg Additive.ofMul (Category.assoc (towerArrow K Ω L) b.toMul E.projection)

private theorem finite_transfer {X Y : Type} [Finite X] (f g : X → Y)
    (hg : Function.Injective g) (h : ∀ x, ∃ a, f a = g x) (a : X) : ∃ x, g x = f a := by
  choose e he using h
  have hi : Function.Injective e := fun x y hxy =>
    hg ((he x).symm.trans ((congrArg f hxy).trans (he y)))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi a
  exact ⟨x, (he x).symm.trans (congrArg f hx)⟩

variable [Algebra D Ω] [IsScalarTower K D Ω] {I : Type} [Fintype I]
    (hM : A.MilneFiniteFlat) (hn : 0 < N)
    (avail : ∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints D, towerPoints K D Ω E.total a = b)
    (label : (I → ZMod N) →+ E.ambientPoints D)
    (hi : Function.Injective label)
    (ho : ∀ a : E.ambientPoints D, N • a = 0 → ∃ v, label v = a)

include hM hn avail hi ho in
theorem receiving_torsion (σ : D →ₐ[K] L) (y : E.ambientPoints L) (hy : N • y = 0) :
    ∃! v, receivingPoints E σ (label v) = y := by
  classical
  letI : NeZero N := ⟨hn.ne'⟩
  let f := fun v => towerPoints K Ω L E.total (towerPoints K D Ω E.total (label v))
  have full (z : E.ambientPoints L) (hz : N • z = 0) : ∃ v, f v = z := by
    obtain ⟨b, hb⟩ := receiving_torsion_descends E Ω hM hn z hz
    have hbt : N • b = 0 := towerPoints_injective K Ω L E.total
      (by rw [map_nsmul, hb, hz, map_zero])
    obtain ⟨a, ha⟩ := avail b hbt
    obtain ⟨v, hv⟩ := ho a (towerPoints_injective K D Ω E.total
      (by rw [map_nsmul, ha, hbt, map_zero]))
    exact ⟨v, by unfold f; rw [hv, ha, hb]⟩
  let g := fun v => receivingPoints E σ (label v)
  have hg : Function.Injective g := (receivingPoints_injective E σ).comp hi
  have h (x : I → ZMod N) : ∃ a, f a = g x :=
    full _ (by unfold g; rw [← map_nsmul, kummer_label_torsion, map_zero])
  obtain ⟨a, ha⟩ := full y hy
  obtain ⟨x, hx⟩ := finite_transfer f g hg h a
  exact ⟨x, hx.trans ha, fun b hb => hg (hb.trans (hx.trans ha).symm)⟩

end
end Q484.Division
