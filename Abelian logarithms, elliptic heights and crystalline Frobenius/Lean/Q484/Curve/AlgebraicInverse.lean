import Q484.Curve.ParameterNakayama
import Q484.Curve.AffinePointLift
import Q484.Local.GoodParameters
import Q484.Local.Overlap
import Q484.Geometry.AmbientLog

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology sectionAlgebra

variable {k L : Type} [Field k] [NontriviallyNormedField L] [Algebra k L]
    {A : AbelianVariety k} (E : VectorExtension A) {d : ℕ}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem algebraic_inverse_of_derivations (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (criterion : ∀ z : L, (∀ D : Derivation k L L, D z = 0) → z ∈ Set.range (algebraMap k L)) :
    ∀ᶠ x in 𝓝 (0 : E.ambientPoints L),
      (∀ j, E.ambientCoord C x j ∈ Set.range (algebraMap k L)) →
        ∃ y : E.points, restrictPoints E.total (fieldPointArrow k L) y = x := by
  classical
  letI := NormedField.induced k L (algebraMap k L) (algebraMap k L).injective
  obtain ⟨U, hu, he, hsub⟩ := exists_isAffineOpen_mem_and_subset C.he
  have hle : U ≤ C.U := hsub
  let V : E.parameters (Fin d) :=
    ⟨U,he,fun i => E.total.left.presheaf.map (homOfLE hle).op (C.coord i)⟩
  have hv : IsAffineOpen V.U := hu
  have hg (j : Fin d) : V.germ j = C.germ j :=
    E.total.left.presheaf.germ_res_apply (homOfLE hle) _ he (C.coord j)
  have hinj : Function.Injective (fun v : lieSpace E.total E.origin =>
      fun i => Lie.eval E.total E.origin v (V.germ i)) := by
    intro v w h
    apply good.2.1
    funext j
    simpa only [hg] using congrFun h j
  have hI := parameterIdeal_of_lie V hv hinj
  letI : Algebra.FiniteType k Γ(E.total.left,V.U) := affine_chart_finiteType V hv
  obtain ⟨r, hr, hspan⟩ :=
    parameter_nakayama (chartEvaluation V E.origin V.he) V.coord hI
  have hopen : IsOpen {x : E.ambientPoints L | ∃ hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ V.U,
      sectionValue V.U r x.toMul.left hx ∈ ({0} : Set L)ᶜ} :=
    fieldPoint_isOpen (A := E.total) (L := L) V.U r _ isClosed_singleton.isOpen_compl
  have h0 : (0 : E.ambientPoints L).toMul.left = fieldSpecMap k L ≫ E.origin.left := by
    have hz := map_zero (restrictPoints E.total (fieldPointArrow k L))
    exact (congrArg (fun x : E.ambientPoints L => x.toMul.left) hz).symm
  have hm : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ V.U := by
    rw [h0]
    change E.origin.left ((fieldSpecMap k L) (⊥ : PrimeSpectrum L)) ∈ V.U
    rw [show (fieldSpecMap k L) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum k) from
      Subsingleton.elim (α := PrimeSpectrum k) _ _]
    exact V.he
  have hn : sectionValue V.U r (0 : E.ambientPoints L).toMul.left hm ≠ 0 := by

    have hh (z : Spec (.of L) ⟶ E.total.left)
        (h : z = fieldSpecMap k L ≫ E.origin.left) (hz : z (⊥ : PrimeSpectrum L) ∈ V.U) :
        sectionValue V.U r z hz ≠ 0 := by
      subst z
      rw [sectionValue_fieldSpecMap V.U r E.origin.left hz V.he]
      change algebraMap k L (chartEvaluation V E.origin V.he r) ≠ 0
      rw [hr, map_one]
      exact one_ne_zero
    exact hh _ h0 _
  filter_upwards [hopen.mem_nhds (show (0 : E.ambientPoints L) ∈ _ from ⟨hm,hn⟩)] with x hx
  obtain ⟨hx,hrx⟩ := hx
  intro hc
  let φ := ambientEval V.U x.toMul hx
  have hp (j : Fin d) : φ (V.coord j) ∈ Set.range (algebraMap k L) := by
    have h : ⊤ ≤ x.toMul.left ⁻¹ᵁ V.U := by
      intro y _
      change x.toMul.left y ∈ V.U
      rw [show y = (⊥ : PrimeSpectrum L) from Subsingleton.elim (α := PrimeSpectrum L) _ _]
      exact hx
    have hvj : φ (V.coord j) = E.ambientCoord C x j := by
      rw [VectorExtension.ambientCoord, dite_eq_left (hle hx)]
      exact congrArg (fun g : Γ(E.total.left, C.U) ⟶ Γ(Spec (.of L), ⊤) =>
        (Scheme.ΓSpecIso (.of L)).hom (g (C.coord j))) (x.toMul.left.map_appLE h (homOfLE hle).op)
    rw [hvj]
    exact hc j
  apply affine_point_lift V hv x hx
  intro t
  apply criterion
  intro D
  refine parameter_derivation φ V.coord r hrx hspan D ?_ t
  intro j
  obtain ⟨a,ha⟩ := hp j
  rw [← ha, D.map_algebraMap]

end Q484.Curve

