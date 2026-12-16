import Q484.Geometry.OrbitDense
import Q484.Geometry.BasePoints
import Q484.Rank.PowerAxis

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K) (P : Over (Spec (.of K)))
    {I : Type} (π : I → (P ⟶ A.variety))
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P π))

include h in
private theorem powerComponent
    (x y : Over.mk (fieldSpecMap K (AlgebraicClosure K)) ⟶ P)
    (s : Finset I) (hs : ∀ j, j ∉ s → x ≫ π j = y ≫ π j) :
    connectedComponent (pointSupport (ambientBase P (AlgebraicClosure K)) (ambientBasePoint x)) =
    connectedComponent (pointSupport (ambientBase P (AlgebraicClosure K)) (ambientBasePoint y)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := Fan.IsLimit.hom_ext h x y (fun j => hs j (by simp))
    rw [he]
  | @insert i s hi ih =>
    let c := fun j => if j = i then y ≫ π j else x ≫ π j
    let z := Fan.IsLimit.lift h c
    have hz (j : I) : z ≫ π j = c j := Fan.IsLimit.fac h c j
    have hxz (j : I) (hj : j ≠ i) : x ≫ π j = z ≫ π j := by
      rw [hz, show c j = x ≫ π j from if_neg hj]
    have hzy (j : I) (hj : j ∉ s) : z ≫ π j = y ≫ π j := by
      rw [hz]
      by_cases hji : j = i
      · exact if_pos hji
      · exact (if_neg hji).trans (hs j (by simp [hji, hj]))
    refine Eq.trans ?_ (ih z hzy)
    obtain ⟨u, hu, hv⟩ := powerAxis A P π h x z i hxz
    letI : ConnectedSpace ↥(ambientBase A.variety (AlgebraicClosure K)).left := A.connected
    apply connectedComponent_eq
    refine (isPreconnected_range u.continuous).subset_connectedComponent ?_ ?_
    · exact ⟨pointSupport _ (ambientBasePoint (x ≫ π i)),
        congrArg (fun f : Spec (.of (AlgebraicClosure K)) ⟶
          (ambientBase P (AlgebraicClosure K)).left =>
            f (⊥ : PrimeSpectrum (AlgebraicClosure K))) hu⟩
    · exact ⟨pointSupport _ (ambientBasePoint (z ≫ π i)),
        congrArg (fun f : Spec (.of (AlgebraicClosure K)) ⟶
          (ambientBase P (AlgebraicClosure K)).left =>
            f (⊥ : PrimeSpectrum (AlgebraicClosure K))) hv⟩

include h in
theorem powerConnected [Fintype I] [LocallyOfFiniteType P.hom] :
    ConnectedSpace ↥(pullback P.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}) := by
  let B := ambientBase P (AlgebraicClosure K)
  let x : Over.mk (fieldSpecMap K (AlgebraicClosure K)) ⟶ P :=
    Fan.IsLimit.lift h (fun _ => (0 : A.pointsOver (AlgebraicClosure K)).toMul)
  let b := pointSupport B (ambientBasePoint x)
  change ConnectedSpace ↥B.left
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd P.hom (fieldSpecMap K (AlgebraicClosure K)))
    infer_instance
  have hd : DenseRange (pointSupport B) := denseRange_pointSupport B
  have hc : Set.range (pointSupport B) ⊆ connectedComponent b := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, rfl⟩ := (ambientPointEquiv P (AlgebraicClosure K)).surjective u
    exact connectedComponent_eq_iff_mem.mp
      (powerComponent A P π h y x Finset.univ (fun j hj => (hj (Finset.mem_univ j)).elim))
  have he : connectedComponent b = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact closure_minimal hc isClosed_connectedComponent (hd z)
  refine { toPreconnectedSpace := preconnectedSpace_iff_univ.mpr ?_, toNonempty := ⟨b⟩ }
  rw [← he]
  exact isPreconnected_connectedComponent

end
end Q484.Rank
