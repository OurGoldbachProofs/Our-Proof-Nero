import Q484.Curve.FieldEndLiftLaw
import Q484.Curve.FieldEndOrder
import Q484.Curve.FieldEndRepresentation
import Q484.Curve.EndTorsionFree
import Q484.Curve.StollSchemeGGK
import Q484.Geometry.PointsConnected
import Q484.Rank.TensorDomain
import Q484.Rank.FiniteInverse
import Q484.Rank.DivisionAlgebra

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
noncomputable section
set_option maxHeartbeats 1800000
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]

def modelSimple : Prop :=
  letI := modelAction A B iso
  ∀ H : AddSubgroup A.points, IsClosed (H : Set A.points) → IsConnected (H : Set A.points) →
    (∀ σ : F ≃ₐ[k] F, ∀ y ∈ H, σ • y ∈ H) → H = ⊥ ∨ H = ⊤

variable [IsAlgClosed F] [IsMonHom iso.inv]

theorem fieldEndSurjective (simple : modelSimple A B iso)
    (s : fieldEndRing B F) (hs : s ≠ 0) : Function.Surjective s.val := by
  obtain ⟨g,hg,rfl⟩ := fieldEnd_surjective B F s
  let f := fieldEndLift A B iso g
  let u := geomPointHom A A f
  let e := modelPointEquiv A B iso
  have he (x : A.points) : e (u x) = (fieldEnd B F g).val (e x) :=
    fieldEndLift_point A B iso g x
  have cl : IsClosed (u.range : Set A.points) := stoll_points_closed A.variety A f
  letI := A.points_connected
  have hc : Continuous u := pointZariski_continuous A.variety A.variety f
  have conn : IsConnected (u.range : Set A.points) := isConnected_range hc
  letI := modelAction A B iso
  have gal (σ : F ≃ₐ[k] F) : ∀ y ∈ u.range, σ • y ∈ u.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨σ • x, modelMap_equivariant A B iso A B iso f g
      (by simp [f, fieldEndLift, Category.assoc]) σ x⟩
  have ne : u.range ≠ ⊥ := by
    intro hz
    apply hs
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    have hm : u z ∈ u.range := ⟨_,rfl⟩
    rw [hz, AddSubgroup.mem_bot] at hm
    exact (he z).symm.trans ((congrArg e hm).trans (map_zero e))
  have top := (simple u.range cl conn gal).resolve_left ne
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  have hz : z ∈ u.range := by rw [top]; exact AddSubgroup.mem_top z
  obtain ⟨b,hb⟩ := hz
  exact ⟨e b,(he b).symm.trans (congrArg e hb)⟩

variable [Nontrivial A.points]

private theorem scalar_cancel_fieldEnd {V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : V} (hv : v ≠ 0) {a b : ℚ} (h : a • v = b • v) : a = b := by
  apply sub_eq_zero.mp
  exact (smul_eq_zero.mp (show (a - b) • v = 0 by rw [sub_smul, h, sub_self])).resolve_right hv

include iso in
theorem fieldEndCharZero (ff : A.MilneFiniteFlat) : CharZero (fieldEndRing B F) := by
  have hi : Function.Injective (rationalTensor (fieldEndRing B F)) :=
    endTensorInjective (fieldEndRing B F) (fieldEndDivisible A B iso ff)
  have hone : (1 : fieldEndRing B F) ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : A.points)
    let e := modelPointEquiv A B iso
    intro h
    apply hx
    apply e.injective
    rw [map_zero]
    exact congrArg (fun s : fieldEndRing B F => s.val (e x)) h
  have hu : rationalTensor (fieldEndRing B F) 1 ≠ 0 :=
    fun h => hone (hi (h.trans (map_zero _).symm))
  constructor
  intro m n h
  have he := congrArg (rationalTensor (fieldEndRing B F)) h
  rw [← nsmul_one, ← nsmul_one n, map_nsmul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n] at he
  have eq : (m : ℚ) = n := scalar_cancel_fieldEnd hu he
  exact_mod_cast eq

abbrev fieldEndDivision [FiniteDimensional ℚ (ℚ ⊗[ℤ] fieldEndRing B F)]
    (ff : A.MilneFiniteFlat) (simple : modelSimple A B iso) :
    DivisionRing (ℚ ⊗[ℤ] fieldEndRing B F) := by
  letI := fieldEndCharZero A B iso ff
  letI : NoZeroDivisors (ℚ ⊗[ℤ] fieldEndRing B F) :=
    rationalTensor_noZeroDivisors (S := fieldEndRing B F) (by
      intro s t hs h
      by_contra ht
      apply hs
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := fieldEndSurjective A B iso simple t ht y
      exact congrArg (fun r : fieldEndRing B F => r.val x) h)
  exact rationalEndDivisionRing (finiteInverse (S := fieldEndRing B F)
    (endTensorInjective (fieldEndRing B F) (fieldEndDivisible A B iso ff)))

end
end Q484.Curve
