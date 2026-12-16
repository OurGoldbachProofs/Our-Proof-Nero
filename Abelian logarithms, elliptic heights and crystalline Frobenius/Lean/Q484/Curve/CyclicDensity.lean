import Q484.Curve.CyclicParameters
import Q484.Geometry.DenseMultiple

namespace Q484.Curve
open Geometry
open scoped Classical CategoryTheory.MonObj

/-- Pull density back along the continuous inverse on geometric points.
The ambient topology is a parameter so the power may carry its Zariski
topology even when it differs from the product topology. -/
theorem cyclicDense_of_component {k : Type} [Field k] (B : AbelianVariety k)
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (x : A) (m : ℕ) (H : AddSubgroup A) (e : B.points ≃+ H)
    (compat : letI : TopologicalSpace B.points := schemePointZariski B.variety
              Continuous (fun z : H => e.symm z))
    (inside : (H : Set A) ⊆ closure (AddSubgroup.zmultiples x : Set A))
    (hx : m • x ∈ H) (hc : Continuous (fun y : A => m • y))
    (hs : Function.Surjective (fun y : H => m • y)) :
    B.cyclicDense (e.symm ⟨m • x, hx⟩) := by
  letI : TopologicalSpace B.points := schemePointZariski B.variety
  let z : H := ⟨m • x, hx⟩
  have hd := dense_zmultiples_in_component x m H inside hx hc hs
  have h : Continuous (fun u : H => e.symm u) := compat
  have sub : (AddSubgroup.zmultiples z : Set H) ⊆
      (fun u : H => e.symm u) ⁻¹' closure (AddSubgroup.zmultiples (e.symm z) : Set B.points) := by
    intro u hu
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    exact subset_closure (AddSubgroup.mem_zmultiples_iff.mpr ⟨a, (map_zsmul e.symm a z).symm⟩)
  intro b
  have hb := closure_minimal sub (isClosed_closure.preimage h) (hd (e b))
  change e.symm (e b) ∈ closure (AddSubgroup.zmultiples (e.symm z) : Set B.points) at hb
  rw [e.symm_apply_apply] at hb
  exact hb

theorem cyclic_tuple_witness {k : Type} [Field k] (B : AbelianVariety k)
    {A I : Type*} [AddCommGroup A] [TopologicalSpace (I → A)]
    (x : I → A) (m : ℕ) (H : AddSubgroup (I → A)) (e : B.points ≃+ H)
    (compat : letI : TopologicalSpace B.points := schemePointZariski B.variety
              Continuous (fun z : H => e.symm z))
    (inside : (H : Set (I → A)) ⊆ closure (AddSubgroup.zmultiples x : Set (I → A)))
    (hx : m • x ∈ H) (hc : Continuous (fun y : I → A => m • y))
    (hs : Function.Surjective (fun y : H => m • y)) :
    ∃ (b : B.points) (f : I → B.points →+ A), B.cyclicDense b ∧
      (∀ i, f i b = m • x i) ∧ ∀ i y, f i y = (e y).val i := by
  let f : I → B.points →+ A := fun i =>
    { toFun := fun y => (e y).val i
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro a b; rw [map_add]; rfl }
  refine ⟨_, f, cyclicDense_of_component B x m H e compat inside hx hc hs, ?_, fun _ _ => rfl⟩
  intro i
  change (e (e.symm ⟨m • x, hx⟩)).val i = _
  rw [e.apply_symm_apply]
  rfl

end Q484.Curve
