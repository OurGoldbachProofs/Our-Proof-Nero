import Q484.Readout.GridCircleJet
import Q484.FourierCut.NodeDirections
import Q484.Local.DiscSubstitution

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes Q484.Smooth Q484.Local
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {σ : Type} [Fintype σ] {n N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)

local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "h₀" => (flattenShift n)
local notation "i₀" => (Equiv.symm (flattenShift n) (Sum.inl ()))

noncomputable def nodeTuple (x : ℂ) (points : Option (Fin n) → fieldRows E.total ℂ)
    (ξ : Fin D → ℂ) : Unit ⊕ (Option (Fin n) × σ) → ℂ :=
  Sum.elim (fun _ => x + ξ i₀)
    (fun ji => sectionAt C (C.coord ji.2)
      (points ji.1 + exp (t.symm (fun r => ξ (Readout.shiftBlock h₀ ji.1 r)))))

noncomputable def nodeShear (z : Fin n → ℂ) (ξ : Fin D → ℂ) (i : Fin D) : ℂ :=
  ξ i - (match h₀ i with
    | .inr (none,r) => ξ i₀ * z r
    | _ => 0)

theorem nodeGridTuple (y : FullGrid (Fin n) N) (z : Fin n → ℂ) (ξ : Fin D → ℂ)
    (points : Option (Fin n) → fieldRows E.total ℂ)
    (hp : ∀ j, points j = exp (t.symm (gridLog e t 0 y j))) :
    gridGenerators (E := E) exp e t 0 C
      ((fun i => (Q484.FourierCut.gridPoint (flattenOne n N y) i : ℂ)) +
        ∑ j, ξ j • symbolDirections (shiftBasisMatrix h₀ e t (t.symm z)) j) =
    nodeTuple (E := E) exp t C ((y.1.val : ℂ) / N) points (nodeShear z ξ) := by
  let p := fun i => (Q484.FourierCut.gridPoint (flattenOne n N y) i : ℂ)
  let v := ∑ j, ξ j • symbolDirections (shiftBasisMatrix h₀ e t (t.symm z)) j
  funext l
  rcases l with ⟨⟩ | ⟨j,i⟩
  · change (p + v) (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0,.inl ())) =
      (y.1.val : ℂ) / N + nodeShear z ξ i₀
    rw [Pi.add_apply, show v (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0,.inl ())) = ξ i₀ from
      fourierDirection_mark e t (t.symm z) ξ]
    simp only [p,Q484.FourierCut.gridPoint,flattenOne_apply,fullGridFlatten_index,fullGridEquiv_inl,
      nodeShear,Equiv.apply_symm_apply,sub_zero]
    push_cast
    <;> rfl
  · let M := gridComplexLift e t 0 (0 : Fin 1) j
    have hc : chartCoordinates (E := E) exp t C 0 M (p + v) i =
        sectionAt C (C.coord i) (0 + exp (t.symm (M (p + v)))) := by
      unfold chartCoordinates sectionAt
      split <;> rfl
    have hp' : M p = gridLog e t 0 y j :=
      gridComplexLift_gridPoint e t 0 (fun _ : Fin 1 => y) 0 j
    have hv : M v = fun r => nodeShear z ξ (Readout.shiftBlock h₀ j r) := by
      unfold M v
      rw [nodeDirections_lift]
      funext r
      cases j <;> simp [nodeShear, Readout.shiftBlock, mul_comm]
    change chartCoordinates (E := E) exp t C 0 M (p + v) i =
      sectionAt C (C.coord i) (points j + exp (t.symm (fun r => nodeShear z ξ (Readout.shiftBlock h₀ j r))))
    rw [hc, zero_add, map_add M, hp', hv, map_add, map_add, hp]

end Q484.Readout


