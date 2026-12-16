import Q484.Readout.NodeGeometry

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes Q484.Smooth Q484.Local
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {σ : Type} [Fintype σ] {n : ℕ}
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)

local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "h₀" => (flattenShift n)
local notation "i₀" => (Equiv.symm (flattenShift n) (Sum.inl ()))

theorem nodeShear_continuous (z : Fin n → ℂ) : Continuous (nodeShear z) := by
  apply continuous_pi
  intro i
  obtain ⟨u,rfl⟩ := (flattenShift n).symm.surjective i
  rcases u with _ | ⟨_ | c,r⟩ <;>
    simp only [nodeShear, Equiv.apply_symm_apply, sub_zero] <;> fun_prop

theorem nodeShear_zero (z : Fin n → ℂ) : nodeShear z 0 = 0 := by
  funext i
  obtain ⟨u,rfl⟩ := (flattenShift n).symm.surjective i
  rcases u with _ | ⟨_ | c,r⟩ <;> simp [nodeShear]

theorem nodeShear_tendsto (z : Fin n → ℂ) : Tendsto (nodeShear z) (𝓝 0) (𝓝 0) := by
  simpa only [nodeShear_zero] using (nodeShear_continuous z).tendsto 0

theorem nodeTupleShift (x : ℂ) (points : Option (Fin n) → fieldRows E.total ℂ)
    (z : Fin n → ℂ) (ξ : Fin D → ℂ) (w : Fin n → ℂ) :
    nodeTuple (E := E) exp t C x points
      (fun i => MvPolynomial.eval (Sum.elim ξ w) (discAtIdentity h₀ x z i)) =
    Sum.elim (fun _ => x + ξ i₀)
      (fun ji => sectionAt C (C.coord ji.2)
        ((points ji.1 + exp (t.symm (fun r => nodeShear z ξ (Readout.shiftBlock h₀ ji.1 r)))) +
          exp (t.symm (if ji.1 = none then (x + ξ i₀) • w else 0)))) := by
  funext l
  rcases l with ⟨⟩ | ⟨j,i⟩
  · simp [nodeTuple, discAtIdentity]
  · have hv : (fun r => MvPolynomial.eval (Sum.elim ξ w)
        (discAtIdentity h₀ x z (Readout.shiftBlock h₀ j r))) =
        (fun r => nodeShear z ξ (Readout.shiftBlock h₀ j r)) +
          (if j = none then (x + ξ i₀) • w else 0) := by
      funext r
      cases j <;> simp [discAtIdentity, Readout.shiftBlock, nodeShear, mul_comm]
    simp only [nodeTuple, Sum.elim_inr, hv, map_add, add_assoc]

end Q484.Readout
