import Q484.Height.PureTorsion
import Q484.Height.ProjectedCocycle

namespace Q484.Height
variable {E A T Γ I : Type} [AddCommGroup E] [AddCommGroup A] [AddCommGroup T]
  [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A] (N : ℕ)

/-- Correct any lift of the elliptic division point by a toric point.
This keeps its projection while meeting the exact marked equation. -/
theorem lift_division_point (i : T →+ E) (p : E →+ A)
    (hp : Function.Surjective p) (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (divides : Function.Surjective (fun z : T => N • z))
    (R : E) (q : A) (hq : N • q = p R) :
    ∃ Q : E, N • Q = R ∧ p Q = q := by
  obtain ⟨y,hy⟩ := hp q
  obtain ⟨z,hz⟩ := (exactness (N • y - R)).mp (by
    rw [map_sub,map_nsmul,hy,hq,sub_self])
  obtain ⟨w,hw⟩ := divides z
  change N • w = z at hw
  refine ⟨y - i w,?_,?_⟩
  · rw [smul_sub,← map_nsmul,hw,hz,sub_sub_cancel]
  · rw [map_sub,hy,(exactness (i w)).mpr ⟨w,rfl⟩,sub_zero]

theorem projected_coordinate (p : E →+ (I → A))
    (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (R Q : E) (hQ : N • Q = R) (fixed : ∀ g : Γ, g • R = R)
    (q : I → A) (lift : p Q = q)
    (basis : killedBy N A ≃+ (ZMod N × ZMod N))
    (g : Γ) (u : I → ZMod N × ZMod N)
    (hg : ∀ j, g • q j - q j = (basis.symm (u j)).val) :
    coordinateKilledBy N I basis (torsionProjection N p (divisionCocycle N R Q hQ fixed g)) = u := by
  funext j
  apply basis.symm.injective
  change basis.symm (basis _) = basis.symm (u j)
  rw [basis.symm_apply_apply]
  apply Subtype.ext
  change p (g • Q - Q) j = (basis.symm (u j)).val
  rw [map_sub,comm,lift]
  exact hg j

end Q484.Height

