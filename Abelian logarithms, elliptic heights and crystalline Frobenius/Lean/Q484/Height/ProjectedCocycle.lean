import Q484.Height.DivisionCocycle

namespace Q484.Height

variable {E A Γ : Type*} [AddCommGroup E] [AddCommGroup A]
  [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A]
  (N : ℕ) (p : E →+ A) (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
  (R Q : E) (hQ : N • Q = R) (fixed : ∀ g : Γ, g • R = R)

theorem projected_cocycle (g : Γ) :
    torsionProjection N p (divisionCocycle N R Q hQ fixed g) =
      divisionCocycle N (p R) (p Q) (by rw [← map_nsmul,hQ])
        (fun a => (comm a R).symm.trans (congrArg p (fixed a))) g := by
  apply Subtype.ext
  change p (g • Q - Q) = g • p Q - p Q
  rw [map_sub,comm]

include comm in
theorem pure_projection (pure : ∀ (g : Γ) (z : A), N • z = 0 → g • z = z)
    (g : Γ) (y : killedBy N E) :
    torsionProjection N p (torsionTranslate N g y) = torsionProjection N p y := by
  apply Subtype.ext
  change p (g • y.val) = p y.val
  rw [comm]
  exact pure g _ (torsionProjection N p y).property

/- The projected Kummer difference can be computed using any elliptic
division point in the pure torsion field extension. -/
include comm hQ in
theorem projected_cocycle_any (pure : ∀ (g : Γ) (z : A), N • z = 0 → g • z = z)
    (q : A) (hq : N • q = p R) (g : Γ) :
    (torsionProjection N p (divisionCocycle N R Q hQ fixed g)).val = g • q - q := by
  have h := pure g (p Q - q) (by rw [smul_sub,← map_nsmul,hQ,hq,sub_self])
  rw [smul_sub] at h
  change p (g • Q - Q) = g • q - q
  rw [map_sub,comm]
  calc
    _ = (g • p Q - g • q) - (p Q - q) + (g • q - q) := by abel
    _ = _ := by rw [h,sub_self,zero_add]

end Q484.Height

