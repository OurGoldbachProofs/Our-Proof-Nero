import Q473Plus.WordLattices
import Q473Plus.PlaneQuotient

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem kernel_primary (analytic : Q473.ModelBridge.GeometricUniformisation)
    {A B : AbelianVariety K} (f : GroundMap A B) (u : GroundMap B A)
    (comp : ∀ x, u.pts (f.pts x) = p • x) :
    Finite f.pts.ker ∧ ∃ a ≤ 2 * A.dim, Nat.card f.pts.ker = p ^ a := by
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  have hp := Fact.out (p := p.Prime)
  obtain ⟨fin,hcard⟩ := A.division_card_eq ι e p hp.pos
  let j : f.pts.ker →+ division A.Points p :=
    f.pts.ker.subtype.codRestrict _ (by
      intro x
      change p • x.val = 0
      rw [← comp,show f.pts x.val = 0 from x.property,map_zero])
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : division A.Points p => z.val) h)
  refine ⟨Finite.of_injective j inj, (Nat.dvd_prime_pow hp).mp ?_⟩
  rw [← hcard]
  exact AddSubgroup.card_dvd_of_injective j inj

end Q473Plus

