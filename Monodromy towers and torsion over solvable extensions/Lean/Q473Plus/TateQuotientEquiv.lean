import Q473Plus.TateLift
import Q473.Variety.Divisibility

namespace Q473Plus
open Q473.Main Q473.PrimeBridge Q473.DepthBridge Q473.Variety

variable {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K} {p : ℕ} [Fact p.Prime]

noncomputable def tateProjection (f : GroundMap A B) (p n : ℕ) :
    quotientTate f.pts p →+ killedBy B.Points p n where
  toFun a := ⟨f.pts (a.val (n+1)),by
    change p^n • f.pts (a.val (n+1)) = 0
    rw [← map_nsmul,Nat.add_comm n 1,tate_step]
    exact a.property.2.2⟩
  map_zero' := Subtype.ext (map_zero f.pts)
  map_add' a b := Subtype.ext (map_add f.pts _ _)

theorem tate_quotient_equiv (analytic : Q473.ModelBridge.GeometricUniformisation)
    (f : GroundMap A B) (u : GroundMap B A) (sur : Function.Surjective f.pts)
    (comp : ∀ x, u.pts (f.pts x) = p • x) (n : ℕ) :
    Nonempty ((quotientTate f.pts p ⧸ ((p^n : ℕ) • AddMonoidHom.id (quotientTate f.pts p)).range)
      ≃+ killedBy B.Points p n) := by
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  have div := A.divisible_of_uniformisation ι e p (Fact.out : p.Prime).pos
  have kill : ∀ x ∈ f.pts.ker, p • x = 0 := by
    intro x h
    rw [← comp,show f.pts x = 0 from h,map_zero]
  have onto : Function.Surjective (tateProjection f p n) := by
    intro y
    obtain ⟨a,ha⟩ := tate_lift f.pts sur kill div n y.val y.property
    exact ⟨a,Subtype.ext ha⟩
  have hk : (tateProjection f p n).ker =
      ((p^n : ℕ) • AddMonoidHom.id (quotientTate f.pts p)).range := by
    ext a
    rw [AddMonoidHom.mem_ker,Subtype.ext_iff]
    change f.pts (a.val (n+1)) = 0 ↔ ∃ b : quotientTate f.pts p, p^n • b = a
    rw [tate_kernel kill a n]
    exact exists_congr fun b => eq_comm
  rw [← hk]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ onto⟩

end Q473Plus

