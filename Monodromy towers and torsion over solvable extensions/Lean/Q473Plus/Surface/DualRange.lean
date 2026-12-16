import Q473Plus.Surface.DualFrame

namespace Q473Plus.Surface
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem dualFrame_range (G H : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (F : (SurfaceEnd p)ˣ) (V : Subgroup G) (eq : H = V.map G.subtype) :
    (dualFrame H F).range = V.map (dualFrame G F) := by
  ext u
  constructor
  · rintro ⟨g,rfl⟩
    have hg : g.val ∈ V.map G.subtype := by rw [← eq]; exact g.property
    obtain ⟨x,hx,ex⟩ := hg
    refine ⟨x,hx,?_⟩
    change x.val = g.val at ex
    apply Units.ext
    change F.val * rationalOperator p (x.val⁻¹).valᵀ * (F⁻¹).val =
      F.val * rationalOperator p (g.val⁻¹).valᵀ * (F⁻¹).val
    rw [ex]
  · rintro ⟨x,hx,rfl⟩
    have mem : x.val ∈ H := by rw [eq]; exact ⟨x,hx,rfl⟩
    exact ⟨⟨x.val,mem⟩,rfl⟩

theorem dualFrame_injective (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (F : (SurfaceEnd p)ˣ) : Function.Injective (dualFrame G F) := by
  intro x y h
  have e := (MulAut.conj F).injective h
  have u := congrArg Units.val e
  change rationalOperator p (x.val⁻¹).valᵀ = rationalOperator p (y.val⁻¹).valᵀ at u
  apply Subtype.ext
  apply inv_injective
  apply Units.ext
  exact Matrix.transpose_injective (rationalOperator_inj p u)

end Q473Plus.Surface

