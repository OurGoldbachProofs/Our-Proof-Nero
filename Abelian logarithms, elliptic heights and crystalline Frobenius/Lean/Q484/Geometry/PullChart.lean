import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry
noncomputable section
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A B : Over (Spec (.of K))} {e : fieldSource K ⟶ A} {b : fieldSource K ⟶ B}
  {ρ : Type*} [Fintype ρ]

theorem sectionValue_pull {X Y : Scheme.{u}} (f : Y ⟶ X)
    (U : X.Opens) (s : Γ(X, U)) (x : Spec (.of L) ⟶ Y)
    (hx : x (⊥ : PrimeSpectrum L) ∈ f ⁻¹ᵁ U) :
    sectionValue (f ⁻¹ᵁ U) (f.app U s) x hx = sectionValue U s (x ≫ f) hx := by
  rfl

namespace RegularChart
variable (C : RegularChart A e ρ) (f : B ⟶ A) (hf : b ≫ f = e)

/-- Pull back a coordinate family, in particular along a product projection. -/
def pull (hf : b ≫ f = e) : RegularChart B b ρ where
  U := f.left ⁻¹ᵁ C.U
  he := by
    change pointSupport A (b ≫ f) ∈ C.U
    rw [hf]
    exact C.he
  coord i := f.left.app C.U (C.coord i)

theorem pull_eval (x : Over.mk (fieldSpecMap K L) ⟶ B)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ (C.pull f hf).U) (i : ρ) :
    (C.pull f hf).eval x hx i = C.eval (x ≫ f) hx i :=
  sectionValue_pull f.left C.U (C.coord i) x.left hx

theorem pull_evalK (x : fieldSource K ⟶ B)
    (hx : pointSupport B x ∈ (C.pull f hf).U) (i : ρ) :
    (C.pull f hf).evalK x hx i = C.evalK (x ≫ f) hx i :=
  sectionValue_pull f.left C.U (C.coord i) x.left hx

end RegularChart
end
end Q484.Geometry
