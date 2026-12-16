import Q484.Spread.ChartGood

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped TensorProduct
namespace Q484.Spread
noncomputable section

private theorem transport_germ {Z : Scheme} (z w : Z) (h : z = w)
    (U : Z.Opens) (s : Γ(Z, U)) (hz : z ∈ U) (hw : w ∈ U) :
    (Z.presheaf.stalkCongr (.of_eq h)).hom (Z.presheaf.germ U z hz s) =
      Z.presheaf.germ U w hw s := by
  subst w
  simp

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  {e : fieldSource F ⟶ X} {d : fieldSource K ⟶ Y}
  {ρ : Type} [Fintype ρ]
  (C : RegularChart X e ρ) (π : Y.left ⟶ X.left)
  (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left)

def localPull : Lie.localRing X e →+* Lie.localRing Y d :=
  ((X.left.presheaf.stalkCongr (.of_eq (support_pull π e d h₀).symm)).hom ≫
    π.stalkMap (pointSupport Y d)).hom

theorem localPull_germ (i : ρ) :
    localPull π h₀ (C.germ i) = (pullChart C π h₀).germ i := by
  have hh : π (pointSupport Y d) ∈ C.U := (pullChart C π h₀).he
  exact (congrArg (fun a => π.stalkMap (pointSupport Y d) a)
    (transport_germ (Z := X.left) _ _ (support_pull π e d h₀).symm
      C.U (C.coord i) C.he hh)).trans
        (π.germ_stalkMap_apply C.U (pointSupport Y d) hh (C.coord i))

theorem chartGood_descend_stalk [FiniteDimensional F (lieSpace X e)]
    (T : (K ⊗[F] lieSpace X e) ≃ₗ[K] lieSpace Y d)
    (hT : ∀ v a, Lie.eval Y d (T (1 ⊗ₜ[F] v)) (localPull π h₀ a) =
      algebraMap F K (Lie.eval X e v a))
    (hg : chartGood (pullChart C π h₀)) : chartGood C := by
  refine chartGood_descend C π h₀ T ?_ hg
  intro v i
  rw [← localPull_germ C π h₀ i]
  exact hT v (C.germ i)

end
end Q484.Spread
