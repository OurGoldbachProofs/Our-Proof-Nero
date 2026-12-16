import Q484.Geometry.AdaptedParameters

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

variable {K : Type} [Field K]

section
variable (X : Over (Spec (.of K))) (e : fieldSource K ⟶ X)
  [FiniteDimensional K (lieSpace X e)]

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem germDifferential_surjective : Function.Surjective (germDifferential X e) := by
  let T : Lie.localRing X e →ₗ[K] Dual K (lieSpace X e) := {
    toFun := germDifferential X e
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro v
      let d : Derivation K (Lie.localRing X e) K := v
      exact d.map_add a b
    map_smul' := by
      intro c a
      apply LinearMap.ext
      intro v
      let d : Derivation K (Lie.localRing X e) K := v
      exact d.map_smul c a }
  change Function.Surjective T
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← germDifferentials_span X e]
  exact Submodule.span_le.mpr (fun _ h => h)

/-- Realize prescribed covectors by functions vanishing at the given point. -/
theorem chart_of_differentials {ρ : Type} [Fintype ρ] (f : ρ → Dual K (lieSpace X e)) :
    ∃ C : RegularChart X e ρ, (∀ i, C.evalK e C.he i = 0) ∧
      ∀ i, germDifferential X e (C.germ i) = f i := by
  choose a ha using fun i => germDifferential_surjective X e (f i)
  obtain ⟨B, hB⟩ := chart_of_germs X e a
  have h (i : ρ) : ∃ s : Γ(X.left, B.U), sectionValue B.U s e.left B.he = 0 ∧
      germDifferential X e (X.left.presheaf.germ B.U _ B.he s) = f i := by
    let c := B.evalK e B.he i
    refine ⟨B.coord i - X.left.presheaf.map (homOfLE (show B.U ≤ ⊤ from le_top)).op
      (baseConstant X c), ?_, ?_⟩
    · have hsub (s t : Γ(X.left, B.U)) :
          sectionValue B.U (s - t) e.left B.he =
            sectionValue B.U s e.left B.he - sectionValue B.U t e.left B.he := by
        unfold sectionValue
        rw [map_sub, map_sub]
      rw [hsub, sectionValue_restrict, sectionValue_baseConstant]
      exact sub_self c
    · rw [map_sub, X.left.presheaf.germ_res_apply]
      refine (differential_sub_constant X e (B.germ i) c).trans ?_
      rw [hB, ha]
  choose s hs using h
  exact ⟨⟨B.U, B.he, s⟩, fun i => (hs i).1, fun i => (hs i).2⟩

end

theorem VectorExtension.basisChart {A : AbelianVariety K} (E : VectorExtension A)
    {n : ℕ} (b : Basis (Fin n) K (lieSpace E.total E.origin)) :
    ∃ C : E.parameters (Fin n), E.goodParameters C ∧
      ∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i := by
  have := b.finiteDimensional_of_finite
  obtain ⟨C, hz, hc⟩ := chart_of_differentials E.total E.origin b.coord
  have he (v : lieSpace E.total E.origin) (i : Fin n) :
      Lie.eval E.total E.origin v (C.germ i) = b.repr v i :=
    LinearMap.congr_fun (hc i) v
  refine ⟨C, ⟨hz, ?_⟩, he⟩
  have hfun : (fun v : lieSpace E.total E.origin => fun i =>
      Lie.eval E.total E.origin v (C.germ i)) = b.equivFun := funext fun v => funext (he v)
  rw [hfun]
  exact b.equivFun.bijective

end Q484.Geometry
