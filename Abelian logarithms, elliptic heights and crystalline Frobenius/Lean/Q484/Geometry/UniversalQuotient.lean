import Q484.Geometry.FinAdapted
import Q484.Geometry.Quotient
import Q484.Geometry.Adapted

namespace Q484.Geometry
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

theorem allPlacesAbelian_of_universal
    (extensions : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety K),
      ∃ E : VectorExtension A, E.universal ∧ FiniteDimensional K (lieSpace E.total E.origin) ∧
        tangentSurjectiveAt E.projection E.origin)
    (small : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
      ∃ U : AddSubgroup E.points, (∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U) ∧
        ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ U)
    (univ : allPlacesUniversalLogarithm) : allPlacesAbelianLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense A g D hd
  obtain ⟨E,hu,hfin,hs⟩ := extensions K A
  obtain ⟨n,C,j,h,hc,hpull⟩ := E.fin_adapted_parameters D hd hs
  obtain ⟨U,hu',cover⟩ := small K A E hu n C hc
  obtain ⟨hπ,H⟩ := univ K p L dense A E hu
  obtain ⟨log,hnorm,hind⟩ := H n C hc
  let π := E.project (fieldSource K)
  let f : E.points →+ (Fin g → L) := {
    toFun := fun x => log x ∘ j
    map_zero' := by funext i; simp
    map_add' := by intro x y; funext i; simp }
  have had := E.adapted_of_pull (L := L) C D j U h hpull hu'
  have hadapt : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ ∀ a : ℕ, 0 < a →
      ∀ᶠ k : ℕ in atTop, (E.parameterValues (L := L) C ((p^k) • ((a*m) • x))) ∘ j =
        A.parameterValues D (π ((p^k) • ((a*m) • x))) := by
    intro x
    obtain ⟨m,hm,hx⟩ := cover x
    refine ⟨m,hm,fun a _ => Eventually.of_forall fun k => ?_⟩
    have hm' : (p^k) • ((a*m) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hx a) (p^k)
    exact had ⟨_,hm'⟩
  have hh : ∀ x, ParameterLimit (K := L) p (A.parameterValues D) (π x) (f x) :=
    fun x => parameterLimit_project p π j (E.parameterValues C) (A.parameterValues D)
      hadapt x (log x) (hnorm x)
  obtain ⟨r,hr,hlim⟩ := parameterLimit_descend p π hπ f (A.parameterValues D) hh
  refine ⟨r,hlim,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hπ y
  rw [hr]
  exact (hind x hy).comp j j.injective

end Q484.Geometry
