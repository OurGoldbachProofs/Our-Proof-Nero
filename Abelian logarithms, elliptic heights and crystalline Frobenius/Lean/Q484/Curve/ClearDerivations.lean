import Mathlib

namespace Q484.Curve
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {ι : Type*} [Finite ι]

theorem clearDerivations (R : Type*) [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.FiniteType F R] [Algebra R K] [IsFractionRing R K] [IsScalarTower F R K]
    (D : ι → Derivation F K K) :
    ∃ s : R, s ≠ 0 ∧ ∃ δ : ι → Derivation F R R,
      ∀ i x, algebraMap R K (δ i x) = algebraMap R K s * D i (algebraMap R K x) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType F R).out
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    ((Finset.univ : Finset ι) ×ˢ s) (fun p => D p.1 (algebraMap R K p.2))
  refine ⟨b, nonZeroDivisors.ne_zero b.property, ?_⟩
  suffices h : ∀ i, ∃ δ : Derivation F R R,
      ∀ x, algebraMap R K (δ x) = algebraMap R K b * D i (algebraMap R K x) by
    choose δ hδ using h
    exact ⟨δ, hδ⟩
  intro i
  let d : Derivation F K K := algebraMap R K b • D i
  have int (x : R) : IsLocalization.IsInteger R (d (algebraMap R K x)) := by
    have hm : x ∈ Algebra.adjoin F (s : Set R) := by rw [hs]; trivial
    induction hm using Algebra.adjoin_induction with
    | mem x hx =>
      change IsLocalization.IsInteger R (algebraMap R K b * D i (algebraMap R K x))
      rw [← Algebra.smul_def]
      exact hb (i, x) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hx⟩)
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply F R K,Derivation.map_algebraMap]
      exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
      rw [map_add,map_add]
      exact IsLocalization.isInteger_add hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact IsLocalization.isInteger_add (IsLocalization.isInteger_mul ⟨x,rfl⟩ hy)
        (IsLocalization.isInteger_mul ⟨y,rfl⟩ hx)
  have lift (x : R) : ∃ y : R, algebraMap R K y = d (algebraMap R K x) := int x
  choose g hg using lift
  have inj := IsFractionRing.injective R K
  let L : R →ₗ[F] R :=
    { toFun := g
      map_add' := by intro x y; apply inj; rw [hg,map_add,map_add,map_add,hg,hg]
      map_smul' := by
        intro c x
        change g (c • x) = c • g x
        apply inj
        rw [hg,Algebra.smul_def,Algebra.smul_def,map_mul (algebraMap R K),
          map_mul (algebraMap R K),hg,
          ← IsScalarTower.algebraMap_apply F R K,Derivation.leibniz,Derivation.map_algebraMap,
          smul_zero,add_zero,smul_eq_mul] }
  have hL (x y : R) : L (x*y) = x • L y + y • L x := by
    change g (x*y) = x * g y + y * g x
    apply inj
    rw [hg,map_mul,Derivation.leibniz,map_add,map_mul,map_mul,hg,hg,smul_eq_mul,smul_eq_mul]
  exact ⟨Derivation.mk' L hL, hg⟩

end Q484.Curve
