import Q473Plus.Lie.ChartCheck
import Q473Plus.Lie.ApproxTree
namespace Q473Plus.Lie.Greenberg
open Polynomial

variable {A B ι τ : Type} [CommRing A] [DecidableEq A] [DecidableEq A[X]]
    [CommRing B] [Algebra ℚ B] [Algebra A B] [IsNoetherianRing B]
    [Fintype ι] [Fintype τ]

def GenericSolution (a : τ → Option ι → Option ι → A) (f : A) (base : Finset A) : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (χ : A →+* E),
    (∀ z ∈ base, χ z = 0) → χ f ≠ 0 → ∃ y : ι → E, ∀ t, form (a t) χ 1 y = 0

theorem generic_tree (U : Submonoid A) [IsLocalization U B]
    (hu : ∀ a ∈ U, ∃ n : ℕ, 0 < n ∧ a = n)
    (a : τ → Option ι → Option ι → A) (f : A) (base : Finset A)
    (solve : GenericSolution a f base) :
    ∃ u, ApproxTree.check (chartTest a) f base u = true := by
  refine ApproxTree.exists_tree (B := B) (chartTest a) f U hu base ?_
  intro F hb hp hf
  let I := rational (algebraMap A B) F
  letI : I.IsPrime := hp
  letI : CharZero (B ⧸ I) := charZero_of_injective_algebraMap (algebraMap ℚ (B ⧸ I)).injective
  let g := (Ideal.Quotient.mk I).comp (algebraMap A B)
  let R := g.range
  let h : A →+* R := g.rangeRestrict
  have ker (z : A) : h z = 0 ↔ algebraMap A B z ∈ I := by
    rw [Subtype.ext_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  let K := FractionRing R
  let E := AlgebraicClosure K
  let χ := (algebraMap K E).comp ((algebraMap R K).comp h)
  have test (z : A) : χ z = 0 ↔ algebraMap A B z ∈ I := by
    rw [← ker]
    simp only [χ,RingHom.comp_apply,map_eq_zero_iff _ (algebraMap K E).injective,
      map_eq_zero_iff _ (IsFractionRing.injective R K)]
  obtain ⟨y,hy⟩ := solve E χ (fun z hz => (test z).mpr
    (Ideal.subset_span ⟨z,hb hz,rfl⟩)) (fun hz => hf ((test f).mp hz))
  exact chart_exists (B := B) (K := K) U hu F h g.rangeRestrict_surjective ker a y hy

end Q473Plus.Lie.Greenberg
