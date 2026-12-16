import Q473Plus.Effect.RegularChart
import Q473Plus.Effect.CanonicalForms
import Q473Plus.Effect.Differentials
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes Module
variable {k K ι J : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
  [Fintype ι] [Fintype J] {n m : ℕ}

theorem general_projective
    (fg : (⊤ : IntermediateField k K).FG) (z : Fin n → K)
    (hz : IsTranscendenceBasis k z) (hm : 0 < m)
    (sections : Option (Fin n) → K) (hne : sections none ≠ 0)
    (ratios : ∀ i, z i = sections (some i) / sections none)
    (x : ι → K) (hx : ∃ i, x i ≠ 0)
    (u v : ι → J → K)
    (cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
    (reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
      v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i))
    (forms : ∀ b : Basis (Fin n) K (KaehlerDifferential k K),
      (∀ i, KaehlerDifferential.D k K (z i) = b i) →
      ∀ i j, x i ≠ 0 → v i j ≠ 0 →
      ∃ (t : Fin n → K) (a : Option (Fin n) → K),
        (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        (∀ l, a l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        (∀ l, sections l = a l *
          (Matrix.of fun h q => b.repr (KaehlerDifferential.D k K (t q)) h).det ^ m)) :
    GeneralType k K := by
  obtain ⟨b,hb⟩ := differential_basis hz
  apply general_of_forms fg z hz b hb hm sections hne ratios
  intro O _ hc
  obtain ⟨i,j,hi,hj,inc⟩ := regular_chart O hc x hx u v cover reg
  obtain ⟨t,a,ht,ha,eq⟩ := forms b hb i j hi hj
  exact ⟨fun l => ⟨t l,inc _ (ht l)⟩, fun l => ⟨a l,inc _ (ha l)⟩,eq⟩

end Q473Plus.Effect.Atlas
