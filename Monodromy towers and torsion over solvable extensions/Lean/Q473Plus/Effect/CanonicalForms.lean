import Q473Plus.Effect.MIT04
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes Module
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}

noncomputable def dualDeriv (b : Basis (Fin n) K (KaehlerDifferential k K))
    (i : Fin n) : Derivation k K K := (b.coord i).compDer (KaehlerDifferential.D k K)

theorem dual_matrix (z : Fin n → K) (b : Basis (Fin n) K (KaehlerDifferential k K))
    (hb : ∀ i, KaehlerDifferential.D k K (z i) = b i) :
    (Matrix.of fun i j => dualDeriv b i (z j)) = 1 := by
  ext i j
  change b.repr (KaehlerDifferential.D k K (z j)) i = _
  rw [hb, Basis.repr_self_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem general_of_forms
    (fg : (⊤ : IntermediateField k K).FG) (z : Fin n → K)
    (hz : IsTranscendenceBasis k z)
    (b : Basis (Fin n) K (KaehlerDifferential k K))
    (hb : ∀ i, KaehlerDifferential.D k K (z i) = b i)
    (hm : 0 < m)
    (sections : Option (Fin n) → K) (hne : sections none ≠ 0)
    (ratios : ∀ i, z i = sections (some i) / sections none)
    (local_forms : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
      (∀ c : k, algebraMap k K c ∈ O) →
      ∃ (u : Fin n → O) (a : Option (Fin n) → O),
        ∀ j, sections j = (a j : K) *
          (Matrix.of fun i l => b.repr (KaehlerDifferential.D k K (u l)) i).det ^ m) :
    GeneralType k K := by
  have reg (j : Option (Fin n)) : Regular (dualDeriv b) m (sections j) := by
    intro O hO hc
    obtain ⟨u,a,h⟩ := local_forms O hO hc
    exact ⟨a j,u,h j⟩
  refine ⟨fg,n,z,dualDeriv b,m,sections none,hz,dual_matrix z b hb,hm,hne,reg none,?_⟩
  intro i
  rw [ratios, mul_comm, div_mul_cancel₀ _ hne]
  exact reg (some i)

end Q473Plus.Effect.Atlas



