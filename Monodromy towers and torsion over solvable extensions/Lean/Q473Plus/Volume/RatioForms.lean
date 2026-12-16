import Q473Plus.Volume.HyperplaneKernel
import Q473Plus.Effect.ProjectiveSections
open Module Filter Topology
namespace Q473Plus.Volume
open Q473Plus.Effect.Atlas
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
inductive VanishingForm (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  | charts {n m r s : ℕ} (x : Fin r → K) (o : Fin r) (idx : Fin n → Fin r)
    (hx : x o ≠ 0) (hz : IsTranscendenceBasis k (fun l => x (idx l) / x o))
    (hm : 0 < m) (g : K) (hg : g ≠ 0) (u v : Fin r → Fin s → K)
    (cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
    (reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
      v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i))
    (form : ∀ b : Basis (Fin n) K (KaehlerDifferential k K),
      (∀ i, KaehlerDifferential.D k K (x (idx i) / x o) = b i) →
      ∀ i j, x i ≠ 0 → v i j ≠ 0 →
      ∃ (t : Fin n → K) (a : K),
        (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        a ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i)) ∧
        g = a * (x o / x i) *
          (Matrix.of fun h q => b.repr (KaehlerDifferential.D k K (t q)) h).det ^ m) :
      VanishingForm k K

theorem VanishingForm.sections (h : VanishingForm k K) : ProjectiveSections k K := by
  cases h with
  | charts x o idx hx hz hm g hg u v cover reg form =>
    let f := fun l => Option.elim l o idx
    refine ProjectiveSections.ofCharts _ hz hm (fun l => g * (x (f l) / x o))
      ?_ ?_ x ⟨o,hx⟩ u v cover reg ?_
    · simpa [f,hx] using hg
    · intro i
      change x (idx i) / x o = g * (x (idx i) / x o) / (g * (x o / x o))
      rw [div_self hx,mul_one,mul_div_cancel_left₀ _ hg]
    · intro b hb i j hi hj
      obtain ⟨t,a,ht,ha,eq⟩ := form b hb i j hi hj
      refine ⟨t,fun l => a * (x (f l) / x i),ht,fun l => ?_,fun l => ?_⟩
      · exact mul_mem ha (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨f l,rfl⟩))
      · rw [eq]
        field_simp
end Q473Plus.Volume
