import Q473Plus.Effect.GenericMatrices
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K R S Ω X : Type} [Field K] [CommRing R] [Algebra K R]
    [Field S] [Algebra K S] [Field Ω] [Algebra K Ω] [TopologicalSpace X] [CompactSpace X]
    {ι : Type} [Fintype ι] {a l : ℕ} {m n r : ℕ → ℕ}

def genericStage [DecidableEq K] [DecidableEq S] [Encodable K]
    (L : ℤ × ℤ → Submodule K R)
    (unit : (1 : R) ∈ L (0,0)) (mul : ∀ d e, L d * L e ≤ L (d+e))
    (H : Fin l → R) (basis : L (1,0) = Submodule.span K (Set.range H))
    (ev : X → R →ₐ[K] Ω) (coordinates : ∀ x, ∃ i, ev x (H i) ≠ 0)
    (opens : ∀ b : ℕ, ∀ s ∈ L (b,-1), IsOpen {x | ev x s ≠ 0})
    (charts : ∀ x, ∃ f : R, ev x f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap R (Localization.Away f) '' (⋃ b : ℕ, (L (b,-1) : Set R))))
    (w : ∀ b, Fin (r b) → R) (span : ∀ b : ℕ, L (b,-1) = Submodule.span K (Set.range (w b)))
    (test : ℕ → Bool) (zeroTest : ∀ b, test b = true ↔ ¬ ∃ x, ∀ i, ev x (w b i) = 0)
    (ha : 0 < a) (s : R) (hs : s ∈ L (-1,a))
    (g : R →ₐ[K] S) (V : Submodule K S) (bv : V = Submodule.span K (Set.range (g ∘ H)))
    (hn : ∀ j, g (H j) ≠ 0) (y : ι → S) (degree : ι → ℕ)
    (reg : ∀ i j, y i / g (H j)^(degree i) ∈ Algebra.adjoin K ((fun z => z / g (H j)) '' (V : Set S)))
    (gen : ∀ᶠ b : ℕ in atTop, (L (b,0)).map g.toLinearMap ≤ ⨆ i, Submodule.span K {y i} * V^(b-degree i))
    (P : ∀ b, Fin (n b) → R) (p : ∀ b : ℕ, ∀ i, P b i ∈ L (b,0))
    (F : ∀ b, (Fin (m b) → K) →ₗ[K] R)
    (rangeF : ∀ b : ℕ, LinearMap.range (F b) = L ((b:ℤ)*a,0))
    (inj : ∀ b, Function.Injective (g.toLinearMap.comp (F b)))
    (base : ∀ b, V^b ≤ Submodule.span K (Set.range (g ∘ P b))) :
    Σ b : ℕ, {u : Matrix (Fin (m b)) (Fin a → Fin (n b)) K ×
        Matrix (Fin a → Fin (n b)) (Fin (m b)) K × (Fin l × Fin (r b) → Fin (m b) → K) //
      (∀ x, ∃ i, ev x (w b i) ≠ 0) ∧ u.1 * u.2.1 = 1 ∧
      (∀ q, F b (u.1.col q) = ∏ i, P b (q i)) ∧
      ∀ i j, F b (u.2.2 (i,j)) = s * (H i * w b j ^ a)} := by
  have h (i) : H i ∈ L (1,0) := by rw [basis]; exact Submodule.subset_span ⟨i,rfl⟩
  have t (b : ℕ) (j) : w b j ∈ L (b,-1) := by rw [span]; exact Submodule.subset_span ⟨j,rfl⟩
  let data := fun b => genericMatrices L unit mul (F b) g (inj b) (rangeF b) (P b) (p b) s hs H h (w b) (t b)
  have step (b : ℕ) : L (b,-1) * L (1,0) ≤ L (((b+1 : ℕ) : ℤ),-1) := by
    simpa [Prod.mk_add_mk] using mul ((b:ℤ),-1) (1,0)
  have target (b : ℕ) : LinearMap.range (g.toLinearMap.comp (F b)) ≤
      (L (((b*a : ℕ) : ℤ),0)).map g.toLinearMap := by
    rw [LinearMap.range_comp,rangeF,Nat.cast_mul]
  have ht : ∀ b : ℕ, test b = true ↔ ∀ x, ∃ u ∈ L (b,-1), ev x u ≠ 0 := by
    intro b
    rw [zeroTest,span]
    simp only [not_exists,not_forall,test_sections,ne_eq]
  let hit := regularSearch (L (1,0)) (fun b => L (b,-1)) ev
    (fun x => by rw [basis]; exact (test_sections H (ev x)).mpr (coordinates x))
    step opens (local_generation (fun b => L (b,-1)) ev charts) test ht ha (g ∘ H) V bv hn y degree reg
    (fun b => (L (b,0)).map g.toLinearMap) gen (fun b => (data b).1.val)
    (fun b => g ∘ P b) (fun b => g.toLinearMap.comp (F b)) inj
    (fun b => transport_columns g (F b) (P b) _ (data b).1.property) base target
  refine ⟨hit.1,⟨((data hit.1).1.val,hit.2.val,(data hit.1).2.val),?_,hit.2.property.2,
    (data hit.1).1.property,(data hit.1).2.property⟩⟩
  intro x
  apply (test_sections _ _).mp
  rw [← span]
  exact hit.2.property.1 x
end Q473Plus.Effect
