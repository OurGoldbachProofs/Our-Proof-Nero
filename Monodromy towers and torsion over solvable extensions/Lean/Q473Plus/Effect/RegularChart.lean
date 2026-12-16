import Q473Plus.Effect.ValuationChart
namespace Q473Plus.Effect.Atlas
variable {k K ι J : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype J]

theorem regular_chart (O : ValuationSubring K) (hc : ∀ c : k, algebraMap k K c ∈ O)
    (x : ι → K) (hx : ∃ i, x i ≠ 0)
    (u v : ι → J → K)
    (cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
    (reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
      v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i)) :
    ∃ i j, x i ≠ 0 ∧ v i j ≠ 0 ∧
      ∀ y ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i)), y ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hc }
  obtain ⟨i,hi,h⟩ := projective_center O x hx
  have hin : Algebra.adjoin k (Set.range fun l => x l / x i) ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨l,rfl⟩
    exact h l
  let a : J → O := fun j => ⟨u i j,hin (reg i hi j).1⟩
  let b : J → O := fun j => ⟨v i j,hin (reg i hi j).2⟩
  have eq : ∑ j, a j * b j = 1 := by
    apply Subtype.ext
    change O.toSubring.subtype (∑ j, a j * b j) = O.toSubring.subtype 1
    rw [map_sum,map_one]
    exact cover i hi
  obtain ⟨j,hj⟩ := unit_in_cover O a b eq
  have hv : IsUnit (v i j) := hj.map O.toSubring.subtype
  have inv : (v i j)⁻¹ ∈ O := by
    obtain ⟨t,ht⟩ := hj.exists_left_inv
    have htv : (t:K) * v i j = 1 := congrArg Subtype.val ht
    rw [inv_eq_of_mul_eq_one_left htv]
    exact t.property
  refine ⟨i,j,hi,hv.ne_zero,?_⟩
  change Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i)) ≤ A
  apply Algebra.adjoin_le
  exact Set.insert_subset inv (by rintro _ ⟨l,rfl⟩; exact h l)

end Q473Plus.Effect.Atlas

