import Q484.Curve.Rows

namespace Q484.Curve

variable {K I J : Type*} [Field K] [Infinite K] [DecidableEq I]
    [Fintype I] [Fintype J]

/-- Lines 4411–4423. Test against a hyperplane through a given row.
Complete the row by coordinate vectors avoiding the two selected columns. -/
private theorem general_test_pivot
    (F : Matrix I J K →ₗ[K] Matrix I J K)
    (ht : ∀ X : Matrix I J K, LinearIndependent K (fun i => X i) →
      ∀ r, F X r ∈ Submodule.span K (Set.range fun i => X i))
    (dim : Fintype.card I < Fintype.card J)
    (i r : I) (x : J → K) (k l : J) (hk : x k ≠ 0) (hkl : k ≠ l) :
    F (isolatedRow i x) r k * x l = F (isolatedRow i x) r l * x k := by
  classical
  have hcard : Fintype.card I ≤ Fintype.card {j : J // j ≠ l} := by
    rw [Fintype.card_subtype_compl (fun j => j = l)]
    simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : I → J := fun a => Equiv.swap (e i).val k (e a).val
  have inj : Function.Injective f :=
    (Equiv.swap (e i).val k).injective.comp (Subtype.val_injective.comp e.injective)
  have fi : f i = k := Equiv.swap_apply_left _ _
  have fl (a : I) : f a ≠ l := by
    have hfix : Equiv.swap (e i).val k l = l :=
      Equiv.swap_apply_of_ne_of_ne (e i).property.symm hkl.symm
    exact fun h => (e a).property ((Equiv.swap (e i).val k).injective (h.trans hfix.symm))
  let X : K → Matrix I J K := fun t => Matrix.of fun a b =>
    if a = i then t * x b else if f a = b then 1 else 0
  have full (t : K) (ht' : t ≠ 0) : LinearIndependent K (fun a => X t a) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc a
    have eval (j : J) : ∑ b, c b * X t b j = 0 := by
      simpa [Finset.sum_apply] using congrFun hc j
    have ci : c i = 0 := by
      have h := eval (f i)
      rw [Finset.sum_eq_single i] at h
      · simpa [X, fi, ht', hk] using h
      · intro b _ hb
        simp [X, hb, inj.eq_iff]
      · simp
    have h := eval (f a)
    rw [Finset.sum_eq_single a] at h
    · by_cases ha : a = i
      · exact ha.symm ▸ ci
      · simpa [X, ha] using h
    · intro b _ hb
      by_cases hbi : b = i
      · simp [hbi, ci]
      · simp [X, hbi, inj.eq_iff, hb]
    · simp
  let H : Submodule K (J → K) :=
    { carrier := {z | z k * x l = z l * x k}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        change u k * x l = u l * x k at hu
        change v k * x l = v l * x k at hv
        change (u k + v k) * x l = (u l + v l) * x k
        rw [add_mul, add_mul, hu, hv]
      smul_mem' := by
        intro t u hu
        change u k * x l = u l * x k at hu
        change t * u k * x l = t * u l * x k
        rw [mul_assoc, hu, mul_assoc] }
  have mem (t : K) (ht' : t ≠ 0) : F (X t) r ∈ H := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (Set.range fun a => X t a) ≤ H)
      (ht _ (full t ht') r)
    rintro _ ⟨a, rfl⟩
    change X t a k * x l = X t a l * x k
    by_cases ha : a = i
    · simp [X, ha, mul_assoc, mul_comm (x k) (x l)]
    · have hfk : f a ≠ k := fun h => ha (inj (h.trans fi.symm))
      simp [X, ha, hfk, fl]
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,-1} : Finset K)
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht1 : t + 1 ≠ 0 := fun h => ht (by simp [eq_neg_of_add_eq_zero_left h])
  have eq : isolatedRow i x = X (t + 1) - X t := by
    ext a b
    by_cases ha : a = i <;> simp [isolatedRow, X, ha, add_mul]
  change F (isolatedRow i x) r ∈ H
  rw [eq, map_sub]
  exact H.sub_mem (mem (t + 1) ht1) (mem t ht0)
theorem general_rows_full_rank_left_mul [Nontrivial J]
    (F : Matrix I J K →ₗ[K] Matrix I J K)
    (ht : ∀ X : Matrix I J K, LinearIndependent K (fun i => X i) →
      ∀ r, F X r ∈ Submodule.span K (Set.range fun i => X i))
    (dim : Fintype.card I < Fintype.card J) :
    ∃ A : Matrix I I K, ∀ X : Matrix I J K, F X = A * X := by
  apply rows_left_mul
  intro i r x k l
  by_cases h : k = l
  · rw [h]
  by_cases hk : x k = 0
  · by_cases hl : x l = 0
    · simp [hk, hl]
    · exact (general_test_pivot F ht dim i r x l k hl (Ne.symm h)).symm
  exact general_test_pivot F ht dim i r x k l hk h

end Q484.Curve


