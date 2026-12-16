import Q484.Curve.UnequalKernel
import Q484.Curve.BlockGeometry

namespace Q484.Curve
open Module

theorem repeated_rows_span {U : Type*} [AddCommGroup U] {a t : ℕ}
    (p : U →+ (Fin a → ℂ))
    (full : Submodule.span ℂ (Set.range p) = ⊤) :
    Submodule.span ℂ (Set.range fun x : Fin t → U =>
      fun i : Fin t × Fin a => p (x i.1) i.2) = ⊤ := by
  let W := Submodule.span ℂ (Set.range fun x : Fin t → U =>
      fun i : Fin t × Fin a => p (x i.1) i.2)
  let f (j : Fin t) : (Fin a → ℂ) →ₗ[ℂ] (Fin t × Fin a → ℂ) :=
    { toFun := fun y i => if i.1 = j then y i.2 else 0
      map_add' := by intros; ext i; by_cases h : i.1 = j <;> simp [h]
      map_smul' := by intros; ext i; by_cases h : i.1 = j <;> simp [h] }
  have h (j : Fin t) : Submodule.span ℂ (Set.range p) ≤ W.comap (f j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    apply Submodule.subset_span
    refine ⟨Pi.single j x, ?_⟩
    ext i
    by_cases hi : i.1 = j <;> simp [f,Pi.single_apply,hi]
  apply top_unique
  intro y _
  have he : y = ∑ j, f j (fun k => y (j,k)) := by
    ext i
    simp [Finset.sum_apply,f]
  rw [he]
  exact W.sum_mem (fun j _ => h j (by rw [full]; exact Submodule.mem_top))

/-- The usual simple Artinian module classification is only used through
a finite direct power of U being free over S. -/
theorem amplified_column_bound
    {S U : Type*} [Ring S] [Algebra ℚ S] [FiniteDimensional ℚ S]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] [Module S U]
    [IsScalarTower ℚ S U] {a n t r : ℕ} (ht : 0 < t)
    (B : Basis (Fin r) S (Fin t → U))
    (p : U →+ (Fin n → Fin a → ℂ)) (j : Fin n)
    (act : ∀ u : S, ∃ c : Fin n → ℂ, ∀ x : U, p (u • x) j = ∑ k, c k • p x k)
    (full : Submodule.span ℂ (Set.range fun x => p x j) = ⊤) :
    a * finrank ℚ S ≤ finrank ℚ U * n := by
  let q : U →+ (Fin a → ℂ) := (Pi.evalAddMonoidHom _ j).comp p
  let P : (Fin t → U) →+ (Fin n → Fin t × Fin a → ℂ) :=
    { toFun := fun x k i => p (x i.1) k i.2
      map_zero' := by ext k i; simp
      map_add' := by intros; ext k i; simp }
  let rows : Fin n × Fin r → Fin t × Fin a → ℂ := fun s => P (B s.2) s.1
  let W := Submodule.span ℂ (Set.range rows)
  have h : Submodule.span ℂ (Set.range fun x => P x j) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change P x j ∈ W
    rw [← B.sum_repr x, map_sum, Finset.sum_apply]
    apply W.sum_mem
    intro i _
    obtain ⟨c,hc⟩ := act (B.repr x i)
    have he : P (B.repr x i • B i) j = ∑ k, c k • P (B i) k := by
      ext l
      simpa [P,Finset.sum_apply] using congrFun (hc (B i l.1)) l.2
    rw [he]
    exact W.sum_mem (fun k _ => W.smul_mem _ (Submodule.subset_span ⟨(k,i),rfl⟩))
  have hfull : Submodule.span ℂ (Set.range fun x => P x j) = ⊤ := repeated_rows_span q full
  have htop : W = ⊤ := top_unique (hfull ▸ h)
  have hrow : finrank ℂ W ≤ n*r := by
    unfold W
    rw [← Fintype.range_linearCombination ℂ rows]
    simpa using LinearMap.finrank_range_le (Fintype.linearCombination ℂ rows)
  rw [htop] at hrow
  have hta : t*a ≤ n*r := by simpa using hrow
  have hdim : t * finrank ℚ U = r * finrank ℚ S := by
    simpa [Module.finrank_pi_fintype] using (B.equivFun.restrictScalars ℚ).finrank_eq
  apply le_of_mul_le_mul_left _ ht
  calc
    t * (a * finrank ℚ S) = t*a * finrank ℚ S := by ring
    _ ≤ n*r * finrank ℚ S := Nat.mul_le_mul_right _ hta
    _ = t * (finrank ℚ U * n) := by rw [mul_assoc, ← hdim]; ring

end Q484.Curve
