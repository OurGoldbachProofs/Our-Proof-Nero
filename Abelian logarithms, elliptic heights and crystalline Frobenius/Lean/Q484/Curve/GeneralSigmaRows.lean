import Q484.Curve.GeneralRowIntersection

namespace Q484.Curve
noncomputable section

variable {K T : Type*} [Field K] [Infinite K] [AddCommGroup T] [Module K T]

/-- A general row test also kills dependence on all other blocks.
For each column use a full-rank input avoiding that column. -/
theorem general_sigma_projected_left_mul {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Nontrivial J] (p F : T →ₗ[K] Matrix I J K)
    (hp : Function.Surjective p) (dim : Fintype.card I < Fintype.card J)
    (test : ∀ x, LinearIndependent K (fun i => p x i) →
      ∀ r, F x r ∈ Submodule.span K (Set.range fun i => p x i)) :
    ∃ C : Matrix I I K, ∀ x, F x = C * p x := by
  classical
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have sec (X) : p (s X) = X := DFunLike.congr_fun hs X
  have kernel (z : T) (hz : p z = 0) : F z = 0 := by
    ext r j
    have hc : Fintype.card I ≤ Fintype.card {k : J // k ≠ j} := by
      rw [Fintype.card_subtype_compl (fun k => k = j)]
      simp
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let X : Matrix I J K := Matrix.of fun i k => if (e i).val = k then 1 else 0
    have full : LinearIndependent K (fun i => X i) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c h i
      have hv : ∑ b, c b * X b (e i).val = 0 := by
        simpa [Finset.sum_apply] using congrFun h (e i).val
      rw [Finset.sum_eq_single i] at hv
      · simpa [X] using hv
      · intro b _ hb
        have ne : (e b).val ≠ (e i).val := fun h => hb (e.injective (Subtype.ext h))
        simp [X,ne]
      · simp
    have zero (y : T) (hy : p y = X) : F y r j = 0 := by
      have ht := test y (by rw [hy]; exact full) r
      rw [hy] at ht
      have le : Submodule.span K (Set.range fun i => X i) ≤
          LinearMap.ker (LinearMap.proj j : (J → K) →ₗ[K] K) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change X i j = 0
        simp [X,(e i).property]
      exact le ht
    have h := zero (s X + z) (by rw [map_add, sec, hz, add_zero])
    rw [map_add, Matrix.add_apply, zero _ (sec X), zero_add] at h
    exact h
  obtain ⟨C,hC⟩ := general_rows_full_rank_left_mul (F.comp s) (by
    intro X hx r
    have h := test (s X) (by rw [sec]; exact hx) r
    rw [sec] at h
    exact h) dim
  refine ⟨C,fun x => ?_⟩
  have h := kernel (x - s (p x)) (by rw [map_sub,sec,sub_self])
  rw [map_sub,sub_eq_zero] at h
  exact h.trans (hC (p x))

variable {m n a : ℕ}

def generalSigmaStack (p : T →ₗ[K] Matrix (Fin n) (Fin a) K) :
    (Fin m → T) →ₗ[K] Matrix (Fin m × Fin n) (Fin a) K where
  toFun v := Matrix.of fun i k => p (v i.1) i.2 k
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

/-- Apply the row test to the combined output, repeated in each group of
rows. Restricting to one summand extracts every individual multiplier. -/
theorem general_sigma_coefficient_rows (p : T →ₗ[K] Matrix (Fin n) (Fin a) K)
    (D : Fin m → T →ₗ[K] Matrix (Fin n) (Fin a) K)
    (hp : Function.Surjective p) (dim : m*n < a)
    (test : ∀ v : Fin m → T, LinearIndependent K (fun i => generalSigmaStack p v i) →
      ∀ r, (∑ j, D j (v j)) r ∈ Submodule.span K (Set.range fun i => generalSigmaStack p v i))
    (j : Fin m) : ∃ C : Matrix (Fin n) (Fin n) K, ∀ x, D j x = C * p x := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨0,fun x => by ext i; exact Fin.elim0 i⟩
  have ha : 1 < a := lt_of_le_of_lt (Nat.mul_pos (Nat.zero_lt_of_lt j.isLt)
    (Nat.pos_of_ne_zero hn)) dim
  let _ : Nontrivial (Fin a) := ⟨⟨⟨0,by omega⟩,⟨1,ha⟩,by simp⟩⟩
  let F : (Fin m → T) →ₗ[K] Matrix (Fin m × Fin n) (Fin a) K :=
    { toFun := fun v => Matrix.of fun i k => (∑ b, D b (v b)) i.2 k
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have onto : Function.Surjective (generalSigmaStack (m := m) p) := by
    intro X
    choose v hv using fun b : Fin m => hp (Matrix.of fun i k => X (b,i) k)
    refine ⟨v, ?_⟩
    ext ⟨b,i⟩ k
    simp [generalSigmaStack,hv]
  obtain ⟨B,hB⟩ := general_sigma_projected_left_mul (generalSigmaStack p) F onto
    (by simpa using dim) (fun v hv r => test v hv r.2)
  refine ⟨Matrix.of fun i l => B (j,i) (j,l),fun x => ?_⟩
  ext i k
  let v : Fin m → T := fun b => if b = j then x else 0
  have hv : ∑ b, D b (v b) = D j x := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro b _ hb
      simp [v,hb]
    · simp
  have h := congrArg (fun Y : Matrix (Fin m × Fin n) (Fin a) K => Y (j,i) k) (hB v)
  change (∑ b, D b (v b)) i k = (B * generalSigmaStack p v) (j,i) k at h
  rw [hv,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single j] at h
  · simpa [Matrix.mul_apply,generalSigmaStack,v] using h
  · intro b _ hb
    simp [generalSigmaStack,v,hb]
  · simp
end
end Q484.Curve
