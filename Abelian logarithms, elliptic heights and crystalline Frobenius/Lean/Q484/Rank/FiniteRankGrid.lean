import Q484.Local.RankMinor

namespace Q484.Rank
open Matrix MvPolynomial

private theorem grid_eval {s d : ℕ} (P : MvPolynomial (Fin s) ℚ)
    (hp : P ≠ 0) (hd : P.totalDegree ≤ d) :
    ∃ c : Fin s → Fin (d + 1), eval (fun i => ((c i).val : ℚ)) P ≠ 0 := by
  classical
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hp)
    (fun t => t.sum fun _ e => e)
  change P.totalDegree = t.degree at he
  let g := fun i : Fin (d + 1) => (i.val : ℚ)
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℚ) = j.val from h)
  let S := Finset.univ.image g
  have hs : S.card = d + 1 := by simp [S, Finset.card_image_of_injective _ hg]
  have hb (i : Fin s) : t i < S.card := by
    rw [hs]
    exact Nat.lt_succ_of_le ((Finsupp.le_degree i t).trans (he.symm.le.trans hd))
  obtain ⟨x,hx,hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P t
    (mem_support_iff.mp ht) he (fun _ => S) hb
  choose c _ hc using fun i => Finset.mem_image.mp (hx i)
  exact ⟨c, by rw [show (fun i => ((c i).val : ℚ)) = x from funext hc]; exact hne⟩

theorem finiteRankGrid {s m n : ℕ} (M : Fin s → Matrix (Fin m) (Fin n) ℚ)
    (a : Fin s → ℚ) :
    ∃ c : Fin s → Fin (min m n + 1),
      (∑ i, a i • M i).rank ≤ (∑ i, ((c i).val : ℚ) • M i).rank := by
  classical
  let A := ∑ i, a i • M i
  obtain ⟨r,c,h⟩ := Q484.Local.exists_rank_minor A
  let N : Matrix (Fin A.rank) (Fin A.rank) (MvPolynomial (Fin s) ℚ) :=
    Matrix.of fun j k => ∑ i, X i * C (M i (r j) (c k))
  have he (x : Fin s → ℚ) : eval x N.det = ((∑ i, x i • M i).submatrix r c).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext j k
    simp [N, Matrix.sum_apply]
  have hn : N.det ≠ 0 := by
    intro hz
    apply h
    rw [← he a, hz, map_zero]
  have hd : N.det.totalDegree ≤ A.rank := by
    rw [Matrix.det_apply']
    apply totalDegree_finsetSum_le
    intro σ _
    apply (totalDegree_mul _ _).trans
    rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin s) ℚ), totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin A.rank, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        change (∑ k, X k * C (M k (r (σ i)) (c i))).totalDegree ≤ 1
        apply totalDegree_finsetSum_le
        intro k _
        exact (totalDegree_mul _ _).trans (by simp)
      _ = _ := by simp
  have hr : A.rank ≤ min m n := le_min (by simpa using A.rank_le_card_height)
    (by simpa using A.rank_le_card_width)
  obtain ⟨b,hb⟩ := grid_eval N.det hn (hd.trans hr)
  rw [he] at hb
  have ht := Matrix.rank_of_det_ne_zero hb
  rw [Fintype.card_fin] at ht
  exact ⟨b, ht.symm.le.trans (Matrix.rank_submatrix_le _ _ _)⟩

end Q484.Rank
