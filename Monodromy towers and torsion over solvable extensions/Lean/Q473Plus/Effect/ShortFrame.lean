import Q473Plus.Effect.GramProduct
import Q473.Polar.Gap

namespace Q473Plus.Effect.RankTables
open Matrix Module Submodule Q473.Polar
variable {r : ℕ} {L V : Type*} [Ring L] [NormedAddCommGroup V]
  [Module ℚ V] [FiniteDimensional ℚ V]

theorem select_short (j : L →+ V) (B : ℝ)
    (attained : r ≤ finrank ℚ (shortSpan j.range B)) :
    ∃ v : Fin r → L, ∀ i,
      j (v i) ∉ Submodule.span ℚ (j '' (v '' Set.Iio i)) ∧ ‖j (v i)‖ ≤ B := by
  classical
  have rank (v : Fin r → L) (i : Fin r) :
      ∃ x, j x ∉ Submodule.span ℚ (j '' (v '' Set.Iio i)) ∧ ‖j x‖ ≤ B := by
    let w : Fin i.val → V := fun l => j (v ⟨l.val,lt_trans l.isLt i.isLt⟩)
    let W := span ℚ (Set.range w)
    have bound : finrank ℚ W ≤ i.val :=
      (finrank_range_le_card (R := ℚ) w).trans (Fintype.card_fin i.val).le
    have sub : span ℚ (j '' (v '' Set.Iio i)) ≤ W := by
      apply span_le.mpr
      rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
      exact subset_span (Set.mem_range.mpr ⟨⟨l.val,hl⟩,rfl⟩)
    by_contra h
    have incl : shortSpan j.range B ≤ W := by
      apply span_le.mpr
      rintro _ ⟨⟨x,rfl⟩,hx⟩
      apply sub
      exact of_not_not (fun hn => h ⟨x,hn,hx⟩)
    exact i.isLt.not_ge (attained.trans ((Submodule.finrank_mono incl).trans bound))
  suffices step : ∀ n : ℕ, n ≤ r → ∃ v : Fin r → L, ∀ i : Fin r, i.val < n →
      j (v i) ∉ Submodule.span ℚ (j '' (v '' Set.Iio i)) ∧
      ‖j (v i)‖ ≤ B by
    obtain ⟨v,hv⟩ := step r le_rfl
    exact ⟨v,fun i => hv i i.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ => 0, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    intro hn
    obtain ⟨v,hv⟩ := ih (by omega)
    let t : Fin r := ⟨n,hn⟩
    obtain ⟨z,hz⟩ := rank v t
    refine ⟨Function.update v t z,?_⟩
    intro i hi
    have le : i ≤ t := Nat.le_of_lt_succ hi
    have prior : Function.update v t z '' Set.Iio i = v '' Set.Iio i := by
      apply Set.EqOn.image_eq
      intro l hl
      exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hl le)) _ _
    rw [prior]
    rcases le.eq_or_lt with h|h
    · subst i
      rw [Function.update_self]
      exact hz
    · rw [Function.update_of_ne h.ne]
      exact hv i h


theorem independent_short (j : L →+ V) (v : Fin r → L)
    (outside : ∀ i, j (v i) ∉ Submodule.span ℚ (j '' (v '' Set.Iio i)))
    (z : Fin r → ℤ) (sum : (∑ t, z t • v t) = 0) : z = 0 := by
  classical
  let S := Finset.univ.filter (fun t => z t ≠ 0)
  by_contra h
  have nonempty : S.Nonempty := by
    by_contra! he
    apply h
    funext t
    by_contra ht
    have mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    simp [he] at mem
  let t := S.max' nonempty
  have nz : z t ≠ 0 := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  let W := Submodule.span ℚ (j '' (v '' Set.Iio t))
  have rest : (∑ l ∈ Finset.univ.erase t, z l • j (v l)) ∈ W := by
    apply W.sum_mem
    intro l hl
    by_cases hn : z l = 0
    · rw [hn,zero_smul]; exact W.zero_mem
    have le : l ≤ t := Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    have lt : l < t := lt_of_le_of_ne le (Finset.mem_erase.mp hl).1
    exact W.toAddSubgroup.zsmul_mem
      (Submodule.subset_span (Set.mem_image_of_mem j (Set.mem_image_of_mem v lt))) _
  have eq := congrArg j sum
  simp only [map_sum,map_zsmul,map_zero] at eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at eq
  have mem : z t • j (v t) ∈ W := (eq_neg_of_add_eq_zero_left eq).symm ▸ W.neg_mem rest
  rw [← Int.cast_smul_eq_zsmul ℚ] at mem
  have hr : (z t : ℚ) ≠ 0 := by exact_mod_cast nz
  apply outside t
  simpa [smul_smul,hr] using W.smul_mem (z t : ℚ)⁻¹ mem


theorem short_frame (j : L →+ V) (B : ℝ)
    (attained : r ≤ finrank ℚ (shortSpan j.range B))
    (E : L ≃+ (Fin r → ℤ)) :
    ∃ b : Fin r → L, (∀ i, ‖j (b i)‖ ≤ B) ∧
      (∀ x, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin r → ℤ, n • x = ∑ i, c i • b i) ∧
      (∀ c : Fin r → ℤ, (∑ i, c i • b i) = 0 → c = 0) := by
  obtain ⟨b,hb⟩ := select_short j B attained
  have ind := independent_short j b (fun i => (hb i).1)
  refine ⟨b,fun i => (hb i).2,?_,ind⟩
  let P : Matrix (Fin r) (Fin r) ℤ := fun i t => E (b t) i
  have nz : P.det ≠ 0 := by
    intro h
    obtain ⟨z,hz,hker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := P)).mpr h
    apply hz
    apply ind
    apply E.injective
    rw [map_sum,map_zero]
    refine Eq.trans ?_ hker
    funext i
    simp only [Finset.sum_apply,map_zsmul,Pi.smul_apply]
    simp only [zsmul_eq_mul,
      Int.cast_id,Matrix.mulVec,dotProduct,P]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  intro x
  refine ⟨P.det,nz,P.adjugate *ᵥ E x,?_⟩
  apply E.injective
  rw [map_zsmul]
  exact (gram_scale b E.toAddMonoidHom P (fun _ _ => rfl) (E x)).symm

end Q473Plus.Effect.RankTables
