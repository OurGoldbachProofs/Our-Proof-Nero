import Mathlib

namespace Q484.Rank

open Filter Topology

/-- Section 11. Keep the extra column fixed while perturbing the old columns.
The ambient space need not be finite dimensional. -/
theorem perturb_independent {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (f g : ι → V) (v : V)
    (h : LinearIndependent ℚ (fun i : Option ι => i.elim v f)) :
    ∃ t : ℚ, t ≠ 0 ∧ LinearIndependent ℚ
      (fun i : Option ι => i.elim v (fun j => f j + t • g j)) := by
  classical
  let b : Option ι → V := fun i => i.elim v f
  let a : Option ι → V := fun i => i.elim 0 g
  obtain ⟨p, hp⟩ := (Finsupp.linearCombination ℚ b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let q : V →ₗ[ℚ] (Option ι → ℚ) :=
    LinearMap.pi (fun j => (Finsupp.lapply j).comp p)
  let A : ℚ → Matrix (Option ι) (Option ι) ℚ :=
    fun t => Matrix.of (fun i j => q (b i + t • a i) j)
  have hzero : A 0 = 1 := by
    ext i j
    have hi := DFunLike.congr_fun hp (Finsupp.single i (1 : ℚ))
    change p (Finsupp.linearCombination ℚ b (Finsupp.single i 1)) = _ at hi
    simp only [Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at hi
    change p (b i + (0 : ℚ) • a i) j = _
    simp [hi, Matrix.one_apply, Finsupp.single_apply]
  have hc : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous (fun t : ℚ => q (b i + t • a i) j)
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hd : (A 0).det ≠ 0 := by simp [hzero]
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℚ), (A t).det ≠ 0 :=
    (hc.matrix_det.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℚ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, hd'⟩ := (hn.and he).exists
  refine ⟨t, ht, ?_⟩
  have hl : LinearIndependent ℚ (fun i => b i + t • a i) :=
    LinearIndependent.of_comp q (Matrix.linearIndependent_rows_of_det_ne_zero hd')
  have eq : (fun i => b i + t • a i) =
      (fun i : Option ι => i.elim v (fun j => f j + t • g j)) := by
    funext i
    cases i <;> simp [a, b]
  exact eq ▸ hl

end Q484.Rank
