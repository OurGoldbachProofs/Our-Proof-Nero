import Q484.MovingCompare.Basis
import Q484.MovingCompare.Chain

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping
noncomputable section

private theorem clear {ι : Type} [Fintype ι] (x : ι → ℚ) :
    ∃ m : ℤ, 0 < m ∧ ∃ z : ι → ℤ, ∀ i, (m : ℚ) * x i = z i := by
  classical
  let m : ℤ := ∏ i, ((x i).den : ℤ)
  have hm : 0 < m := Finset.prod_pos fun i _ => by exact_mod_cast (x i).den_pos
  have div (j : ι) : ((x j).den : ℤ) ∣ m :=
    Finset.dvd_prod_of_mem (fun i => ((x i).den : ℤ)) (Finset.mem_univ j)
  choose t ht using div
  refine ⟨m,hm,fun i => (x i).num * t i,fun i => ?_⟩
  simp only [ht i, Int.cast_mul, Int.cast_natCast]
  rw [show ((x i).den : ℚ) * t i * x i = x i * (x i).den * t i by ring,
    Rat.mul_den_eq_num]

variable {ι : Type} [Fintype ι] {w : ℕ} {W : Submodule ℚ (ι → ℚ)}

def liftVector (u : lattice W) : complexSpace W := by
  refine ⟨WithLp.toLp 2 (fun i => (u.val i : ℂ)), Submodule.subset_span ?_⟩
  refine ⟨⟨fun i => (u.val i : ℚ),u.property⟩, ?_⟩
  simp

set_option maxHeartbeats 1500000 in
theorem liftIndependent (v : Module.Basis (Fin w) ℤ (lattice W)) :
    LinearIndependent ℂ (fun i => liftVector (v i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  by_contra hj
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hj
  obtain ⟨m,hm,z,hz⟩ := clear (fun i => φ (a i))
  have zero : ∑ i, z i • v i = 0 := by
    apply Subtype.ext
    funext r
    have he := congrArg (complexSpace W).subtype ha
    simp only [map_sum, map_smul, map_zero] at he
    have he' := congrArg (EuclideanSpace.proj r : EuclideanSpace ℂ ι →L[ℂ] ℂ) he
    simp only [map_sum, map_smul, map_zero] at he'
    change ∑ i, a i * ((v i).val r : ℂ) = 0 at he'
    have hv : ∑ i, ((v i).val r : ℤ) • a i = 0 := by
      simpa only [zsmul_eq_mul, mul_comm] using he'
    have hp := congrArg φ hv
    simp only [map_sum, map_zsmul, map_zero] at hp
    simp only [zsmul_eq_mul] at hp
    have hq : ∑ i, (z i : ℚ) * ((v i).val r : ℚ) = 0 := by
      rw [← mul_zero (m : ℚ), ← hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hz i]; ring
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
    exact_mod_cast hq
  have hjz := Fintype.linearIndependent_iff.mp v.linearIndependent z zero j
  have hn : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  exact (mul_ne_zero hn hφ) ((hz j).trans (by rw [hjz,Int.cast_zero]))

set_option maxHeartbeats 1500000 in
theorem liftSpan (v : Module.Basis (Fin w) ℤ (lattice W)) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun i => liftVector (v i)) := by
  classical
  let U := Submodule.span ℂ (Set.range fun i => liftVector (v i))
  have hs : complexSpace W ≤ U.map (complexSpace W).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    obtain ⟨m,hm,z,hz⟩ := clear u.val
    have hmem : z ∈ lattice W := by
      change (fun i => (z i : ℚ)) ∈ W
      rw [show (fun i => (z i : ℚ)) = (m : ℚ) • u.val from funext fun i => (hz i).symm]
      exact W.smul_mem _ u.property
    let y : lattice W := ⟨z,hmem⟩
    have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    change (WithLp.toLp 2 (fun j => (u.val j : ℂ)) : EuclideanSpace ℂ ι) ∈
      U.map (complexSpace W).subtype
    rw [← inv_smul_smul₀ hn (WithLp.toLp 2 (fun j => (u.val j : ℂ)) : EuclideanSpace ℂ ι)]
    apply Submodule.smul_mem
    refine ⟨∑ i, (v.repr y i : ℂ) • liftVector (v i), ?_, ?_⟩
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i))
    rw [map_sum]
    apply PiLp.ext
    intro r
    have he := congrArg (fun t : lattice W => t.val r) (v.sum_repr y)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at he
    change ∑ i, v.repr y i * (v i).val r = z r at he
    change (EuclideanSpace.proj r : EuclideanSpace ℂ ι →L[ℂ] ℂ)
      (∑ i, (complexSpace W).subtype ((v.repr y i : ℂ) • liftVector (v i))) = _
    rw [map_sum]
    simp only [map_smul]
    change ∑ i, (v.repr y i : ℂ) * ((v i).val r : ℂ) = (m : ℂ) * (u.val r : ℂ)
    have hq := congrArg (fun t : ℚ => (t : ℂ)) (hz r)
    simp only [Rat.cast_mul, Rat.cast_intCast] at hq
    rw [hq, ← he, Int.cast_sum]
    simp only [Int.cast_mul]
  intro x _
  obtain ⟨y,hy,hxy⟩ := hs x.property
  have eq : y = x := Subtype.ext hxy
  exact eq ▸ hy

def latticeComplexBasis (v : Module.Basis (Fin w) ℤ (lattice W)) :
    Module.Basis (Fin w) ℂ (complexSpace W) :=
  Module.Basis.mk (liftIndependent v) (liftSpan v)

theorem latticeComplexBound (v : Module.Basis (Fin w) ℤ (lattice W))
    {m : ℕ} (h : ∀ i, ‖(v i).val‖ ≤ (m : ℝ)) (i : Fin w) :
    ‖(latticeComplexBasis v i).val‖ ≤ Real.sqrt (Fintype.card ι) * m := by
  rw [latticeComplexBasis, Module.Basis.mk_apply, EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) m), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : ι, (m : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖((v i).val j : ℂ)‖ ≤ (m : ℝ)
      simpa [Int.norm_eq_abs] using (norm_le_pi_norm (v i).val j).trans (h i)
    _ = _ := by simp

end
end Q484.MovingCompare
