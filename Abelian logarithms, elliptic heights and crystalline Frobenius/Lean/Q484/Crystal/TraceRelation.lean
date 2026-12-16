import Mathlib

namespace Q484.Crystal

universe u
variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module L W]
  [IsScalarTower K L W] {ι : Type u} [Fintype ι]

theorem trace_relation (f : V →ₗ[K] W)
    (pres : ∀ u : Option ι → V, LinearIndependent K u → LinearIndependent L (f ∘ u))
    (v : ι → V) (hv : LinearIndependent K v) (hvL : LinearIndependent L (f ∘ v))
    (z : V) (c : ι → L) (hc : ∑ i, c i • f (v i) = f z) :
    ∃ d : ι → K, (∑ i, d i • v i = z) ∧ ∀ i, algebraMap K L (d i) = c i := by
  classical
  have hz : z ∈ Submodule.span K (Set.range v) := by
    by_contra hout
    let t : Option ι → V := fun i => Option.elim i z v
    have ht : LinearIndependent K t := by
      apply Fintype.linearIndependent_iff.mpr
      intro b hb j
      rw [Fintype.sum_option] at hb
      change b none • z + (∑ i, b (some i) • v i) = 0 at hb
      have h0 : b none = 0 := by
        by_contra hne
        apply hout
        have hm : b none • z ∈ Submodule.span K (Set.range v) := by
          rw [eq_neg_of_add_eq_zero_left hb]
          exact Submodule.neg_mem _ ((Submodule.mem_span_range_iff_exists_fun K).mpr
            ⟨fun i => b (some i), rfl⟩)
        simpa [smul_smul, hne] using
          (Submodule.span K (Set.range v)).smul_mem (b none)⁻¹ hm
      rw [h0, zero_smul, zero_add] at hb
      cases j with
      | none => exact h0
      | some i => exact Fintype.linearIndependent_iff.mp hv (fun i => b (some i)) hb i
    let b : Option ι → L := fun i => Option.elim i (-1) c
    have hb : ∑ i, b i • (f ∘ t) i = 0 := by
      rw [Fintype.sum_option]
      change (-1 : L) • f z + (∑ i, c i • f (v i)) = 0
      rw [hc, neg_one_smul, neg_add_cancel]
    exact neg_ne_zero.mpr one_ne_zero (Fintype.linearIndependent_iff.mp (pres t ht) b hb none)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz
  refine ⟨d, hd, ?_⟩
  have hf := congrArg f hd
  simp only [map_sum, map_smul] at hf
  have he : ∑ i, (algebraMap K L (d i) - c i) • (f ∘ v) i = 0 := by
    simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib,
      IsScalarTower.algebraMap_smul, hf, hc, sub_self]
  intro i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hvL _ he i)

theorem trace_relation_of_preserves (f : V →ₗ[K] W)
    (pres : ∀ {J : Type u} [Fintype J] (v : J → V),
      LinearIndependent K v → LinearIndependent L (f ∘ v))
    (v : ι → V) (hv : LinearIndependent K v) (z : V) (c : ι → L)
    (hc : ∑ i, c i • f (v i) = f z) :
    ∃ d : ι → K, (∑ i, d i • v i = z) ∧ ∀ i, algebraMap K L (d i) = c i :=
  trace_relation f (fun t => pres t) v hv (pres v hv) z c hc

end Q484.Crystal
