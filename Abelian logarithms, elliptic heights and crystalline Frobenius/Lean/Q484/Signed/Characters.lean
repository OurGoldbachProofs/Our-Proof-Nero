import Mathlib

namespace Q484.Signed

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/- Lines 3831–3834. For a fixed target i, subtract the eigenvalue
of one other summand from a separating operator. This deletes the
other summand while multiplying the target by a nonzero scalar. -/
theorem character_component_zero (χ : ι → G →* K) (hd : Function.Injective χ)
    (ρ : G → Module.End K V) (s : Finset ι) (i : ι) (hi : i ∈ s)
    (v : ι → V) (hv : ∀ g j, ρ g (v j) = χ j g • v j)
    (hz : ∑ j ∈ s, v j = 0) : v i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases h : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hj, hji⟩ := h
      have hsep : ∃ g, χ i g ≠ χ j g := by
        by_contra! he
        exact hji (hd (MonoidHom.ext he)).symm
      obtain ⟨g, hg⟩ := hsep
      let w : ι → V := fun k => (χ k g - χ j g) • v k
      have hw : ∀ a k, ρ a (w k) = χ k a • w k := by
        intro a k
        dsimp [w]
        rw [map_smul, hv, smul_comm]
      have hsum : ∑ k ∈ s, w k = 0 := by
        simp only [w, sub_smul, Finset.sum_sub_distrib, ← hv g,
          ← map_sum, ← Finset.smul_sum, hz, map_zero, smul_zero, sub_self]
      have herase : ∑ k ∈ s.erase j, w k = 0 := by
        rw [← Finset.sum_erase_add _ _ hj] at hsum
        have hjw : w j = 0 := by simp [w]
        simpa only [hjw, add_zero] using hsum
      have hwi := ih (s.erase j) (Finset.erase_ssubset hj)
        (Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩) w hw herase
      change (χ i g - χ j g) • v i = 0 at hwi
      exact (smul_eq_zero.mp hwi).resolve_left (sub_ne_zero.mpr hg)
    · have hs : s = {i} := by
        ext k
        rw [Finset.mem_singleton]
        exact ⟨fun hk => Classical.byContradiction fun hki => h ⟨k, hk, hki⟩,
          fun e => e.symm ▸ hi⟩
      simpa [hs] using hz

/- The geometric input is the eigenvector action on each image
basis, injectivity of the character family, and independence inside
each basis. No finiteness of the acting group is needed. -/
theorem character_union_independent [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (χ : ι → G →* K) (hd : Function.Injective χ)
    (ρ : G → Module.End K V) (v : ∀ i, β i → V)
    (hv : ∀ g i b, ρ g (v i b) = χ i g • v i b)
    (hlin : ∀ i, LinearIndependent K (v i)) :
    LinearIndependent K (fun p : Sigma β => v p.1 p.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  obtain ⟨i, b⟩ := p
  rw [Fintype.sum_sigma] at hc
  refine Fintype.linearIndependent_iff.mp (hlin i) (fun a => c ⟨i, a⟩) ?_ b
  refine character_component_zero χ hd ρ Finset.univ i (Finset.mem_univ i)
    (fun j => ∑ a : β j, c ⟨j, a⟩ • v j a) ?_ hc
  intro g j
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, hv, smul_comm]

end Q484.Signed
