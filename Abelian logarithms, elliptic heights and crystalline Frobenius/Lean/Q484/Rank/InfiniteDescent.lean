import Q484.Rank.Galois
import Q484.Rank.FiniteDefinition

namespace Q484.Rank
open Submodule

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {ι : Type*} [Fintype ι]

private theorem orbit_average (V : Submodule K (ι → K))
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) (v : ι → K), v ∈ V → σ ∘ v ∈ V)
    (u : ι → K) (hu : u ∈ V) (i : ι) (hi : u i = 1) :
    ∃ t ∈ V, (∃ q : ι → ℚ, t = algebraMap ℚ K ∘ q) ∧
      t i ≠ 0 ∧ ∀ j, u j = 0 → t j = 0 := by
  classical
  let J := Set.range (fun σ : K ≃ₐ[ℚ] K => σ ∘ u)
  have hfin : J.Finite := by
    apply finite_orbit_of_definition u
    intro σ τ h
    funext j
    exact τ.symm_apply_eq.mp (h j)
  letI : Fintype J := hfin.fintype
  letI : Nonempty J := ⟨⟨_, 1, rfl⟩⟩
  let act (τ : K ≃ₐ[ℚ] K) (v : J) : J :=
    ⟨τ ∘ v.val, by
      obtain ⟨σ, hσ⟩ := v.property
      exact ⟨σ.trans τ, by rw [← hσ]; rfl⟩⟩
  let perm (τ : K ≃ₐ[ℚ] K) : Equiv.Perm J :=
    ⟨act τ, act τ.symm,
      fun v => Subtype.ext (funext fun j => τ.symm_apply_apply (v.val j)),
      fun v => Subtype.ext (funext fun j => τ.apply_symm_apply (v.val j))⟩
  let t : ι → K := ∑ v : J, v.val
  have te (j : ι) : t j = ∑ v : J, v.val j := by simp [t, Finset.sum_apply]
  have hr (j : ι) : t j ∈ Set.range (algebraMap ℚ K) := by
    letI : IsAlgClosure ℚ K := ⟨inferInstance, inferInstance⟩
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    change τ (t j) = t j
    rw [te, map_sum]
    exact Equiv.sum_comp (perm τ) (fun v : J => v.val j)
  choose q hq using hr
  refine ⟨t, ?_, ⟨q, funext fun j => (hq j).symm⟩, ?_, ?_⟩
  · apply V.sum_mem
    rintro ⟨_, σ, rfl⟩ _
    exact stable σ u hu
  · have hone : ∀ v : J, v.val i = 1 := by
      rintro ⟨_, σ, rfl⟩
      exact (congrArg σ hi).trans (map_one σ)
    rw [te, Finset.sum_congr rfl (fun v _ => hone v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · intro j hj
    rw [te]
    apply Finset.sum_eq_zero
    rintro ⟨_, σ, rfl⟩ _
    exact (congrArg σ hj).trans (map_zero σ)

/-- Descent for a finite coordinate space over an algebraic closure.
Only the orbit of one normalized vector at a time is summed. -/
theorem stable_space_descent_infinite (V : Submodule K (ι → K))
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) (v : ι → K), v ∈ V → σ ∘ v ∈ V) :
    V = span K {v | v ∈ V ∧ ∃ q : ι → ℚ, v = algebraMap ℚ K ∘ q} := by
  classical
  refine le_antisymm ?_ (span_le.mpr fun _ h => h.1)
  let W := span K {v | v ∈ V ∧ ∃ q : ι → ℚ, v = algebraMap ℚ K ∘ q}
  suffices aux : ∀ s : Finset ι, ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ W by
    exact fun v hv => aux Finset.univ v hv (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ h
    rw [show v = 0 by ext i; exact h i (by simp)]
    exact W.zero_mem
  | @insert i s hi ih =>
    intro v hv hs
    by_cases hz : v i = 0
    · apply ih v hv
      intro j hj
      by_cases he : j = i
      · rw [he, hz]
      exact hs j (by simp [he, hj])
    obtain ⟨t, ht, hq, ti, tz⟩ := orbit_average V stable ((v i)⁻¹ • v)
      (V.smul_mem _ hv) i (by simp [hz])
    have tw : t ∈ W := subset_span ⟨ht, hq⟩
    have hw : v - (v i / t i) • t ∈ W := by
      apply ih _ (V.sub_mem hv (V.smul_mem _ ht))
      intro j hj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases he : j = i
      · rw [he, div_mul_cancel₀ _ ti, sub_self]
      have h := hs j (by simp [he, hj])
      rw [h, tz j (by simp [h]), mul_zero, sub_zero]
    simpa only [sub_add_cancel] using W.add_mem hw (W.smul_mem (v i / t i) tw)

end Q484.Rank
