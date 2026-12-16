import Mathlib

namespace Q484.Rank

variable {G : Type*} [AddCommGroup G]

/-- §11, lines 4156–4158. The intersection can be taken before closure. -/
theorem closure_inter_open_subgroup [TopologicalSpace G] [IsTopologicalAddGroup G]
    (Γ U : AddSubgroup G) (hU : IsOpen (U : Set G)) :
    closure (↑(Γ ⊓ U) : Set G) = closure (Γ : Set G) ∩ (U : Set G) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hx => ⟨subset_closure hx.1, hx.2⟩)
      (isClosed_closure.inter (U.isClosed_of_isOpen hU))
  · rintro x ⟨hx, hxU⟩
    apply mem_closure_iff.mpr
    intro s hs hxs
    obtain ⟨y, ⟨hy, hyU⟩, hyΓ⟩ :=
      mem_closure_iff.mp hx (s ∩ (U : Set G)) (hs.inter hU) ⟨hxs, hxU⟩
    exact ⟨y, hy, hyΓ, hyU⟩

variable (K : Type*) [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- §11, lines 4156–4158. A positive multiple of each generator lies in the
intersection, and this multiple is invertible over the coefficient field. -/
theorem log_span_inter_of_finiteIndex (L : G →+ V) (Γ U : AddSubgroup G) [U.FiniteIndex] :
    Submodule.span K (L '' (↑(Γ ⊓ U) : Set G)) = Submodule.span K (L '' (Γ : Set G)) := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (fun _ hx => hx.1))
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, _, hnx⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero
      (AddSubgroup.index_ne_zero (H := U)) x
    have h : (n : K) • L x ∈ Submodule.span K (L '' (↑(Γ ⊓ U) : Set G)) := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
      exact Submodule.subset_span ⟨n • x, ⟨Γ.nsmul_mem hx n, hnx⟩, rfl⟩
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hback := (Submodule.span K (L '' (↑(Γ ⊓ U) : Set G))).smul_mem (n : K)⁻¹ h
    rw [inv_smul_smul₀ hnK] at hback
    exact hback

/-- In a compact group openness alone suffices for the span computation. -/
theorem log_span_inter_of_open [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] (L : G →+ V) (Γ U : AddSubgroup G) (hU : IsOpen (U : Set G)) :
    Submodule.span K (L '' (↑(Γ ⊓ U) : Set G)) = Submodule.span K (L '' (Γ : Set G)) := by
  let _ : U.FiniteIndex := AddSubgroup.finiteIndex_iff_finite_quotient.mpr
    (U.quotient_finite_of_isOpen hU)
  exact log_span_inter_of_finiteIndex K L Γ U

end Q484.Rank
