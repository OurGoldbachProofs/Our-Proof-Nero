import Q484.Spectral.FlatPlaneLaws

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

variable {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ) (empty : Δ ∅ = 0)

include empty in
theorem unpricedExistsNormal {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (hx : Function.Injective x) (ap : 0 < Δ (Set.range x)) :
    ∃ Q : OrdinarySystem S, ProbeNormal F.cost x Q (Δ (Set.range x)) := by
  letI : Nonempty S := by
    by_contra hn
    have he : Set.range x = ∅ := by
      refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      rintro _ ⟨i,rfl⟩
      exact (hn ⟨i⟩).elim
    rw [he, empty] at ap
    exact lt_irrefl _ ap
  rcases subsingleton_or_nontrivial S with h | h
  · letI := h
    rw [← F.binary S x hx, F.singleton S x _ _ (fullDiagonal_ne_zero _ _)] at ap
    exact (lt_irrefl _ ap).elim
  · letI := h
    obtain ⟨Q,t,n⟩ := F.normal S x hx
    exact ⟨Q, (n.selector (F.binary S x hx)) ▸ n⟩

/-- Normalization at positive scale uses only the empty-set value and
the shared binary index, before establishing convex-hull invariance. -/
def unpricedPlane : WholePlane Δ where
  atSites S _ x hx ap := (unpricedExistsNormal F empty x hx ap).choose
  adjoin S T _ _ p q hp hq ap aq rel D _ u V hv := by
    letI := u
    have n := (unpricedExistsNormal F empty q hq aq).choose_spec
    have m := (unpricedExistsNormal F empty p hp ap).choose_spec
    have h := n.placed (Sum.inl : S → S ⊕ T) (fun i => D (.inl i)) V hv
    rw [OrdinarySystem.placed_inl, show (fun i : S => q (.inl i)) = p from funext rel] at h
    exact h.symm.trans (m.value _ V hv)

theorem unpricedAtNormal {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (hx : Function.Injective x) (ap : 0 < Δ (Set.range x)) :
    ProbeNormal F.cost x ((unpricedPlane F empty).atSites S x hx ap) (Δ (Set.range x)) :=
  (unpricedExistsNormal F empty x hx ap).choose_spec

theorem unpricedDiagonals : (unpricedPlane F empty).diagonals := by
  intro S _ _ x hx ap I hI D _ _
  letI : Nonempty ↥I := hI.to_subtype
  have h := F.globalDiagonal (fun i : ↥I => x i.val) (hx.comp Subtype.val_injective) D
  have er : Set.range (fun i : ↥I => x i.val) = x '' I := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [er] at h
  rw [subsetDiagonal, ← (unpricedAtNormal F empty x hx ap).placed _ _ _ (fullDiagonal_ne_zero _ _)]
  exact h

end
end Q484.Perimeter

