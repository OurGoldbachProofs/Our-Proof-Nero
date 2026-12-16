import Q484.Rank.LogChart
import Q484.Rank.OpenLattice
import Q484.Rank.ClosedImage

namespace Q484.Rank

theorem open_chart_homeomorph (p : ℕ) [Fact p.Prime]
    {G ρ : Type*} [Fintype ρ] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G]
    (Γ U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (l : U →+ (ρ → ℚ_[p])) (hl : Continuous l) (hi : Function.Injective l) :
    let W := closure (Γ : Set G) ∩ (U : Set G)
    let f := compactLog U hu l
    let S := Submodule.span ℚ_[p] (f '' W)
    ∃ V : Set S, IsOpen V ∧ ∃ e : W ≃ₜ V, ∀ x : W, ((e x : S) : ρ → ℚ_[p]) = f x := by
  classical
  intro W f S
  let V : Set S := {y | (y : ρ → ℚ_[p]) ∈ f '' W}
  have hopen : IsOpen V := by
    obtain ⟨H, hc, he⟩ := closed_chart_subgroup Γ U hu f (continuous_compactLog U hu l hl)
    change IsOpen {y : Submodule.span ℚ_[p] (f '' W) | (y : ρ → ℚ_[p]) ∈ f '' W}
    change (H : Set (ρ → ℚ_[p])) = f '' W at he
    rw [← he]
    exact open_in_padic_span p H hc
  let g : W → V := fun x =>
    ⟨⟨f x, Submodule.subset_span ⟨x, x.property, rfl⟩⟩, ⟨x, x.property, rfl⟩⟩
  have hcont : Continuous g := by
    exact ((continuous_compactLog U hu l hl).comp continuous_subtype_val).subtype_mk
      (fun x => (g x).val.property) |>.subtype_mk (fun x => (g x).property)
  have hbij : Function.Bijective g := by
    constructor
    · intro x y h
      have hxy : f x = f y := congrArg (fun z : V => (z.val : ρ → ℚ_[p])) h
      have he : (⟨x, x.property.2⟩ : U) = ⟨y, y.property.2⟩ := hi
        (((compactLog_apply U hu l ⟨x, x.property.2⟩).symm.trans hxy).trans
          (compactLog_apply U hu l ⟨y, y.property.2⟩))
      exact Subtype.ext (congrArg (fun z : U => (z : G)) he)
    · intro y
      obtain ⟨x, hx, he⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext he)⟩
  have hc : IsCompact W := (isClosed_closure.inter (U.isClosed_of_isOpen hu)).isCompact
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp hc
  have hclosed : IsClosedMap g := fun _ h => (h.isCompact.image hcont).isClosed
  exact ⟨V, hopen, (Equiv.ofBijective g hbij).toHomeomorphOfContinuousClosed hcont hclosed,
    fun _ => rfl⟩

end Q484.Rank
