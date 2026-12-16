import Mathlib
open Set TopologicalSpace
namespace Q473Plus.Cad
variable {C X G : Type*} [TopologicalSpace C] [NoetherianSpace C] [Group G]

def FiniteClasses (L : X → Subgroup G) (Y : Set X) : Prop :=
  ∃ R : Set (Subgroup G), R.Finite ∧ ∀ x ∈ Y, ∃ H ∈ R, ∃ a : G,
    L x = H.map (MulAut.conj a).toMonoidHom

theorem FiniteClasses.cover {L : X → Subgroup G} {Y U V : Set X}
    (hu : FiniteClasses L U) (hv : FiniteClasses L V) (h : Y ⊆ U ∪ V) :
    FiniteClasses L Y := by
  obtain ⟨A,ha,fa⟩ := hu
  obtain ⟨B,hb,fb⟩ := hv
  refine ⟨A ∪ B,ha.union hb,fun x hx => ?_⟩
  rcases h hx with h | h
  · obtain ⟨H,hm,e⟩ := fa x h
    exact ⟨H,Or.inl hm,e⟩
  · obtain ⟨H,hm,e⟩ := fb x h
    exact ⟨H,Or.inr hm,e⟩

theorem minimal_bad_locus (pt : X → C) (L : X → Subgroup G)
    (bad : ¬ FiniteClasses L univ) :
    ∃ Z : Closeds C, IsIrreducible (Z : Set C) ∧
      ∀ U : Set C, IsOpen U → ((Z : Set C) ∩ U).Nonempty →
        ¬ FiniteClasses L (pt ⁻¹' ((Z : Set C) ∩ U)) := by
  let F : Set (Closeds C) := {Z | ¬ FiniteClasses L (pt ⁻¹' (Z : Set C))}
  have hf : F.Nonempty := ⟨⊤,by change ¬ FiniteClasses L (pt ⁻¹' univ); simpa using bad⟩
  let Z := wellFounded_lt.min F hf
  have hz : ¬ FiniteClasses L (pt ⁻¹' (Z : Set C)) := wellFounded_lt.min_mem F hf
  have small (U : Set C) (hu : IsClosed U) (hn : ¬ (Z : Set C) ⊆ U) :
      FiniteClasses L (pt ⁻¹' ((Z : Set C) ∩ U)) := by
    by_contra h
    exact wellFounded_lt.not_lt_min F (show Z ⊓ (⟨U,hu⟩ : Closeds C) ∈ F from h)
      (inf_lt_left.mpr hn)
  refine ⟨Z,⟨?_,?_⟩,?_⟩
  · by_contra h
    exact hz ⟨∅,finite_empty,fun x hx => (h ⟨pt x,hx⟩).elim⟩
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro U V hu hv cov
    by_contra! h
    apply hz
    apply (small U hu h.1).cover (small V hv h.2)
    intro x hx
    exact (cov hx).imp (fun a => ⟨hx,a⟩) (fun a => ⟨hx,a⟩)
  · rintro U hu ⟨u,hm,hU⟩ fin
    apply hz
    apply fin.cover (small Uᶜ hu.isClosed_compl (fun h => h hm hU))
    intro x hx
    exact (em (pt x ∈ U)).imp (fun a => ⟨hx,a⟩) (fun a => ⟨hx,a⟩)
end Q473Plus.Cad
