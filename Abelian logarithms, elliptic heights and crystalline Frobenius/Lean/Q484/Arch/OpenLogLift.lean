import Mathlib

namespace Q484.Arch
open Filter Topology Set

variable {V G X : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [TopologicalSpace X]

/-- Lift a continuous family near any parameter by translating a sheet
through the origin. The inverse on that sheet is continuous by openness. -/
theorem openLogLift (f : V →+ G) (_hf : Continuous f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) (hi : ∃ W ∈ 𝓝 (0 : V), Set.InjOn f W)
    (s : X → G) (h : Continuous s) (x : X) :
    ∃ l : X → V, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContinuousOn l U ∧
      ∀ y ∈ U, f (l y) = s y := by
  classical
  obtain ⟨W, hW, hinj⟩ := hi
  obtain ⟨D, hDW, hD, hzero⟩ := mem_nhds_iff.mp hW
  obtain ⟨v, hv⟩ := hs (s x)
  let t : X → G := fun y => s y - s x
  have ht : Continuous t := h.sub continuous_const
  let U := t ⁻¹' (f '' D)
  have hU : IsOpen U := (ho D hD).preimage ht
  have hx : x ∈ U := ⟨0, hzero, by simp [t]⟩
  have lift : ∀ y : X, ∃ w : V, y ∈ U → w ∈ D ∧ f w = t y := by
    intro y
    by_cases hy : y ∈ U
    · obtain ⟨w, hw, he⟩ := hy
      exact ⟨w, fun _ => ⟨hw, he⟩⟩
    · exact ⟨0, fun h' => (hy h').elim⟩
  choose g hg using lift
  have hgcont : ContinuousOn g U := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    intro N hN
    change g ⁻¹' N ∈ 𝓝 y
    obtain ⟨B, hBN, hB, hyB⟩ := mem_nhds_iff.mp hN
    have hy' : t y ∈ f '' (D ∩ B) :=
      ⟨g y, ⟨(hg y hy).1, hyB⟩, (hg y hy).2⟩
    have hopen := (ho _ (hD.inter hB)).preimage ht
    refine mem_of_superset (hopen.mem_nhds (show y ∈ t ⁻¹' (f '' (D ∩ B)) from hy')) ?_
    rintro z ⟨w, ⟨hw, hwB⟩, he⟩
    have hz : z ∈ U := ⟨w, hw, he⟩
    have heq : g z = w := hinj (hDW (hg z hz).1) (hDW hw) ((hg z hz).2.trans he.symm)
    exact hBN (heq.symm ▸ hwB : g z ∈ B)
  refine ⟨fun y => g y + v, U, hU, hx, hgcont.add continuousOn_const, ?_⟩
  intro y hy
  rw [map_add, (hg y hy).2, hv]
  exact sub_add_cancel _ _

end Q484.Arch
