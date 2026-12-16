import Q484.Spectral.FullDiagonal
import Q484.Spectral.WireLaw
import Q484.Spectral.IncidentProduct

namespace Q484.Spectral
open scoped Classical
noncomputable section

variable {S : Type}

theorem wire_range (q : Bool → S) : Set.range q = {q false, q true} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

theorem wire_image {α : Type*} (p : S → α) (q : Bool → S) :
    p '' Set.range q = {p (q false), p (q true)} := by
  rw [wire_range, Set.image_insert_eq, Set.image_singleton]

private def wireEquiv (q : Bool → S) (hq : Function.Injective q) (D : Type) (s : S) :
    (s ∈ Set.range q → D) ≃ incidenceBasis q (fun _ => D) s where
  toFun x b := x ⟨b.val, b.property⟩
  invFun y h := y ⟨Classical.choose h, Classical.choose_spec h⟩
  left_inv _ := rfl
  right_inv y := by
    funext b
    apply congrArg (show {i // q i = s} → D from y)
    apply Subtype.ext
    apply hq
    exact (Classical.choose_spec (show s ∈ Set.range q from ⟨b.val, b.property⟩)).trans
      b.property.symm

local instance (priority := high) : DecidableEq Bool := Classical.typeDecidableEq _

attribute [-instance] Fintype.decidableMemRangeFintype in
theorem OrdinarySystem.distinctWire [Fintype S] (G : OrdinarySystem S)
    (q : Bool → S) (hq : Function.Injective q) (D : Type) [Fintype D] :
    G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true)) =
      G.value (fun i => i ∈ Set.range q → D) (fullDiagonal (Set.range q) D) := by
  symm
  refine Eq.trans ?_ (G.relabel (D := fun i => i ∈ Set.range q → D)
    (E := incidenceBasis q (fun _ => D)) (wireEquiv q hq D)
    (incidenceTensor q (fun _ => D) (fun y => wireEnd (y false) (y true))))
  apply congrArg (G.value (fun i => i ∈ Set.range q → D))
  funext x
  change fullDiagonal (Set.range q) D x =
    wireEnd (x (q false) ⟨false, rfl⟩) (x (q true) ⟨true, rfl⟩)
  have he : (∃ a : D, ∀ i (h : i ∈ Set.range q), x i h = a) ↔
      x (q false) ⟨false, rfl⟩ = x (q true) ⟨true, rfl⟩ := by
    constructor
    · rintro ⟨a, ha⟩
      exact (ha (q false) ⟨false, rfl⟩).trans (ha (q true) ⟨true, rfl⟩).symm
    · intro h
      refine ⟨x (q true) ⟨true, rfl⟩, ?_⟩
      rintro _ ⟨b, rfl⟩
      cases b
      · exact h
      · rfl
  simp only [fullDiagonal, wireEnd, he]

end
end Q484.Spectral

