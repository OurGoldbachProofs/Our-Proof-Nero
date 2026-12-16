import Q484.Tensor.ProbeFlatModel
import Q484.Tensor.ProbeSelectorRange

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

def selectorPrice (cost : ProbeGlobalCost) (s : Set (ℝ × ℝ)) : ℝ :=
  if hs : s.Finite ∧ s.Nonempty then
    letI := hs.1.fintype
    cost ↥s Subtype.val (fun i => i ∈ (Set.univ : Set ↥s) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))
  else 0

theorem selectorPrice_empty (cost : ProbeGlobalCost) : selectorPrice cost ∅ = 0 := by
  simp [selectorPrice]

private theorem canonicalCollapse (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) (S : Type) [Fintype S] [Subsingleton S]
    (x : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) (hv : V ≠ 0) : cost S x D V = 0 := by
  have he : ∃ o : ℝ × ℝ, x = fun _ => o := by
    rcases isEmpty_or_nonempty S with hs | hs
    · exact ⟨0, funext fun i => (hs.false i).elim⟩
    · obtain ⟨s⟩ := hs
      exact ⟨x s, funext fun i => congrArg x (Subsingleton.elim i s)⟩
  obtain ⟨o,rfl⟩ := he
  exact h.collapse S o D V hv

def canonicalFlat (cost : ProbeGlobalCost) (h : (probeEuclideanTarget cost).ordinary) :
    FlatCost (selectorPrice cost) where
  cost := cost
  normal S _ _ x _ := by
    obtain ⟨Q,t,ht,hv,hp⟩ := h.normal S x
    exact ⟨Q,t,ht,hv,fun {Y} _ e => hp Y e⟩
  binary S _ _ x hx := by
    have hs : (Set.range x).Finite ∧ (Set.range x).Nonempty :=
      ⟨Set.finite_range x, Set.range_nonempty x⟩
    rw [selectorPrice, dif_pos hs]
    letI := hs.1.fintype
    let e := Equiv.ofInjective x hx
    rcases subsingleton_or_nontrivial S with hS | hS
    · letI : Subsingleton ↥(Set.range x) :=
        ⟨fun i j => e.symm.injective (Subsingleton.elim _ _)⟩
      exact (canonicalCollapse cost h S x
        (fun i => i ∈ (Set.univ : Set S) → ZMod 2) (fullDiagonal Set.univ (ZMod 2))
        (fullDiagonal_ne_zero _ _)).trans
        (canonicalCollapse cost h ↥(Set.range x) Subtype.val
          (fun i => i ∈ (Set.univ : Set ↥(Set.range x)) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) (fullDiagonal_ne_zero _ _)).symm
    · letI : Nontrivial ↥(Set.range x) := e.injective.nontrivial
      obtain ⟨Q,t,ht,hv,hp⟩ := h.normal ↥(Set.range x) Subtype.val
      have normal : ProbeNormal cost (Subtype.val : ↥(Set.range x) → ℝ × ℝ) Q t :=
        ⟨ht,hv,fun {Y} _ f => hp Y f⟩
      exact (probeSelectorEquiv e Subtype.val normal).symm
  singleton S _ _ x D _ V hv := canonicalCollapse cost h S x D V hv

@[simp] theorem canonicalFlat_cost (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) : (canonicalFlat cost h).cost = cost := rfl

end
end Q484.Perimeter
