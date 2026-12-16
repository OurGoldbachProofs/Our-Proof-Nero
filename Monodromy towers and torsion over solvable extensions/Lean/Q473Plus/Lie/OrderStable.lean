import Q473Plus.Lie.OrderAction

namespace Q473Plus.Lie.Nearby
open Matrix
variable {I D V F : Type} [CommRing V] [Field F] [Algebra V F]

theorem column_fg [Finite I] [Finite D] (y : I → Matrix D D F) :
    (columnLattice V y).FG :=
  Submodule.fg_span (Set.finite_range (fun a : I × D => fun j => y a.1 j a.2))

theorem column_stable [Fintype D] (y : I → Matrix D D F)
    (closed : ∀ A ∈ Submodule.span V (Set.range y), ∀ B ∈ Submodule.span V (Set.range y),
      A * B ∈ Submodule.span V (Set.range y))
    {A : Matrix D D F} (ha : A ∈ Submodule.span V (Set.range y))
    {w : D → F} (hw : w ∈ columnLattice V y) :
    A *ᵥ w ∈ columnLattice V y := by
  unfold columnLattice at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    have hm := closed A ha (y i) (Submodule.subset_span (Set.mem_range_self i))
    exact column_mem y hm j
  | zero =>
    rw [Matrix.mulVec_zero]
    exact (columnLattice V y).zero_mem
  | add u v _ _ hu hv =>
    rw [Matrix.mulVec_add]
    exact (columnLattice V y).add_mem hu hv
  | smul a z _ hz =>
    rw [Matrix.mulVec_smul]
    exact (columnLattice V y).smul_mem a hz

end Q473Plus.Lie.Nearby
