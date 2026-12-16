import Q473Plus.Lie.IndexLattice

namespace Q473Plus.Lie.Nearby

variable {I D F : Type} (V : Type) [CommRing V] [Field F] [Algebra V F]

def columnLattice (y : I → Matrix D D F) : Submodule V (D → F) :=
  Submodule.span V (Set.range (fun a : I × D => fun j => y a.1 j a.2))

variable {V}

theorem column_mem (y : I → Matrix D D F) {A : Matrix D D F}
    (h : A ∈ Submodule.span V (Set.range y)) (j : D) :
    (fun k => A k j) ∈ columnLattice V y := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,rfl⟩ := h
    exact Submodule.subset_span ⟨(i,j),rfl⟩
  | zero => exact (columnLattice V y).zero_mem
  | add A B _ _ ha hb => exact (columnLattice V y).add_mem ha hb
  | smul a A _ ha => exact (columnLattice V y).smul_mem a ha

theorem standard_mem [DecidableEq D] (y : I → Matrix D D F)
    (h : (1 : Matrix D D F) ∈ Submodule.span V (Set.range y)) (j : D) :
    Pi.single j (1 : F) ∈ columnLattice V y := by
  have eq : Pi.single j (1 : F) = fun k => (1 : Matrix D D F) k j := by
    funext k
    by_cases hk : k = j <;> simp [Matrix.one_apply,hk]
  rw [eq]
  exact column_mem y h j

private theorem span_entry (x : I → Matrix D D F)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    {A : Matrix D D F} (h : A ∈ Submodule.span V (Set.range x)) (k j : D) :
    IsLocalization.IsInteger V (A k j) := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,rfl⟩ := h
    exact hint i k j
  | zero => exact ⟨0,map_zero _⟩
  | add A B _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,by rw [map_add,ha,hb]; rfl⟩
  | smul a A _ h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨a*b,by rw [map_mul,hb,Matrix.smul_apply,Algebra.smul_def]⟩

theorem column_integral [Fintype I] [DecidableEq I]
    (T : Matrix I I V) (x y : I → Matrix D D F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    {w : D → F} (hw : w ∈ columnLattice V y) (k : D) :
    IsLocalization.IsInteger V ((T.det • w) k) := by
  unfold columnLattice at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    exact span_entry x hint (det_generator T x y hx i) k j
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s+t,by rw [map_add,hs,ht,smul_add,Pi.add_apply]⟩
  | smul a z _ h =>
    obtain ⟨s,hs⟩ := h
    refine ⟨a*s,?_⟩
    rw [map_mul,hs,smul_comm T.det a z]
    exact (Algebra.smul_def a ((T.det • z) k)).symm

end Q473Plus.Lie.Nearby
