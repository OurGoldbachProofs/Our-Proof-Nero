import Q484.Perimeter.Alphabet
import Q484.Perimeter.ScalarCases
import Q484.Perimeter.Bijective
import Q484.Perimeter.Singleton
import Q484.Spectral.SubsetDiagonal

namespace Q484.Perimeter
open Q484.Spectral Real
open scoped Classical
noncomputable section

variable {Δ : Set (ℝ × ℝ) → ℝ}

/-- Normalization of the spectral points on their entire finite support. -/
def normalized (G : WholePlane Δ) : Prop :=
  ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)), binaryFull (G.atSites S p hp ap) = 2

theorem bits_of_normalized (G : WholePlane Δ) (norm : normalized G)
    (support : G.supportLaw)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) :
    (Scalar.ofComplexPlane G).bits := by
  intro S inst dec p hp ap I hi
  rcases I.subsingleton_or_nontrivial with h | h
  · rw [Scalar.diagonal_singleton _ _ hi h, log_one, zero_div, mul_zero]
    obtain ⟨a,ha⟩ := hi
    have he : I = {a} := Set.Subset.antisymm
      (fun _ hy => Set.mem_singleton_iff.mpr (h hy ha)) (Set.singleton_subset_iff.mpr ha)
    rw [he, Set.image_singleton]
    simpa [cartesianLength] using (pair (p a) (p a)).symm
  let f := fun i : ↥I => i.val
  let q := fun i : ↥(Set.range f) => p i.val
  have hr : Set.range q = p '' I := by
    ext y
    constructor
    · rintro ⟨⟨s,⟨i,rfl⟩⟩,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,⟨⟨s,hs⟩,rfl⟩⟩,rfl⟩
  have aq : 0 < Δ (Set.range q) := by
    rw [hr]
    obtain ⟨a,ha,b,hb,hn⟩ := h
    exact pos _ ((Set.toFinite I).image p) ⟨p a,⟨a,ha,rfl⟩,p b,⟨b,hb,rfl⟩,
      fun e => hn (hp e)⟩
  let g := fun i : ↥I => (⟨f i,i,rfl⟩ : ↥(Set.range f))
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      exact Subtype.ext (congrArg (fun z : ↥(Set.range f) => z.val) hij)
    · rintro ⟨s,⟨i,rfl⟩⟩
      exact ⟨i,rfl⟩
  have hq : Function.Injective q := hp.comp Subtype.val_injective
  have hs := support S ↥I f p hp ap aq
    (fun i => i ∈ (Set.univ : Set ↥I) → Fin 2) (fullDiagonal Set.univ (Fin 2))
  rw [placed_binary_bijective (G.atSites _ q hq aq) g hg, norm] at hs
  change Δ (Set.range p) * (log ((G.atSites S p hp ap).value
    (fun i => i ∈ I → Fin 2) (fullDiagonal I (Fin 2))) / log 2) = Δ (p '' I)
  rw [subsetDiagonal, hs, Real.log_rpow (by norm_num : (0 : ℝ) < 2), ← hr]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  change Δ (Set.range p) * (Δ (Set.range q) / Δ (Set.range p) * log 2 / log 2) =
    Δ (Set.range q)
  field_simp

theorem shared_of_normalized (G : WholePlane Δ) (norm : normalized G)
    (support : G.supportLaw)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) : G.diagonals :=
  (Scalar.ofComplexPlane G).diagonals_of_bits (bits_of_normalized G norm support pos pair)

end
end Q484.Perimeter

#print axioms Q484.Perimeter.shared_of_normalized
