import Q484.Crystal.DefectConjugate
import Q484.Crystal.DefectTransport
import Q484.Crystal.DefectAdjoin
import Q484.Crystal.DefectTheorem

namespace Q484.Crystal
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

variable {K α ι G : Type} [Field K] [CharZero K] [DecidableEq α] [Group G] [MulAction G α]
    (σ : G → K ≃ₐ[ℚ] K) (M : α → ι → Matrix (Fin 2) (Fin 2) K)

def periodCovariant : Prop :=
  ∀ (g : G) (x : α) (j : ι), ∃ (k : ι)
    (A B : (Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ K))ˣ),
    (algebraMap (algebraicClosure ℚ K) K).mapMatrix A.val * (M x j).map (σ g) =
      M (g • x) k * (algebraMap (algebraicClosure ℚ K) K).mapMatrix B.val

variable (cov : periodCovariant σ M)
include cov

theorem period_field_transport (g : G) (s : Finset α) :
    ∀ z : K, z ∈ periodField (algebraicClosure ℚ K) (endoEntries M) s →
      σ g z ∈ periodField (algebraicClosure ℚ K) (endoEntries M) (s.image (fun x => g • x)) := by
  apply defect_adjoin_map
  intro z hz
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hx',⟨j,i,k⟩,rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j',A,B,he⟩ := cov g x j
  have hh := endo_entries_mem (algebraicClosure ℚ K) M (g • x) ((M x j).map (σ g)) j' A B he i k
  have hu : IntermediateField.adjoin (algebraicClosure ℚ K) (endoEntries M (g • x)) ≤
      periodField (algebraicClosure ℚ K) (endoEntries M) (s.image (fun y => g • y)) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    apply IntermediateField.subset_adjoin
    exact Set.mem_iUnion.mpr ⟨g • x, Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨x,hx',rfl⟩,hy⟩⟩
  exact hu hh

theorem period_trdeg_invariant (g : G) (s : Finset α) :
    Algebra.trdeg (algebraicClosure ℚ K)
      (periodField (algebraicClosure ℚ K) (endoEntries M) (s.image (fun x => g • x))) =
    Algebra.trdeg (algebraicClosure ℚ K) (periodField (algebraicClosure ℚ K) (endoEntries M) s) := by
  have hle (a : G) (t : Finset α) := defect_transport_le (σ a) _ _ (period_field_transport σ M cov a t)
  refine le_antisymm ?_ (hle g s)
  have hi := hle g⁻¹ (s.image (fun x => g • x))
  have he : (s.image (fun x => g • x)).image (fun x => g⁻¹ • x) = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      rwa [inv_smul_smul]
    · intro hx
      exact Finset.mem_image.mpr ⟨g • x, Finset.mem_image.mpr ⟨x,hx,rfl⟩, inv_smul_smul g x⟩
  rw [he] at hi
  exact hi

theorem transported_period_full
    (bounds : periodBounds (algebraicClosure ℚ K) (endoEntries M))
    (s : Finset α) (hs : ¬ ∃ x : α, ∀ g : G, g • x ∈ s) :
    Algebra.trdeg (algebraicClosure ℚ K) (periodField (algebraicClosure ℚ K) (endoEntries M) s) =
      ((3 * s.card : ℕ) : Cardinal) :=
  period_full_of_no_orbit _ _ bounds (period_trdeg_invariant σ M cov) s hs

end Q484.Crystal


