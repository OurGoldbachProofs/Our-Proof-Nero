import Mathlib

namespace Q473Plus.Volume

/-- Fibres at associated points may be over different residue fields.
Regard them as complex vector spaces to choose one section avoiding
every associated point. -/
theorem avoid_associated_points {ι A : Type*} [Finite ι]
    [AddCommGroup A] [Module ℂ A]
    {B : ι → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (eval : ∀ i, A →ₗ[ℂ] B i) (generated : ∀ i, ∃ a, eval i a ≠ 0) :
    ∃ a, ∀ i, eval i a ≠ 0 := by
  have h (i : ι) : LinearMap.ker (eval i) ≠ ⊤ := by
    obtain ⟨a, ha⟩ := generated i
    intro ht
    apply ha
    exact LinearMap.mem_ker.mp (by rw [ht]; exact Submodule.mem_top)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => LinearMap.ker (eval i)) h
  exact ⟨a, fun i hz => ha i (LinearMap.mem_ker.mpr hz)⟩

/-- Multiplication by a section avoiding the associated points preserves
the kernel of the original restriction map. -/
theorem ample_restriction {ι A U V W : Type*} [Finite ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {B : ι → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (eval : ∀ i, A →ₗ[ℂ] B i) (generated : ∀ i, ∃ a, eval i a ≠ 0)
    (multiply : A → V →ₗ[ℂ] W)
    (regular : ∀ a, (∀ i, eval i a ≠ 0) → Function.Injective (multiply a))
    (restrict : U →ₗ[ℂ] V) :
    ∃ f : U →ₗ[ℂ] W, LinearMap.ker f = LinearMap.ker restrict := by
  obtain ⟨a, ha⟩ := avoid_associated_points eval generated
  refine ⟨(multiply a).comp restrict, ?_⟩
  ext u
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun h => regular a ha (h.trans (map_zero (multiply a)).symm),
    fun h => by rw [h, map_zero]⟩

end Q473Plus.Volume
