import Q484.Curve.InvariantStacked

namespace Q484.Curve
open Module
set_option maxHeartbeats 1300000

private theorem finite_row_positive {B P W : Type*} (K : Type*) [Field K]
    [Finite B] [AddCommGroup W] [Module K W] (w : B → P → W)
    (b : B) (p : P) (h : w b p ≠ 0) :
    1 ≤ finrank K (Submodule.span K (Set.range w)) := by
  let S := Submodule.span K (Set.range w)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range w)
  let v : S := ⟨w b,Submodule.subset_span ⟨b,rfl⟩⟩
  have hv : v ≠ 0 := fun he => h (congrArg (fun z : S => z.val p) he)
  letI := nontrivial_of_ne v 0 hv
  change 0 < finrank K S
  exact Module.finrank_pos

/-- A nonempty block contributes at least one row to the differential
rank, even without a dimension hypothesis on the space of derivations. -/
theorem stacked_positive {F K I : Type*} [Field F] [Field K] [Algebra F K]
    {g : ℕ} (n d e : I → ℕ) (σ : I → Type*) (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (pull : Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K))
    (hinj : Function.Injective pull) (j : Σ i, σ i)
    (he : 0 < e j.1) (hn : 0 < n j.1) (ha : 0 < a j) :
    1 ≤ finrank K (Submodule.span K (Set.range (fun b p =>
      pull ((LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b))))) := by
  classical
  let b : Fin (e j.1) × Fin (n j.1) := (⟨0,he⟩,⟨0,hn⟩)
  let p : Fin (a j) := ⟨0,ha⟩
  refine finite_row_positive K _ b p ?_
  intro hz
  have hq : (LinearMap.proj p).comp (stackedProjection n d e σ a T Jbase j b) = 0 :=
    hinj (hz.trans (map_zero pull).symm)
  obtain ⟨x,hx⟩ := stackedProjection_surjective n d e σ a T Jbase j b (fun _ => 1)
  have hval : stackedProjection n d e σ a T Jbase j b x p = 0 :=
    LinearMap.congr_fun hq x
  rw [hx] at hval
  exact one_ne_zero hval

end Q484.Curve
