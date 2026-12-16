import Q473Plus.Exact.Bracket

namespace Q473Plus.Exact
open Filter
variable {K R A : Type*} [Field K] [CommRing R] [Algebra R K]
    [Ring A] [Algebra K A] [Module R A] [IsScalarTower R K A] [FiniteDimensional K A]

theorem stablePerfect (L : ℕ → Submodule R A) (dec : Antitone L)
    (B : A →ₗ[R] A →ₗ[R] A) (comm : ∀ x y, B x y = x*y-y*x)
    (step : ∀ᶠ n in atTop, L (n+1) ≤ bracketSpan B (L n)) :
    ∀ᶠ n in atTop, let S := Submodule.span K (L n : Set A);
      S ≤ Submodule.span K {z | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = z} := by
  let W := fun n => Submodule.span K (L n : Set A)
  have d : Antitone W := fun _ _ h => Submodule.span_mono (dec h)
  obtain ⟨T,⟨m,rfl⟩,minim⟩ :=
    exists_minimal_of_wellFoundedLT (fun T => T ∈ Set.range W) ⟨W 0,0,rfl⟩
  filter_upwards [step,eventually_ge_atTop m] with n st hn
  have h : W n ≤ W (n+1) :=
    (d hn).trans (minim ⟨n+1,rfl⟩ (d (by omega)))
  let U := Submodule.span K {z | ∃ a ∈ W n, ∃ b ∈ W n, a*b-b*a = z}
  refine h.trans (Submodule.span_le.mpr ?_)
  have incl : bracketSpan B (L n) ≤ U.restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact Submodule.subset_span ⟨a,Submodule.subset_span ha,b,Submodule.subset_span hb,
      (comm a b).symm⟩
  exact fun _ hz => incl (st hz)

end Q473Plus.Exact
