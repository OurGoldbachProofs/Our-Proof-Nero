import Q473Plus.Volume.SourcePole

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : J → Z.functionFieldˣ) (m : ℕ) (equations : ι → ∀ j, Γ(Z, W j))

noncomputable def markedCoefficientSpace : Submodule ℂ Z.functionField :=
  ⨅ j, Submodule.map (genericSection Z W w j (hZ j))
    ((⨅ i, Ideal.span {equations i j ^ m} : Ideal Γ(Z, W j)).restrictScalars ℂ)

theorem marked_space_le :
    markedCoefficientSpace Z W hZ w m equations ≤
      ⨅ j, LinearMap.range (genericSection Z W w j (hZ j)) := by
  apply le_iInf
  intro j t ht
  obtain ⟨r, _, hr⟩ := (iInf_le (fun j => Submodule.map (genericSection Z W w j (hZ j))
    ((⨅ i, Ideal.span {equations i j ^ m} : Ideal Γ(Z, W j)).restrictScalars ℂ)) j) ht
  exact ⟨r, hr⟩

theorem marked_coefficient_dvd (t : ↥(markedCoefficientSpace Z W hZ w m equations))
    (j : J) (r : Γ(Z, W j)) (hr : genericSection Z W w j (hZ j) r = t.val) :
    ∀ i, equations i j ^ m ∣ r := by
  obtain ⟨u, hu, he⟩ := (iInf_le (fun j => Submodule.map (genericSection Z W w j (hZ j))
    ((⨅ i, Ideal.span {equations i j ^ m} : Ideal Γ(Z, W j)).restrictScalars ℂ)) j) t.property
  have h : u = r :=
    Z.germToFunctionField_injective (W j) (mul_left_cancel₀ (w j).ne_zero (he.trans hr.symm))
  subst u
  change r ∈ (⨅ i, Ideal.span {equations i j ^ m} : Ideal Γ(Z, W j)) at hu
  intro i
  exact Ideal.mem_span_singleton.mp ((iInf_le (fun i => Ideal.span {equations i j ^ m}) i) hu)

end Q473Plus.Volume.Cartier
