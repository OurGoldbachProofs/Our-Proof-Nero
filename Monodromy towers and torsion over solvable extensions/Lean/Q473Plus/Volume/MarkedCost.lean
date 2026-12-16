import Q473Plus.Volume.MarkedFiltration
import Q473Plus.Volume.ChartAssembly

open AlgebraicGeometry Module

namespace Q473Plus.Volume.Cartier

theorem marked_section_cost (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z]
    [Algebra ℂ Z.functionField] {J ι : Type} [Fintype ι]
    (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : J → Z.functionFieldˣ) (m : ℕ) (x : ι → ∀ j, Γ(Z, W j))
    {A P : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (chart : ∀ j, A →ₗ[ℂ] Γ(Z, W j)) (generic : A →ₗ[ℂ] Z.functionField)
    (matching : ∀ t j, genericSection Z W w j (hZ j) (chart j t) = generic t)
    (hg : Function.Injective generic)
    (extension : ↥(markedCoefficientSpace Z W hZ w m x) →ₗ[ℂ] P)
    (he : Function.Injective extension)
    (hx : ∀ v i, x v i ≠ 0)
    (T : ∀ v, Submodule ℂ (∀ i, Fibre (x v) i))
    [∀ v, FiniteDimensional ℂ (T v)]
    (aux : ∀ v j, j < m → ∀ i, Fibre (x v) i)
    (haux : ∀ v j hj i, Function.Injective
      (fun z : Fibre (x v) i => aux v j hj i * z))
    (matchAux : ∀ v j hj (s : globalVanishing chart (x v) j),
      restrictionTuple chart (x v) (hx v) j (aux v j hj) s ∈ T v) :
    finrank ℂ A ≤ finrank ℂ P + m * ∑ v, finrank ℂ (T v) := by
  obtain ⟨e, hinj⟩ := marked_filtered_injection Z W hZ w m x chart generic matching hg extension he
  let F := fun v => globalVanishing chart (x v)
  let f : ∀ v j, j < m → F v j →ₗ[ℂ] T v := fun v j hj =>
    (restrictionTuple chart (x v) (hx v) j (aux v j hj)).codRestrict (T v)
      (matchAux v j hj)
  have hf (v : ι) (j : ℕ) (hj : j < m) (s : F v j) (hs : f v j hj s = 0) :
      s.val ∈ F v (j+1) := by
    apply (tuple_zero_iff chart (x v) (hx v) j (aux v j hj) (haux v j hj) s).mp
    exact congrArg (fun z : T v => z.val) hs
  let U := ⨅ v, F v (min m m)
  let g := Submodule.inclusion (show U ≤ ⨅ v, F v m by simp [U])
  let D := restrictionsOfFiltrations (fun v j => F v (min j m))
    (boundedRestriction F m f) (boundedRestriction_exact F m f hf) m (e.comp g)
    (hinj.comp (Submodule.inclusion_injective _))
  have h := section_cost D.V D.W m D.restrict D.advance D.advance_injective
    D.extend D.extend_injective
  change finrank ℂ ↥(⨅ v, F v (min 0 m)) ≤ finrank ℂ P + m * ∑ v, finrank ℂ (T v) at h
  rw [min_eq_left (Nat.zero_le m)] at h
  have htop : (⨅ v, F v 0) = ⊤ := by
    apply top_unique
    apply le_iInf
    intro v t _
    apply (Submodule.mem_iInf (fun i => vanishing (chart i) (x v i) 0)).mpr
    intro i
    change x v i ^ 0 ∣ chart i t
    simp
  rw [htop] at h
  simpa using h

end Q473Plus.Volume.Cartier
