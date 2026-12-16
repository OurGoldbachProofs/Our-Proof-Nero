import Q484.Curve.HodgeLattice

namespace Q484.Curve
open Module Filter Topology
open scoped TensorProduct Manifold
noncomputable section
set_option maxHeartbeats 1200000

variable {T X : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
  [FiniteDimensional ℂ T] [AddCommGroup X] [TopologicalSpace X] [ChartedSpace T X]
  (e : T →+ X)

/-- Descent through the period quotient, followed by the uniformization
isomorphism. Local holomorphic sections test holomorphicity on the quotient. -/
theorem hodge_torus_descent
    (surj : Function.Surjective e)
    (hol : MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,T) e)
    (sect : ∀ x : X, ∃ s : X → T, MDifferentiableAt 𝓘(ℂ,T) 𝓘(ℂ,T) s x ∧
      ∀ᶠ y in 𝓝 x, e (s y) = y)
    (f : Module.End ℂ T) (preserve : ∀ z ∈ e.ker, f z ∈ e.ker) :
    ∃ F : X →+ X, MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,T) F ∧ F 0 = 0 ∧
      ∀ z : T, F (e z) = e (f z) := by
  let q := QuotientAddGroup.quotientKerEquivOfSurjective e surj
  let g := QuotientAddGroup.lift e.ker (e.comp f.toAddMonoidHom)
    (show e.ker ≤ (e.comp f.toAddMonoidHom).ker from fun z hz => preserve z hz)
  let F : X →+ X := g.comp q.symm.toAddMonoidHom
  have he (z : T) : F (e z) = e (f z) := by
    change g (q.symm (q (QuotientAddGroup.mk z))) = _
    rw [q.symm_apply_apply]
    rfl
  refine ⟨F,?_,map_zero F,he⟩
  intro x
  obtain ⟨s,hs,hs'⟩ := sect x
  let fc : T →L[ℂ] T := ⟨f,f.continuous_of_finiteDimensional⟩
  have hf : MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,T) f :=
    fc.differentiable.mdifferentiable
  have h : MDifferentiableAt 𝓘(ℂ,T) 𝓘(ℂ,T) (e ∘ f ∘ s) x :=
    (hol _).comp x ((hf _).comp x hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [hs'] with y hy
  simp only [Function.comp_apply, ← he, hy]

theorem hodge_lift_unique [DiscreteTopology e.ker] (f g : Module.End ℂ T)
    (eq : ∀ z, e (f z) = e (g z)) : f = g := by
  let δ : T → e.ker := fun z => ⟨f z - g z,by
    rw [AddMonoidHom.mem_ker, map_sub, eq, sub_self]⟩
  have hc : Continuous δ :=
    (f.continuous_of_finiteDimensional.sub g.continuous_of_finiteDimensional).subtype_mk _
  have h := (isPreconnected_range hc).subsingleton
  apply LinearMap.ext
  intro z
  have hz : δ z = δ 0 := h (Set.mem_range_self z) (Set.mem_range_self 0)
  have he : f z - g z = f 0 - g 0 := congrArg Subtype.val hz
  simpa [sub_eq_zero] using he

theorem hodge_integral_period_natural {M D : Type*}
    [AddCommGroup M] [Module ℚ M] [DivisionRing D] [Module D M]
    (Λ : AddSubgroup M) (span : Submodule.span ℚ (Λ : Set M) = ⊤)
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T) (u : D) (f : Module.End ℂ T)
    (h : ∀ x ∈ Λ, f (period ((1 : ℂ) ⊗ₜ[ℚ] x)) = period ((1 : ℂ) ⊗ₜ[ℚ] (u • x)))
    (x : M) : f (period ((1 : ℂ) ⊗ₜ[ℚ] x)) = period ((1 : ℂ) ⊗ₜ[ℚ] (u • x)) := by
  have hx : x ∈ Submodule.span ℚ ((AddMonoidHom.id M) '' (Λ : Set M)) := by
    change x ∈ Submodule.span ℚ (id '' (Λ : Set M))
    rw [Set.image_id,span]
    exact Submodule.mem_top
  obtain ⟨n,hn,y,hy,he⟩ := clear_point_span Λ (AddMonoidHom.id M) hx
  change n • x = y at he
  have hmul (z : M) : (1 : ℂ) ⊗ₜ[ℚ] (n • z) = n • ((1 : ℂ) ⊗ₜ[ℚ] z) :=
    map_nsmul (TensorProduct.mk ℚ ℂ M 1) n z
  have eq := h y hy
  rw [← he, smul_comm u n, hmul, hmul, map_nsmul, map_nsmul, map_nsmul] at eq
  rw [← Nat.cast_smul_eq_nsmul ℂ n, ← Nat.cast_smul_eq_nsmul ℂ n] at eq
  exact smul_right_injective T (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0) eq

/-- For a projective abelian variety the only algebraization input here is
that a holomorphic group homomorphism on complex points is induced by a
geometric endomorphism (Chow and rigidity, CM Proposition 7.9).
The two naturality identities describe its tangent and period actions. -/
theorem hodge_torus_realize [DiscreteTopology e.ker]
    (surj : Function.Surjective e)
    (hol : MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,T) e)
    (sect : ∀ x : X, ∃ s : X → T, MDifferentiableAt 𝓘(ℂ,T) 𝓘(ℂ,T) s x ∧
      ∀ᶠ y in 𝓝 x, e (s y) = y)
    {M D U : Type*} [AddCommGroup M] [Module ℚ M] [DivisionRing D] [Algebra ℚ D]
    [Module D M] [IsScalarTower ℚ D M]
    {J : Type*} [Fintype J] (b : J → M)
    (Λ : AddSubgroup M) (gen : AddSubgroup.closure (Set.range b) = Λ)
    (span : Submodule.span ℚ (Λ : Set M) = ⊤)
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T) (onto : Function.Surjective period)
    (lattice : ∀ z, z ∈ e.ker ↔ ∃ x ∈ Λ, period ((1 : ℂ) ⊗ₜ[ℚ] x) = z)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (fiber : ∀ x y, period x = period y ↔ H x = H y)
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (rat : U → D) (points : U → X →+ X) (der : U → Module.End ℂ T)
    (exp_nat : ∀ u z, points u (e z) = e (der u z))
    (period_nat : ∀ u, ∀ x ∈ Λ, der u (period ((1 : ℂ) ⊗ₜ[ℚ] x)) =
      period ((1 : ℂ) ⊗ₜ[ℚ] (rat u • x)))
    (chow : ∀ F : X →+ X, MDifferentiable 𝓘(ℂ,T) 𝓘(ℂ,T) F → F 0 = 0 →
      ∃ u : U, points u = F)
    (P : Module.End ℚ M) (hP : Commute (P.baseChange ℂ) H) :
    ∃ u : D, ∀ x : M, P x = u • x := by
  refine hodge_lattice_realize b Λ gen span period onto H fiber swap ?_ P hP
  intro f hf
  have preserve (z : T) (hz : z ∈ e.ker) : f z ∈ e.ker := by
    obtain ⟨x,hx,rfl⟩ := (lattice z).mp hz
    obtain ⟨y,hy,he⟩ := hf x hx
    exact (lattice _).mpr ⟨y,hy,he.symm⟩
  obtain ⟨F,hF,h0,he⟩ := hodge_torus_descent e surj hol sect f preserve
  obtain ⟨u,hu⟩ := chow F hF h0
  have h : f = der u := hodge_lift_unique e f (der u) (fun z => by
    rw [← he, ← exp_nat, hu])
  refine ⟨rat u,?_⟩
  rw [h]
  exact hodge_integral_period_natural Λ span period (rat u) (der u) (period_nat u)

end
end Q484.Curve
