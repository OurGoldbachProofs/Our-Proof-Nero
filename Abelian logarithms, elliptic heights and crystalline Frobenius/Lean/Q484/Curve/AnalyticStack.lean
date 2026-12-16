import Q484.Curve.StackedJet

namespace Q484.Curve
open Module Filter Topology
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

noncomputable def localIntegralTaylor (f : L → E) (n : ℕ) : E :=
  (n.factorial : L)⁻¹ • iteratedDeriv n f 0

theorem localIntegralTaylor_zero (f : L → E) : localIntegralTaylor f 0 = f 0 := by
  simp [localIntegralTaylor]

theorem analytic_stack_jet (f : L → E) (hf : AnalyticAt L f 0)
    (R : E →ₗ[L] L) (ω y : L → L) (v d : L)
    (hω : HasDerivAt ω v 0) (hy : HasDerivAt y d 0)
    (he : (fun z => R (deriv f z)) =ᶠ[𝓝 0] fun z => ω z * y z) :
    R (differentialCoeffs (localIntegralTaylor f) 0) = ω 0 * y 0 ∧
    R (differentialCoeffs (localIntegralTaylor f) 1) = ω 0 * d + v * y 0 := by
  have h0 : differentialCoeffs (localIntegralTaylor f) 0 = deriv f 0 := by
    simp [differentialCoeffs, localIntegralTaylor, iteratedDeriv_succ]
  have h1 : differentialCoeffs (localIntegralTaylor f) 1 = deriv (deriv f) 0 := by
    unfold differentialCoeffs localIntegralTaylor
    rw [← Nat.cast_smul_eq_nsmul L, smul_smul]
    norm_num [Nat.factorial, iteratedDeriv_succ]
  rw [h0, h1]
  refine ⟨he.eq_of_nhds, ?_⟩
  letI : CompleteSpace E := FiniteDimensional.complete L E
  have hd : HasDerivAt (fun z => R (deriv f z)) (R (deriv (deriv f) 0)) 0 :=
    R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : L)
      hf.deriv.differentiableAt.hasDerivAt
  rw [add_comm]
  exact hd.unique ((hω.mul hy).congr_of_eventuallyEq he)

/-- A differential identity on a neighbourhood suffices. The local
coordinate acts on the function field by a nonzero multiple of D. -/
theorem curve_order_of_analytic_rows [Fintype ι] [IsAlgClosed F] [CharZero K]
    (V : Submodule L E) (f : L → E) (hf : AnalyticAt L f 0) (hzero : f 0 ∈ V)
    (a : ι → ℕ) (P : ∀ j, Submodule L (Fin (a j) → L))
    (r : ι → ℕ) (hr : ∀ j, finrank L (P j) = r j)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hgraph : ∀ j z, z ∈ P j → ∀ q,
      z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j, t, q⟩)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j b, R j b y ∈ P j)
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (i : ι) (hi : finrank L (P i) < a i) (b₀ : B i) (hinj : Function.Injective (A i b₀))
    (D : Derivation F K K) (hD : D ≠ 0)

    (ω : L → L) (ev : L → K → L) (v w : L) (ht : ω 0 ≠ 0) (hw : w ≠ 0)
    (hω : HasDerivAt ω v 0) (hev : ∀ y, ev 0 y = algebraMap K L y)
    (hd : ∀ y, HasDerivAt (fun z => ev z y) (w * algebraMap K L (D y)) 0)
    (he : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * ev z (A j b (Pi.single p 1))) :
    (ExactIntegralOrder V (localIntegralTaylor f) 1 ∨
      ExactIntegralOrder V (localIntegralTaylor f) 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - r j) → ExactIntegralOrder V (localIntegralTaylor f) 1) := by
  have hj (j) (b : B j) (p : Fin (a j)) :=
    analytic_stack_jet f hf ((LinearMap.proj p).comp (R j b)) ω
      (fun z => ev z (A j b (Pi.single p 1))) v _ hω (hd _) (he j b p)
  refine curve_order_of_stacked_rows V (localIntegralTaylor f)
    (by rwa [localIntegralTaylor_zero]) a P r hr e x hx hk hgraph B R hR A i hi b₀ hinj D hD
    (ω 0) (ω 0 * w) v ht (mul_ne_zero ht hw) ?_ ?_
  · intro j b p
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply, hev] using (hj j b p).1
  · intro j b p
    simpa only [LinearMap.comp_apply, LinearMap.proj_apply, hev, mul_assoc] using (hj j b p).2


/-- Evaluation need only preserve ring operations as germs. Individual
rational functions may have poles away from the chosen centre. -/
theorem curve_evaluation_derivation (ev : L → K → L)
    (hev : ∀ y, ev 0 y = algebraMap K L y)
    (hd : ∀ y, DifferentiableAt L (fun z => ev z y) 0)
    (hc : ∀ b : F, (fun z => ev z (algebraMap F K b)) =ᶠ[𝓝 0]
      fun _ => algebraMap F L b)
    (ha : ∀ x y, (fun z => ev z (x + y)) =ᶠ[𝓝 0] fun z => ev z x + ev z y)
    (hm : ∀ x y, (fun z => ev z (x * y)) =ᶠ[𝓝 0] fun z => ev z x * ev z y) :
    ∃ δ : Derivation F K L, ∀ y, HasDerivAt (fun z => ev z y) (δ y) 0 := by
  let d := fun y => deriv (fun z => ev z y) 0
  have hmul (x y : K) : d (x * y) = x • d y + y • d x := by
    have h := (((hd x).hasDerivAt.mul (hd y).hasDerivAt).congr_of_eventuallyEq
      (hm x y)).deriv
    simp only [hev] at h
    rw [Algebra.smul_def, Algebra.smul_def]
    exact h.trans (by unfold d; ring)
  let l : K →ₗ[F] L :=
    { toFun := d
      map_add' := fun x y =>
        (((hd x).hasDerivAt.add (hd y).hasDerivAt).congr_of_eventuallyEq (ha x y)).deriv
      map_smul' := by
        intro b x
        change d (b • x) = b • d x
        have h : d (algebraMap F K b) = 0 :=
          ((hasDerivAt_const (0 : L) (algebraMap F L b)).congr_of_eventuallyEq (hc b)).deriv
        rw [Algebra.smul_def, hmul, h, smul_zero, add_zero, Algebra.smul_def,
          Algebra.smul_def, IsScalarTower.algebraMap_apply F K L] }
  exact ⟨Derivation.mk' l hmul, fun y => (hd y).hasDerivAt⟩

end Q484.Curve

