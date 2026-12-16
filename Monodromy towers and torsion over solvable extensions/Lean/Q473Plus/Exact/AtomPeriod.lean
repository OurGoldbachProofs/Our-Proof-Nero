import Q473Plus.Exact.AtomStates
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {A V R : Type*} [LieRing A] [LieAlgebra ℚ_[p] A]
    [LieAlgebra.IsSemisimple ℚ_[p] A] [Fintype (SimpleIndex ℚ_[p] A)]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype R] [DecidableEq R]
    (E : A ≃ₗ[ℚ_[p]] V) (b : Basis R ℚ_[p] V)
local notation "Idx" => SimpleIndex ℚ_[p] A

noncomputable def depthScale (a : Idx → ℤ) := transportScale E fun i => (p : ℚ_[p]) ^ a i

theorem depth_comp (a c : Idx → ℤ) (x : V) :
    depthScale E a (depthScale E c x) = depthScale E (a+c) x := by
  unfold depthScale
  rw [scale_mul]
  have h : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Pi.add_apply,zpow_add₀ h,Pi.mul_def]

theorem depth_bracket (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, B x y = E ⁅E.symm x,E.symm y⁆) (a : Idx → ℤ) (x y : V) :
    B (depthScale E a x) (depthScale E a y) = depthScale E (a+a) (B x y) := by
  rw [← depth_comp,br,br]
  let w : Idx → ℚ_[p] := fun i => (p : ℚ_[p]) ^ a i
  change E ⁅E.symm (E (atomScale w (E.symm x))),E.symm (E (atomScale w (E.symm y)))⁆ =
    E (atomScale w (E.symm (E (atomScale w (E.symm (E _))))))
  simp only [LinearEquiv.symm_apply_apply,atom_scale_bracket]

theorem atom_period (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, B x y = E ⁅E.symm x,E.symm y⁆)
    (L : ℕ → Submodule ℤ_[p] V) (step : ∀ᶠ n in atTop, L (n+1) = bracketSpan B (L n))
    (d : ℕ → Idx → ℤ) (F : ℕ → Submodule ℤ_[p] V) (finite : Finite (Set.range F))
    (eq : ∀ n, L n = (F n).map (depthScale E (d n)))
    (upper : ∀ n x, x ∈ F n → ∀ i j, ‖atomCoord E b i j x‖ ≤ 1)
    (hit : ∀ n i, ∃ x ∈ F n, ∃ j, ‖atomCoord E b i j x‖ = 1)
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ)) :
    ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, F (n+q) = F n) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  let u := fun n => (⟨F n,n,rfl⟩ : Set.range F)
  have one (x : V) : depthScale E 0 x = x := by
    simpa [depthScale,Pi.one_def] using scale_one E x
  obtain ⟨read,hr⟩ := primitiveDepth (depthScale E) (fun s : Set.range F => s.val)
    (fun i j x => atomCoord E b i j x) (fun a => coord_diag E b _)
    (by rintro ⟨_,n,rfl⟩; exact upper n) (by rintro ⟨_,n,rfl⟩;exact hit n)
  obtain ⟨start,hs⟩ := eventually_atTop.mp step
  obtain ⟨q,hq,hper,slopes⟩ := normalizedSpectrum B (depthScale E) (depth_comp E) one
    (depth_bracket E B br) (fun s : Set.range F => s.val) Subtype.val_injective read hr
    u d start (fun n hn => by change (F (n+1)).map _ = bracketSpan B ((F n).map _)
                              rw [← eq,← eq,hs n hn]) diverge
  exact ⟨q,hq,hper.mono (fun n h => congrArg Subtype.val h),slopes⟩
end Q473Plus.Exact
