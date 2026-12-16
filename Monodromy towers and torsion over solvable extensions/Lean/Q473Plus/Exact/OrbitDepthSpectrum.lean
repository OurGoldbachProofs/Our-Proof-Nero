import Q473Plus.Exact.GroupDepthSpectrum
import Q473Plus.Exact.OrbitLower
import Q473Plus.Exact.OrbitStable
namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie Q473Plus.Cad NormedSpace
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]
    {V G S I J : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite S]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [Module ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ] [IsScalarTower ℤ_[p] ℚ_[p] A] [IsUltrametricDist A]

theorem closedTowerNormal {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (H : ℕ → Subgroup Y)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup Y).topologicalClosure)
    (g : H 0) (n : ℕ) : ∀ h ∈ H n, g.val*h*g.val⁻¹ ∈ H n := by
  induction n with
  | zero =>
    exact fun h hh => (H 0).mul_mem ((H 0).mul_mem g.property hh) ((H 0).inv_mem g.property)
  | succ n ih =>
    let f := (MulAut.conj g.val).toMonoidHom
    have sub : (H n).map f ≤ H n := by
      rintro _ ⟨h,hh,rfl⟩
      exact ih h hh
    have sub' : (⁅H n,H n⁆ : Subgroup Y).map f ≤ ⁅H n,H n⁆ := by
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono sub sub
    rw [step]
    have cf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
    intro h hh
    let Z : Set Y := (⁅H n,H n⁆ : Subgroup Y)
    have hz : Z ⊆ f ⁻¹' closure Z := fun z hz => subset_closure (sub' ⟨z,hz,rfl⟩)
    exact closure_minimal hz (isClosed_closure.preimage cf) hh

variable {W R : Type*} [LieRing W] [LieAlgebra ℚ_[p] W] [LieAlgebra.IsSemisimple ℚ_[p] W]
    [Fintype R] [DecidableEq R] [Finite I] [FiniteDimensional ℚ_[p] V] [FiniteDimensional ℚ_[p] A]

theorem orbitDepthSpectrum {K T : Type*} [Finite K] [Nonempty K]
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (cd : Continuous fun x : (I → ℚ_[p]) × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0) (unit : ∀ x, D 1 x = x)
    (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (coord : I → K → V → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = a i * coord i j x)
    (L : ℕ → Submodule ℤ_[p] V) (fg : ∀ n, (L n).FG)

    (cont : ∀ i j, Continuous (coord i j)) (cz : ∀ i j, coord i j 0 = 0)
    (active : ∀ n i, ∃ x ∈ L n, ∃ j, coord i j x ≠ 0)
    (C : Set V) (hc : IsCompact C) (box : ∀ x, (∀ i j, ‖coord i j x‖ ≤ 1) → x ∈ C)
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : V →ₗ[ℚ_[p]] A) (hi : IsEmbedding ι)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : A) (f : J → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (comm : ∀ x ∈ P, ∀ y ∈ P, ∃ (w : A) (f : T → A),
      exp x * exp y * exp (-x) * exp (-y) = exp (B x y + w) ∧
      HasSum f w ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (H : ℕ → Subgroup Aˣ) (dec : Antitone H) (closed : ∀ n, IsClosed (H n : Set Aˣ))
    (shrink : ∀ W ∈ 𝓝 (1 : Aˣ), ∀ᶠ n in atTop, (H n : Set Aˣ) ⊆ W)
    (right : ∀ g ∈ H 0, exp (matrixLog hr g.val) = g.val)
    (bound : ∀ g ∈ H 0, matrixLog hr g.val ∈ P)
    (span : ∀ n, Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) = (L n).map (ι.restrictScalars ℤ_[p]))
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup Aˣ).topologicalClosure)
    (E : W ≃ₗ[ℚ_[p]] V)
    (lie : ∀ x y, ι (E ⁅x,y⁆) = ι (E x) * ι (E y) - ι (E y) * ι (E x))
    (X : H 0 → V) (logX : ∀ g : H 0, ι (X g) = matrixLog hr g.val.val)
    (sp : Submodule.span ℚ_[p] (Set.range X) = ⊤)
    (action : H 0 → V → V)
    (ad : ∀ g x, ι (action g x) = g.val.val * ι x * (g.val⁻¹).val)
    (Q : Submodule ℤ_[p] V) (op : (Q : Set V) ∈ 𝓝 (0 : V))
    (e : (R → ℤ_[p]) ≃L[ℤ_[p]] Q) (dim : Module.finrank ℚ_[p] V = Fintype.card R)
    (detect : ∀ F : LieIdeal ℚ_[p] W, IsAtom F → ∃ i, ∀ x ∈ Fᶜ, ∀ j, coord i j (E x) = 0)
    (integral : ∀ g x, x ∈ C → action g x ∈ Q)
    (equiv : ∀ g a x, action g (D a x) = D a (action g x))
    : ∃ (d : ℕ → I → ℤ) (q : ℕ), 0 < q ∧ (∀ᶠ n in atTop,
        (L (n+q)).map (D fun i => ((p : ℚ_[p]) ^ d (n+q) i)⁻¹) =
        (L n).map (D fun i => ((p : ℚ_[p]) ^ d n i)⁻¹)) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  have stable (g : H 0) (n : ℕ) : ∀ x ∈ L n, action g x ∈ L n :=
    orbitStable (ι.restrictScalars ℤ_[p]) hi.injective (H n)
      (fun h => matrixLog hr h.val)
      (fun h hh => small _ (bound h (dec (Nat.zero_le n) hh)))
      (fun h hh => right h (dec (Nat.zero_le n) hh)) (L n) (span n)
      g.val (closedTowerNormal H step g n) (action g) (ad g)
  obtain ⟨U,hu,lower⟩ := orbitLower ι hi.injective E lie (H 0).subtype X
    (fun g => by rw [logX]; exact small _ (bound g.val g.property))
    (fun g => by rw [logX]; exact right g.val g.property) sp action ad Q op e dim C hc
    coord cont detect integral D equiv L stable
  exact groupDepthSpectrum b cb D cd zero unit act hom coord diag L fg cont cz active C hc box U hu
    (fun M hM inside => lower M hM (fun x hx => box x (inside x hx)))
    hr (ι.restrictScalars ℤ_[p]) hi B br jac P small left series comm H dec closed
    shrink right bound span step

end Q473Plus.Exact
