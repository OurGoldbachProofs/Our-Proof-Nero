import Q473Plus.Elliptic.PlaneScalar

namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge Exact.Words
variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

theorem plane_scalar_from_full_image (analytic : Q473.ModelBridge.GeometricUniformisation)
    (quotients : HasFiniteQuotients) (A : AbelianVariety K) (dim : A.dim = n)
    {G V F : Type*} [Group G] [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup V] [Module F V] [Module.Free F V] [Module.Finite F V]
    (B : V →ₗ[F] V →ₗ[F] F) (alt : ∀ x, B x x = 0)
    (w v : V) (hw : B w v = 1)
    (ρ : G →* V ≃ₗ[F] V)
    (full : ∀ e : V ≃ₗ[F] V, (∀ x y, B (e x) (e y) = B x y) → ∃ g, ρ g = e)
    (act : ↥(geometricEndRing A) →+* Module.End F V) (faithful : Function.Injective act)
    (descend : ∀ f, ∃ H : Subgroup G, H.index ≠ 0 ∧
      ∀ g ∈ H, ∀ y, act f (ρ g y) = ρ g (act f y))
    (integral : ∀ f, ∃ t d : ℤ, LinearMap.trace F V (act f) = t ∧
      LinearMap.det (act f) = d)
    (first last middle : Fin n) (hm : middle ≠ last)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (triv : ∀ σ : Gal K, ∀ x : killedBy A.Points p 1, σ • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A)
      (F : LayerCoordinates p (Fin (2*n)) B.Points),
      B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∀ x, u.pts (f.pts x) = p • x) ∧
      (∀ y, f.pts (u.pts y) = p • y) ∧
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0) ∧
      (g.toAddMonoidHom.comp (tatePull E F f.pts)).range =
        (planeMap first last middle).range.comap (residueReduction p n) := by
  exact plane_scalar_isogeny analytic quotients A dim
    (geometric_scalar B alt w v hw ρ full act faithful descend integral)
    first last middle hm E g triv away

end Q473Plus.Elliptic
