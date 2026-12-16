import Q473Plus.DerivedRange
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_image (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    {T : Type*} [TopologicalSpace T] (U : Subgroup (Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])) (image : (LayerCoordinates.representation (Gal K) E).range = U) (π : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p] → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ M x, g (Matrix.mulVec (Matrix.transpose (M : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p]).val) x) = D (π M) (g x))

    (expBlock : Matrix (Fin n) (Fin n) ℤ_[p] → T)
    {R : Type*} [NormedRing R] [NormedAlgebra ℚ_[p] R] [CompleteSpace R]
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* R) (ci : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : R) (NormedSpace.expSeries ℚ_[p] R).radius)
    (blocks : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), ∃ M N,
      ι M = NormedSpace.exp (ι Z) ∧ ι N = NormedSpace.exp (ι (-Z.transpose)) ∧
      ∀ x, D (expBlock Z) x = (M.mulVec x.1,N.mulVec x.2))
    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      expBlock Z ∈ closure ((fun u : U => π u.val) '' (Subgroup.derivedSeries U h : Set U)))
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries U h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (π σ.val) x - D (expBlock Z) x = p^((r*2^h)/n+2) • e) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B A, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  let ρ := LayerCoordinates.representation (Gal K) E
  refine word_fields_congruence analytic bits period hq cop hu hun hr frac large first last middle
    hf hl hm distinct quotients A dim E g away (fun σ => π (ρ σ)) D cont (fun σ => act (ρ σ))
    expBlock ι ci inj small blocks ?_ ?_
  · intro h Z hZ
    rw [derived_range_project ρ U image h π]
    exact inside h Z hZ
  · intro h σ hσ
    have mem : ρ σ ∈ U.subtype '' (Subgroup.derivedSeries U h : Set U) := by
      rw [← derived_range_image ρ U image h]
      exact ⟨σ,hσ,rfl⟩
    obtain ⟨u,hu,eq⟩ := mem
    rw [← eq]
    exact outside h u hu
end Q473Plus

