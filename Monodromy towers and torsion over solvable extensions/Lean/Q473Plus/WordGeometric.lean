import Q473Plus.WordAdelic
import Q473Plus.WordSimple
import Q473Plus.WordDimension
namespace Q473Plus
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_simple (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)


    (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n) (poincare : PoincareDecomposition) (ends : ↥(geometricEndRing A) ≃+* ℤ)
    (C : LayerCoordinates p (Fin (2*n)) A.Points)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (contρ : Continuous ρ) (sur : Function.Surjective ρ)
    (j : F p →* Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])
    (compat : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (res : ∀ (l : ℕ) [Fact l.Prime], l ≠ p → wordResidual n A l ρ)
    (V : Subgroup (F p)) (op : IsOpen (V : Set (F p)))
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    {T : Type*} [TopologicalSpace T] (π : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p] → T)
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
      expBlock Z ∈ closure ((fun u : V.map j => π u.val) '' (Subgroup.derivedSeries (V.map j) h : Set ↥(V.map j))))
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (V.map j) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (π σ.val) x - D (expBlock Z) x = p^((r*2^h)/n+2) • e) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E], ∃ (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨_,hn⟩ := denominator hq hu hun cop frac
  let first : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let middle : Fin n := ⟨(n+1)/2-1,by omega⟩
  have distinct : middle ≠ last := by
    intro h
    have := congrArg Fin.val h
    simp only [middle,last] at this
    omega
  obtain ⟨E,fin,realize⟩ := word_fields_adelic analytic bits period hq cop hu hun hr frac large
    first last middle rfl rfl rfl distinct quotients A dim C ρ contρ sur j compat res V op g π D cont
    act expBlock ι ci inj small blocks inside outside
  refine ⟨E,fin,?_⟩
  intro inst
  obtain ⟨P,B,f,dP,dB,ff,card,surj,⟨t,ht⟩,counts⟩ := realize
  have pos : 0 < B.dim := by omega
  obtain ⟨e⟩ := scalar_change_quotient analytic A ends E P B pos f t p (Fact.out : p.Prime).pos surj ht
  obtain ⟨Q,_,simple⟩ := scalar_geometric_simple analytic poincare B pos e
  exact ⟨P,B,f,dP,dB,⟨e⟩,⟨Q,simple⟩,ff,card,surj,⟨t,ht⟩,counts⟩
end Q473Plus
