import Q473Plus.TrivialFirstLayer
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_congruence (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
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
    {T : Type*} [TopologicalSpace T] (ρ : Gal K → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ σ x, g ((LayerCoordinates.representation (Gal K) E σ).val.transpose.mulVec x) = D (ρ σ) (g x))

    (expBlock : Matrix (Fin n) (Fin n) ℤ_[p] → T)
    {R : Type*} [NormedRing R] [NormedAlgebra ℚ_[p] R] [CompleteSpace R]
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* R) (ci : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : R) (NormedSpace.expSeries ℚ_[p] R).radius)
    (blocks : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), ∃ M N,
      ι M = NormedSpace.exp (ι Z) ∧ ι N = NormedSpace.exp (ι (-Z.transpose)) ∧
      ∀ x, D (expBlock Z) x = (M.mulVec x.1,N.mulVec x.2))
    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      expBlock Z ∈ closure (ρ '' (Subgroup.derivedSeries (Gal K) h : Set (Gal K))))
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (Gal K) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (ρ σ) x - D (expBlock Z) x = p^((r*2^h)/n+2) • e) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B A, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  refine word_fields_exponential analytic bits period hq cop hu hun hr frac large first last middle
    hf hl hm distinct quotients A dim E g ?_ away ρ D cont act expBlock ι ci inj small blocks inside outside
  intro σ
  apply trivial_first_layer E g σ
  intro x
  rw [act]
  obtain ⟨Z,hZ,he⟩ := outside 0 σ (by simp)
  obtain ⟨M,N,hm',hn',eq⟩ := blocks 0 Z hZ
  have ht : 2*n ≤ r*2^0 := by simpa using large
  obtain ⟨U,_,e⟩ := exponential_block_factor ι ci inj small ht hZ M N hm' hn'
  obtain ⟨y,hy⟩ := he (g x)
  have ed : D (expBlock Z) (g x) - g x = blockLie Z (U (g x)) := by rw [eq]; exact e _
  have a : ∃ z, blockLie Z (U (g x)) = p • z := by
    obtain ⟨B,hB⟩ := weight_deep ht hZ
    refine ⟨p • blockLie B (U (g x)),?_⟩
    rw [hB,pow_two,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    simp only [blockLie,Matrix.transpose_smul,Matrix.smul_mulVec,Prod.smul_mk,smul_neg]
  obtain ⟨z,hz⟩ := a
  refine ⟨p^((r*2^0)/n+1) • y + z,?_⟩
  rw [← sub_add_sub_cancel (D (ρ σ) (g x)) (D (expBlock Z) (g x)) (g x),hy,ed,hz,
    smul_add,← mul_smul,← pow_succ']
end Q473Plus

