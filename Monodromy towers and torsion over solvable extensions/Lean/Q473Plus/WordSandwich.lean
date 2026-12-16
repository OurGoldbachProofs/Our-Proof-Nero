import Q473Plus.WordWithError
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_sandwich (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (triv : ∀ σ : Gal K, ∀ x : killedBy A.Points p 1, σ • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    {T : Type*} [TopologicalSpace T] (ρ : Gal K → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ σ x, g ((LayerCoordinates.representation (Gal K) E σ).val.transpose.mulVec x) = D (ρ σ) (g x))

    (expBlock : Matrix (Fin n) (Fin n) ℤ_[p] → T)
    (factor : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ U : ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])),
        (∀ x, ∃ y, U x - x = p • y) ∧ (∀ x, D (expBlock Z) x - x = blockLie Z (U x)))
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
  have deep (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
      (hL : L = ⊤ ∨ L = (planeMap first last middle).range.comap (residueReduction p n)) :
      ∀ z, p • z ∈ L := by
    rcases hL with rfl|rfl
    · exact fun _ => AddSubgroup.mem_top _
    · exact plane_contains_p first last middle
  refine word_fields_with_error analytic bits period hq cop hu hun hr frac large first last middle
    hf hl hm distinct quotients A dim E g triv away ρ D cont act ?_ ?_
  · intro h L hL σ hσ x hx
    obtain ⟨Z,hZ,he⟩ := outside h σ hσ
    obtain ⟨U,hu',eq⟩ := factor h Z hZ
    obtain ⟨y,hy⟩ := hu' x
    refine ⟨Z,hZ,U x,?_,?_⟩
    · have a := L.add_mem (hy.symm ▸ deep L hL y : U x - x ∈ L) hx
      simpa using a
    · rw [← eq x,sub_sub_sub_cancel_right]
      exact he x
  · intro h L hL Z hZ z hz
    obtain ⟨U,hu',eq⟩ := factor h Z hZ
    obtain ⟨x,rfl⟩ := U.surjective z
    obtain ⟨y,hy⟩ := hu' x
    refine ⟨expBlock Z,inside h Z hZ,x,?_,eq x⟩
    have a := L.sub_mem hz (hy.symm ▸ deep L hL y : U x - x ∈ L)
    simpa using a

end Q473Plus

