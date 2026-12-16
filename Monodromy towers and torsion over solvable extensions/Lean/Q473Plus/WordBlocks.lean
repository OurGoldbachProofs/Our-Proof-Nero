import Q473Plus.ClosedBlockIndex
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_from_blocks (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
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
    (upper : ∀ h L, (L = ⊤ ∨ L = (planeMap first last middle).range.comap (residueReduction p n)) →
      ∀ σ ∈ Subgroup.derivedSeries (Gal K) h, ∀ x ∈ L,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), ∃ z ∈ L,
        D (ρ σ) x - x - blockLie Z z ∈ matrixImages (weightSL (p : ℤ_[p]) n (r*2^h)) L)
    (lower : ∀ h L, (L = ⊤ ∨ L = (planeMap first last middle).range.comap (residueReduction p n)) →
      ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), ∀ z ∈ L,
      ∃ t ∈ closure (ρ '' (Subgroup.derivedSeries (Gal K) h : Set (Gal K))),
      ∃ x ∈ L, D t x - x = blockLie Z z) :    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B A, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  obtain ⟨B,f,t,F,d,fin,card,sur,tf,ft,other,range⟩ :=
    plane_lattice_isogeny analytic quotients A dim first last middle distinct E g triv away
  have top : g.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr g.surjective
  refine ⟨B,f,d,fin,card,sur,⟨t,ft⟩,word_fields_from_lattices analytic bits period hq cop hu hun hr frac
    large first last middle hf hl hm B A other away F E _ _ range top
    (fun h => weightSL (p : ℤ_[p]) n (r*2^h)) (fun _ => rfl) ?_ ?_⟩
  · intro h x
    rw [← closed_block_index F (g.toAddMonoidHom.comp (tatePull E F f.pts)) ρ D cont
      (by intro σ v; simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
        dual_natural E F f.pts σ (f.equivariant σ),act]) h _ range _ (upper h _ (.inr rfl)) (lower h _ (.inr rfl))]
    exact quotient_difference_criterion E F f.pts t.pts ft f.equivariant g (fun σ => D (ρ σ)) act _ range h x
  · intro h x
    rw [← closed_block_index E g.toAddMonoidHom ρ D cont act h _ top _ (upper h _ (.inl rfl)) (lower h _ (.inl rfl)),← top]
    exact difference_criterion E g.toAddMonoidHom g.injective (fun σ => D (ρ σ)) act h x

end Q473Plus


