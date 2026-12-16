import Q473Plus.ResidueChange

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact.Words

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

theorem plane_lattice_isogeny (analytic : Q473.ModelBridge.GeometricUniformisation)
    (quotients : HasFiniteQuotients) (A : AbelianVariety K) (dim : A.dim = n)
    (first last middle : Fin n) (hm : middle ≠ last)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (triv : ∀ σ : Gal K, ∀ x : killedBy A.Points p 1, σ • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A)
      (F : LayerCoordinates p (Fin (2*n)) B.Points),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∀ x, u.pts (f.pts x) = p • x) ∧
      (∀ y, f.pts (u.pts y) = p • y) ∧
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0) ∧
      (g.toAddMonoidHom.comp (tatePull E F f.pts)).range =
        (planeMap first last middle).range.comap (residueReduction p n) := by
  obtain ⟨e,he⟩ := plane_pairing E g
  obtain ⟨B,f,u,d,fin,card,sur,uf,fu,other,ann⟩ :=
    primary_plane_quotient analytic quotients A first last middle hm e triv away
  obtain ⟨ι,b,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 B
  obtain ⟨F⟩ := nonempty_layer_coordinates B ι b p (Fin (2*n)) (by rw [Fintype.card_fin,d,dim])
  rw [dim] at card
  exact ⟨B,f,u,F,d.trans dim,fin,card,sur,uf,fu,other,
    plane_pull_range E F f u uf fu first last middle g e he ann⟩

end Q473Plus
