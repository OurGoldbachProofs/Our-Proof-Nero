import Q473Plus.TateAnnihilator

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact.Words

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem plane_pull_range {A B : AbelianVariety K}
    (E : LayerCoordinates p I A.Points) (F : LayerCoordinates p J B.Points)
    (f : GroundMap A B) (u : GroundMap B A)
    (uf : ∀ x, u.pts (f.pts x) = p • x) (fu : ∀ y, f.pts (u.pts y) = p • y)
    (first last middle : Fin n)
    (g : (I → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (e : killedBy A.Points p 1 ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (dual : ∀ v x, levelPair E 1 (by decide) v x = 0 ↔ e x (residueReduction p n (g v)) = 0)
    (ann : ∀ v, (∀ x : killedBy A.Points p 1, f.pts x.val = 0 →
        e x (residueReduction p n v) = 0) ↔
        v ∈ (planeMap first last middle).range.comap (residueReduction p n)) :
    (g.toAddMonoidHom.comp (tatePull E F f.pts)).range =
      (planeMap first last middle).range.comap (residueReduction p n) := by
  apply AddSubgroup.ext
  intro z
  obtain ⟨v,rfl⟩ := g.surjective z
  have hg : g v ∈ (g.toAddMonoidHom.comp (tatePull E F f.pts)).range ↔
      v ∈ (tatePull E F f.pts).range := by
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,g.injective hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,rfl⟩
  rw [hg,tatePull_range E F f.pts u.pts uf fu,← ann]
  simp only [dual]

end Q473Plus
