import Q473Plus.KernelPrimary
import Q473Plus.Exact.RealizationQuotient

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Exact.Words

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

theorem primary_plane_quotient (analytic : Q473.ModelBridge.GeometricUniformisation) (quotients : HasFiniteQuotients) (A : AbelianVariety K)
    (first last middle : Fin n) (hm : middle ≠ last)
    (e : killedBy A.Points p 1 ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (triv : ∀ g : Gal K, ∀ x : killedBy A.Points p 1, g • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A),
      B.dim = A.dim ∧ Finite f.pts.ker ∧ (∃ a ≤ 2 * A.dim, Nat.card f.pts.ker = p ^ a) ∧ Function.Surjective f.pts ∧
      (∀ x, u.pts (f.pts x) = p • x) ∧ (∀ y, f.pts (u.pts y) = p • y) ∧
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0) ∧
      ∀ v, (∀ x : killedBy A.Points p 1, f.pts x.val = 0 →
        e x (residueReduction p n v) = 0) ↔
        v ∈ (planeMap first last middle).range.comap (residueReduction p n) := by
  obtain ⟨B,f,u,dim,sur,uf,fu,other,ann⟩ :=
    plane_quotient quotients A first last middle hm e triv away
  obtain ⟨fin,card⟩ := kernel_primary analytic f u uf
  exact ⟨B,f,u,dim,fin,card,sur,uf,fu,other,ann⟩

end Q473Plus
