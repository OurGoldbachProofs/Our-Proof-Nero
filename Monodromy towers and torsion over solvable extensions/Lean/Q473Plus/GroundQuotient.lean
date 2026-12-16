import Q473Plus.QuotientAway

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem ground_quotient (quotients : HasFiniteQuotients) (A : AbelianVariety K)
    (W : AddSubgroup A.Points) (finite : (W : Set A.Points).Finite)
    (stable : ∀ g : Gal K, ∀ x ∈ W, g • x ∈ W)
    (killed : ∀ x ∈ W, p • x = 0)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A),
      B.dim = A.dim ∧ Function.Surjective f.pts ∧ f.pts.ker = W ∧
      (∀ x, u.pts (f.pts x) = p • x) ∧ (∀ y, f.pts (u.pts y) = p • y) ∧
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0) := by
  obtain ⟨B,f,dim,sur,ker,lift⟩ := quotients A W finite (fun g x hx => stable g x hx)
  obtain ⟨u,comp⟩ := lift A (GroundMap.times A p) (fun x hx => killed x hx)
  have h : ∀ x, u.pts (f.pts x) = p • x := comp
  refine ⟨B,f,u,dim,sur,ker,h,?_,away_of_quotient f u sur h away⟩
  intro y
  obtain ⟨x,rfl⟩ := sur y
  rw [h,map_nsmul]

end Q473Plus
