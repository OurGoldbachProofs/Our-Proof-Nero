import Q473Plus.Exact.UniformEntry
import Q473Plus.Exact.Bracket

namespace Q473Plus.Exact
variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} [Fact p.Prime] [AddCommGroup A] [Module ℤ_[p] A]

def relativeOpen (U K : Subgroup G) : Prop :=
  ∃ W : Set G, IsOpen W ∧ (K : Set G) = (U : Set G) ∩ W

def allDerivedOpen (U : Subgroup G) : Prop :=
  ∀ K : Subgroup G, K ≤ U → relativeOpen U K →
    relativeOpen K (⁅K,K⁆ : Subgroup G).topologicalClosure

theorem inheritDerivedOpen {U K : Subgroup G} (op : relativeOpen U K)
    (sub : K ≤ U) (h : allDerivedOpen U) : allDerivedOpen K := by
  rintro T le ⟨W,hw,eq⟩
  obtain ⟨V,hv,eq'⟩ := op
  apply h T (le.trans sub)
  exact ⟨V ∩ W,hv.inter hw,by rw [eq,eq',Set.inter_assoc]⟩

/-- Kionke–Klopsch, arXiv:1707.08485v3, proof of Proposition 3.9,
page 19, with the relative subgroup trivial. Only the one-step
uniform-group theorem is imported as a hypothesis. -/
theorem uniformTower (uniform : Subgroup G → Prop)
    (L : Subgroup G → Submodule ℤ_[p] A) (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (kk : ∀ U, uniform U → allDerivedOpen U →
      uniform (⁅U,U⁆ : Subgroup G).topologicalClosure ∧
      L (⁅U,U⁆ : Subgroup G).topologicalClosure = bracketSpan B (L U))
    (H : ℕ → Subgroup G) (dec : Antitone H)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup G).topologicalClosure)
    (r : ℕ) (init : uniform (H r)) (fab : allDerivedOpen (H r)) :
    ∀ n ≥ r, uniform (H n) ∧ allDerivedOpen (H n) ∧
      L (H (n+1)) = bracketSpan B (L (H n)) := by
  have aux (n : ℕ) (hn : r ≤ n) : uniform (H n) ∧ allDerivedOpen (H n) := by
    induction n,hn using Nat.le_induction with
    | base => exact ⟨init,fab⟩
    | succ n _ ih =>
      have op := ih.2 (H n) le_rfl ⟨Set.univ,isOpen_univ,(Set.inter_univ _).symm⟩
      rw [← step] at op
      exact ⟨by rw [step]; exact (kk _ ih.1 ih.2).1,
        inheritDerivedOpen op (dec (Nat.le_succ n)) ih.2⟩
  intro n hn
  obtain ⟨u,f⟩ := aux n hn
  exact ⟨u,f,by rw [step]; exact (kk _ u f).2⟩

end Q473Plus.Exact
