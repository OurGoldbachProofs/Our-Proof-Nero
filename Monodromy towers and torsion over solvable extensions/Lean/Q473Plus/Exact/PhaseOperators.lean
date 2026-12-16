import Q473Plus.Exact.ExtendOperator
import Q473Plus.Exact.ActualPresentation
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem phase_operators (proj : ∀ x, P (P x) = P x)
    (S : Submodule ℚ_[p] (CornerEnd P)) (h : CornerPresentation H P S) :
    ∃ (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
      (_semi : LieAlgebra.IsSemisimple ℚ_[p] T) (_fin : Fintype (SimpleIndex ℚ_[p] T))
      (B J : Type) (_ : Finite B) (_ : Fintype J) (u : ℕ → B) (w : B → J → T)
      (d : ℕ → SimpleIndex ℚ_[p] T → ℤ) (q : ℕ), 0 < q ∧
      (∀ᶠ n in atTop, u (n+q) = u n) ∧
      (∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤) ∧
      (∀ᶠ n in atTop, Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range fun j =>
          (extendOperator P (atomScale (fun i => (p : ℚ_[p]) ^ d n i) (w (u n) j)).val).restrictScalars ℤ_[p])) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  obtain ⟨T,semi,fin,E,ev,B,J,fb,fj,u,w,d,q,hq,cycle,span,gen,rate⟩ := h
  refine ⟨T,semi,fin,B,J,fb,fj,u,w,d,q,hq,cycle,span,?_,rate⟩
  filter_upwards [gen] with n hn
  rw [← corner_image,hn,extend_span]
  simp only [ev]
end Q473Plus.Exact
