import Q473Plus.Elliptic.Action
import Q473Plus.Elliptic.Total
import Q473Plus.Elliptic.Open
import Q473Plus.Elliptic.Frame

namespace Q473Plus.Elliptic
open Q473Plus.Exact Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem boundary (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)]
    (cases :
      (∃ N, ∀ n ≥ N, PrimaryTower A p n = PrimaryTower A p N) ∨
      (∃ (L : ℕ → Submodule ℤ_[p] (Triple ℚ_[p])) (N : ℕ),
        (∀ n ≥ N, L (n+1) = bracketSpan (bracket ℤ_[p]) (L n)) ∧
        (L N).FG ∧
        (∀ n ≥ N, Submodule.span ℚ_[p] (L n : Set (Triple ℚ_[p])) = ⊤) ∧
        ∀ n ≥ N, (integralCoinvariants
          (LayerCoordinates.representation (Gal K) E).range n).map integralInclusion = act (L n))) :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧ (∀ j, Function.Periodic (b j) 2) ∧
      ∀ᶠ n in atTop, Nonempty (PrimaryTower A p n ≃+ (∀ j, ZMod (p ^ a n j))) ∧
        ∀ j, (a n j : ℚ) = r j * 2^n + b j n) ∧
    Two (fun n => Real.log (Nat.card (PrimaryTower A p n))) := by
  suffices h : ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧ (∀ j, Function.Periodic (b j) 2) ∧
      ∀ᶠ n in atTop, Nonempty (PrimaryTower A p n ≃+ (∀ j, ZMod (p ^ a n j))) ∧
        ∀ j, (a n j : ℚ) = r j * 2^n + b j n by
    refine ⟨h,?_⟩
    obtain ⟨a,r,b,_,hb,he⟩ := h
    exact primaryTwo (X := fun n => ↥(PrimaryTower A p n)) Fact.out a r b hb he
  rcases cases with ⟨N,hN⟩ | ⟨L,N,step,frame,nz,image⟩
  · obtain ⟨_,e,he,_,hg⟩ := primaryOrderedFactors A E N
    refine ⟨fun _ => e,fun _ => 0,fun j _ => e j,fun _ => he,fun _ _ => rfl,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hN n hn]
    exact ⟨hg,fun j => by simp⟩
  · obtain ⟨a,r,b,ha,hg,hb,he⟩ := tower A E L step
      (tripleFrame _ frame (nz N le_rfl)) (fun n hn => fullNonzero _ (nz n hn))
      act act_scale image
    exact ⟨a,r,b,ha,hb,he.mono fun n hn => ⟨hg n,hn⟩⟩

end Q473Plus.Elliptic
