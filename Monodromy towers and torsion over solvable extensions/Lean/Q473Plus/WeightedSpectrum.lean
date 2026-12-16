import Q473Plus.Exact.PhaseRational
import Q473Plus.Exact.WeightedFrame
import Q473Plus.Unsorted
import Q473Plus.PairSpectrum

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

set_option maxHeartbeats 900000
theorem weighted_spectrum (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S I J : Type} [Fintype S] [Fintype I] [DecidableEq I] [Fintype J]
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (pos : ∀ k, 0 ≤ ρ k) (per : ∀ k, Function.Periodic (β k) q)
    (depth : ∀ k, ∀ᶠ n in atTop, (D n k : ℚ) = ρ k * 2^n + β k n)
    (v : S → J → I → Fin (2*g) → ℚ_[p])
    (gen : ∀ᶠ n in atTop, (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ k, (p : ℚ_[p]) ^ D n k • v (u n) j k))
    (full : Submodule.span ℚ_[p] (Set.range fun t : S × J × I => v t.1 t.2.1 t.2.2) = ⊤)
    (common : ∀ s t j k, isolate k (v t j k) ∈ Submodule.span ℚ_[p] (Set.range (v s))) :
    LocalSpectrum i.variety p := by
  classical
  obtain ⟨A,U,uaIdx,ua,supp,blocks⟩ := weighted_frame v ρ full common
  let T := fun l => ({uaIdx l} : Finset I)
  have ht : ∀ l, (T l).Nonempty := fun l => Finset.singleton_nonempty _
  obtain ⟨c₀,hc₀⟩ := phase_rational U T v (by
    intro s l k hk
    obtain rfl := Finset.mem_singleton.mp hk
    exact blocks s l)
  obtain ⟨W,hw,inside⟩ := phase_inner U D T ht _ c₀ u v gen hc₀
  obtain ⟨phase,b,c,hp,hu,hd,hc⟩ := active_refinement u hq cycle D ρ β per depth T ht
  let e (n : ℕ) (j : Fin (2*g)) := (T j).inf' (ht j) (D n)
  let r (j : Fin (2*g)) := (T j).inf' (ht j) ρ
  let Z := fun j => Finset.univ.filter fun k => r j ≤ ρ k
  have inc : ∀ j, ∀ k ∈ Z j, r j ≤ ρ k := fun _ _ hk => (Finset.mem_filter.mp hk).2
  obtain ⟨F,hF⟩ := pair_stability U phase D e ρ r b c Z inc hd hc
    (fun n => (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
      (actualCoordinates analytic p i)).range n).map integralInclusion)
    (fun s => v s.1) (by simpa only [hu] using gen)
    (fun s j k l h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [r,T] using supp s.1 j k l h⟩)
    W hw inside
  exact localSpectrum_unsorted analytic i A U ua phase hq hp e r c
    (fun j => Finset.le_inf' (ht j) _ (fun k _ => pos k)) hc F hF
end Q473Plus
