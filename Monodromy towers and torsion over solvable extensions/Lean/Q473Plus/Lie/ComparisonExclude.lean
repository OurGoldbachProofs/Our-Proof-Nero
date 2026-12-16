import Q473Plus.Lie.WeightMap
import Q473Plus.Lie.SandwichExclude
import Q473Plus.Lie.PrimaryPrecision

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
variable {p d : ℕ} [Fact p.Prime] {H : Type} [Group H]

theorem comparison_exclude (π : (Mat d p)ˣ →* H) (U W : Subgroup (Mat d p)ˣ)
    (same : W.map π = U.map π)
    (S : Set (Mat d p)) (a b n : ℕ) (hn : a+b < n)
    (red : ∀ g h : (Mat d p)ˣ, π g = π h → ∀ i k, (p : ℤ_[p])^n ∣ g.val i k - h.val i k)
    {L : Type} [Field L] [Algebra ℚ_[p] L] (O : LocalIntegers p L)
    (sand : Sandwich S U (p : ℤ_[p]) n b (Module.finrank ℚ_[p] L))
    (u : Fin d → O.V) (hu : ∃ i, u i = 1)
    (he : ∀ g : W, ∃ c : O.V, (g.val : Mat d p).map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u)
    {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (φ : O.V →+* V) (hp : (p : V) ≠ 0) (hnp : ¬ IsUnit (p : V))
    (δ : V) (hδ : δ^2 ∣ (p : V)^a) (P Q : Matrix (Fin d) (Fin d) V)
    (inv : Q * P = δ • (1 : Matrix (Fin d) (Fin d) V))
    (rep : ∀ f : Fin (Module.finrank ℚ_[p] L) → Fin (Module.finrank ℚ_[p] L) → Mat d p,
      (∀ k l, f k l ∈ S) → ∀ l, Repeated (P * columnBlock
        (φ.comp (algebraMap ℤ_[p] O.V)) (fun k => φ (O.basis k)) f l * Q)) : False := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨x,hx⟩ := weight_flat O φ u
  refine sandwich_exclude (φ.comp (algebraMap ℤ_[p] O.V)) (fun k => φ (O.basis k))
    (p : ℤ_[p]) a b n hn (by simpa using hp) (by simpa using hnp) S U sand δ
    (by simpa using hδ) P Q inv rep (fun k => φ (u k)) i (by simp [hi]) x hx ?_
  intro g hg
  have mem : π g ∈ W.map π := by rw [same]; exact ⟨g,hg,rfl⟩
  obtain ⟨h,hh,eq⟩ := mem
  obtain ⟨c,hc⟩ := he ⟨h,hh⟩
  exact ⟨h.val,red g h eq.symm,φ c,weight_map O φ u h.val c hc⟩
end Q473Plus.Lie.Nearby
