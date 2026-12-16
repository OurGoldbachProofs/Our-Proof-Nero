import Q473Plus.SinglePrime
import Q473Plus.Exact.RealizationSymplectic
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Exact.Words

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem no_away_point {n l : ℕ} [Fact l.Prime] (hn : 3 ≤ n)
    [MulAction (Gal K) ((Fin n → ZMod (l^1)) × (Fin n → ZMod (l^1)))]
    (coord : killedBy A.Points l 1 ≃+ ((Fin n → ZMod (l^1)) × (Fin n → ZMod (l^1))))
    (act : ∀ g : Gal K, ∀ x y : killedBy A.Points l 1, g • x.val = y.val → coord y = g • coord x)
    (full : ∀ e : ((Fin n → ℤ_[l]) × (Fin n → ℤ_[l])) ≃ₗ[ℤ_[l]]
        ((Fin n → ℤ_[l]) × (Fin n → ℤ_[l])),
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : Gal K, ∀ x, g • reducePair (PadicInt.toZModPow 1) x =
        reducePair (PadicInt.toZModPow 1) (e x))
    (x : SolTorsion A) (hx : l • x = 0) : x = 0 := by
  obtain ⟨h,hh⟩ := exhausts A x
  let y : killedBy A.Points l 1 := ⟨x.val, by
    change (l^1) • x.val = 0
    rw [pow_one]
    exact congrArg (fun z : SolTorsion A => z.val) hx⟩
  have fix := derived_fixes_point A (h := h) x.val hh
  have hz : coord y = 0 := by
    apply away_level_fixed_zero 1 hn full h
    intro g hg
    exact (act g y y (fix g hg)).symm
  have e := coord.injective (hz.trans (map_zero coord).symm)
  exact Subtype.ext (congrArg (fun z : killedBy A.Points l 1 => z.val) e)

end Q473Plus

