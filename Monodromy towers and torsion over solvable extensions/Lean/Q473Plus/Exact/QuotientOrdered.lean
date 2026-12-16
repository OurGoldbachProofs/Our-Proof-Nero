import Q473Plus.Exact.QuotientRank

noncomputable section
namespace Q473Plus.Exact
open Module Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {p m : ℕ} [Fact p.Prime]

theorem orderedSmithBasis (S : Submodule ℤ_[p] (Fin m → ℤ_[p]))
    (hr : finrank ℤ_[p] S = finrank ℤ_[p] (Fin m → ℤ_[p])) :
    ∃ (b : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) (e : Fin m → ℕ),
      Monotone e ∧
      S = Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i) := by
  obtain ⟨b,e,hs⟩ := integralSmithBasis S hr
  let σ := Tuple.sort e
  refine ⟨b.reindex σ.symm, e ∘ σ, Tuple.monotone_sort e, hs.trans ?_⟩
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i, by simp [Basis.reindex_apply]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ i, by simp [Basis.reindex_apply]⟩

theorem primaryOrderedFactors {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin m) A.Points)
    (h : ℕ) [Finite (PrimaryTower A p h)] :
    ∃ (b : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) (e : Fin m → ℕ),
      Monotone e ∧
      integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h =
        Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i) ∧
      Nonempty (PrimaryTower A p h ≃+ (∀ i, ZMod (p ^ e i))) := by
  obtain ⟨b,e,he,hs⟩ := orderedSmithBasis _ (primaryFullRank A E h)
  exact ⟨b,e,he,hs,⟨primaryInvariantFactors A E h b e hs⟩⟩

end Q473Plus.Exact
