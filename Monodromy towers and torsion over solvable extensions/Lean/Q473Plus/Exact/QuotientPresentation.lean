import Q473Plus.Exact.QuotientOrdered
import Q473Plus.Exact.QuotientColumns

noncomputable section
namespace Q473Plus.Exact
open Module Matrix Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

def integralInclusion : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (ι → ℚ_[p]) where
  toFun x i := x i
  map_add' x y := funext fun i => PadicInt.coe_add (x i) (y i)
  map_smul' a x := funext fun i => PadicInt.coe_mul a (x i)

theorem smithPresentation_of_basis (D : Matrix (Fin m) (Fin m) ℚ_[p])
    (S : Submodule ℤ_[p] (Fin m → ℤ_[p]))
    (b : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) (e : Fin m → ℕ)
    (he : Monotone e)
    (hs : S = Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i))
    (hc : columnLattice D = S.map integralInclusion) :
    smithPresentation D (fun i => (e i : ℤ)) := by
  let t := Pi.basisFun ℤ_[p] (Fin m)
  let f := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := Fin m)
  have hu : f (b.toMatrix t) * f (t.toMatrix b) = 1 := by
    rw [← map_mul, Basis.toMatrix_mul_toMatrix_flip, map_one]
  refine columnSmithPresentation D _ _ hu (fun i j => (t.toMatrix b i j).property)
    (fun i j => (b.toMatrix t i j).property) _ (fun i j hij => Int.ofNat_le.mpr (he hij)) ?_
  rw [hc, hs, Submodule.map_span, ← Set.range_comp, columnLattice]
  apply congrArg (Submodule.span ℤ_[p])
  apply congrArg Set.range
  funext j i
  rw [Matrix.mul_diagonal, zpow_natCast]
  change (((p : ℤ_[p]) ^ e j * b j i : ℤ_[p]) : ℚ_[p]) =
    ((t.toMatrix b i j : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ e j
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, mul_comm]
  simp [t, Basis.toMatrix_apply]

theorem primarySmithPresentation {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin m) A.Points)
    (h : ℕ) [Finite (PrimaryTower A p h)]
    (D : Matrix (Fin m) (Fin m) ℚ_[p])
    (hc : columnLattice D =
      (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h).map
        integralInclusion) :
    ∃ e : Fin m → ℕ, Monotone e ∧ smithPresentation D (fun i => (e i : ℤ)) ∧
      Nonempty (PrimaryTower A p h ≃+ (∀ i, ZMod (p ^ e i))) := by
  obtain ⟨b,e,he,hs,hf⟩ := primaryOrderedFactors A E h
  exact ⟨e,he,smithPresentation_of_basis D _ b e he hs hc,hf⟩

end Q473Plus.Exact
