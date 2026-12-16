import Q473Plus.Exact.QuotientCyclic
import Q473Plus.PrimaryTower
import Q473Plus.DivisionLayers

noncomputable section
namespace Q473Plus.Exact
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {p : ℕ} [hp : Fact p.Prime] {N : Type*} [Fintype N] [DecidableEq N]

/-- For each finite primary layer, any Smith basis for the integral
coinvariants gives the complete list of cyclic factors, including ones. -/
def primaryInvariantFactors (E : LayerCoordinates p N A.Points)
    (h : ℕ) [Finite (PrimaryTower A p h)]
    (b : Module.Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ)
    (hs : integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h =
      Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i)) :
    PrimaryTower A p h ≃+ (∀ i, ZMod (p ^ e i)) := by
  classical
  let n := (primaryExponent A p h).choose
  have hn : 0 < n := (primaryExponent A p h).choose_spec.1
  have hb : ∀ x : PrimaryTower A p h, (p^n) • x.val.val.val = 0 :=
    (primaryExponent A p h).choose_spec.2
  let m := max n (Finset.univ.sup e)
  have hm : n ≤ m := le_max_left _ _
  have bound (x : PrimaryTower A p h) : (p^m) • x.val.val.val = 0 := by
    obtain ⟨k,hk⟩ := pow_dvd_pow p hm
    rw [hk, mul_smul, smul_comm, hb, smul_zero]
  refine (primaryDivision A p h m bound).trans ?_
  rw [divisionLayers_eq A hp.out]
  exact pointInvariantFactors (Gal K) E m (hn.trans_le hm) h b e
    (fun i => (Finset.le_sup (f := e) (Finset.mem_univ i)).trans (le_max_right _ _)) hs

end Q473Plus.Exact
