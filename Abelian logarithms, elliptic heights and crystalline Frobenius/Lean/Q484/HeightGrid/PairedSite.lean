import Q484.HeightGrid.MatrixSelection
import Q484.Readout.PairedCoordinates
import Q484.Readout.RadixAssembly

namespace Q484.HeightGrid
open Q484.Criterion Q484.Tensor Q484.Readout Q484.Spectral MvPolynomial

variable {F L V N X Y σ : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem siteSumApply {U J : Type*} [Fintype J] (s : Finset U)
    (f : U → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

private theorem realSite (z : ℂ) : ((z + star z).re : ℂ) = z + star z := by
  apply Complex.ext <;> simp

set_option maxHeartbeats 1400000 in
theorem paired_site (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V) (t : ℕ) (lift : V → N → F)
    (model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ)
    (z : σ → ℂ)
    (a : ↥places × N × (F →ₐ[L] ℂ) → MvPolynomial σ ℤ)
    (T : ↥places × N × (F →ₐ[L] ℂ) → X × Y → MvPolynomial σ ℤ)
    (ha : ∀ k, eval₂ (Int.castRingHom ℂ) z (a k) = k.2.2 (lift k.1.val k.2.1))
    (hT : ∀ k j, eval₂ (Int.castRingHom ℂ) z (T k j) =
        model k.1.val k.2.1 k.2.2 j.1 j.2) :
    (∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
      τ (lift v i) • sampleTensorFrob slotCoord t
        (fun l k => pairedCoordinates (model v i) τ (l,k))) =
    traceVector (fun j : (Fin t → X) × (Fin t → Y) =>
      let w := eval₂ (Int.castRingHom ℂ) z (networkPower t a T (fun i => (j.1 i,j.2 i)))
      (w + star w).re) := by
  ext j : 1
  let x := fun i => (j.1 i,j.2 i)
  let w := eval₂Hom (Int.castRingHom ℂ) z (networkPower t a T x)
  change _ = ((w + star w).re : ℂ)
  rw [realSite, siteSumApply, ← Finset.sum_attach places]
  have hw : w = ∑ k : ↥places × N × (F →ₐ[L] ℂ),
      k.2.2 (lift k.1.val k.2.1) * ∏ i, model k.1.val k.2.1 k.2.2 (j.1 i) (j.2 i) := by
    unfold w networkPower
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_prod]
    have ha' : eval₂Hom (Int.castRingHom ℂ) z (a k) = _ := ha k
    rw [ha']
    congr 1
    exact Finset.prod_congr rfl fun i _ => hT k (x i)
  rw [hw]
  simp only [Fintype.sum_prod_type, star_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [siteSumApply]
  apply Finset.sum_congr rfl
  intro i _
  rw [siteSumApply, pairedProlongation_sum imag hi]
  apply Finset.sum_congr rfl
  intro φ _
  change (φ (lift v.val i) * ∏ k, pairedCoordinates (model v.val i)
      (φ.restrictScalars ℚ) (j.1 k,j.2 k)) +
    star (φ (lift v.val i)) * (∏ k, pairedCoordinates (model v.val i)
      (conjEmbedding (φ.restrictScalars ℚ)) (j.1 k,j.2 k)) = _
  simp only [pairedCoordinates_apply imag hi, pairedCoordinates_star imag hi, star_mul, star_prod, mul_comm]

end Q484.HeightGrid
