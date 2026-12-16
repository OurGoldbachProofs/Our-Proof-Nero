import Q484.Mixed.CharacterLayer
import Q484.Mixed.LayerProduct
import Q484.Mixed.ReceivingLevel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open MvPolynomial Q484.Geometry Q484.Readout NormedSpace

variable {K F L I T : Type} [Field K] [Field F] [Algebra K F] [NontriviallyNormedField L]
  [Algebra K L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L] [Fintype I] [Fintype T]
  {A : AbelianVariety K} (E : VectorExtension A) {N p : ℕ}

set_option maxHeartbeats 1500000 in
theorem receiving_layer (σ : F →ₐ[K] L) (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (w : T → L)
    (hw : ∀ i, ‖w i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (x : I ⊕ T → ZMod N) (z : vectorPoints E T L)
    (hz : ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i))
    (P : ℕ → MvPolynomial (I ⊕ T) F) (extra : ℕ) (B : ℝ) (b : L)
    (hdeg : ∀ h, (P h).totalDegree ≤ h + extra)
    (hs : HasSum (fun h => eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom (P h))) b)
    (hb : ∀ h, ‖eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom (P h))‖ ≤ B * (1/2 : ℝ)^h) :
    let φ := (eval (Sum.elim v w)).comp (MvPolynomial.map σ.toRingHom)
    let Q := layerProduct P (characterLayer I j N (label x).2.toMul a)
    (∀ h, (Q h).totalDegree ≤ h + extra) ∧
    HasSum (fun h => φ (Q h))
      (b * ∏ i, ((j • z + receivingVector E T σ (label x)).2.toMul i : L) ^ a i) ∧
    ∀ h, ‖φ (Q h)‖ ≤ B * (1/2 : ℝ)^h := by
  intro φ Q
  have hζ (i : T) : ((label x).2.toMul i : F) ^ N = 1 := by
    have ht : (label x).2.toMul ^ N = 1 :=
      congrArg (fun y : vectorPoints E T F => y.2.toMul) (kummer_label_torsion label x)
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg (fun u : Fˣ => (u : F)) (congrFun ht i)
  obtain ⟨hs',hb'⟩ := characterLayer_series σ.toRingHom hp hsmall hr hr1 hrp v w hw a hN j
    (label x).2.toMul hζ
  have hv (i : T) : ((j • z + receivingVector E T σ (label x)).2.toMul i : L) =
      exp (((j : L) / (N : L)) * w i) * σ.toRingHom ((label x).2.toMul i : F) := by
    rw [← hz]
    rfl
  obtain ⟨sum,bd⟩ := layerProduct_hasSum φ P (characterLayer I j N (label x).2.toMul a)
    (B := 1) hs hs' hb (fun h => by rw [one_mul]; exact hb' h)
  refine ⟨layerProduct_degree _ _ extra hdeg (characterLayer_degree _ _ _ _),?_,?_⟩
  · simp only [hv]
    exact sum
  · simpa only [mul_one] using bd

end Q484.Mixed
