import Q484.QuantFull.GridCorrected

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Quant Q484.Tensor MvPolynomial

variable {ι K B F Kv : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    [Field B] [CharZero B] [Field F] [Algebra B F] [NormedField Kv]
    {r u d : ℕ} {E : ℝ} {z : ι → K}

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_lift (B : Type) [Field B] [CharZero B] [Algebra B F]
    (embed : F →+* Kv) (point : ι → Kv) (lift : Kv →+* K)
    (hp : ∀ i, lift (point i) = z i) (f : MvPolynomial ι ℚ) :
    lift (eval₂Hom embed point (MvPolynomial.map (algebraMap B F)
      (MvPolynomial.map (algebraMap ℚ B) f))) = aeval z f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : lift.comp (embed.comp ((algebraMap B F).comp (algebraMap ℚ B))) =
        algebraMap ℚ K := Subsingleton.elim _ _
    simp only [map_C, eval₂Hom_C, aeval_C]
    exact DFunLike.congr_fun h c
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,eval₂Hom_X',aeval_X,hf,hp]

omit [Fintype ι] [CharZero K] in
private theorem direction_lift (embed : F →+* Kv) (lift : Kv →+* K) (i : Letter ι) :
    lift (embed (jetDirection ι F i)) = jetDirection ι K i := by
  rcases i with (_ | i | ij)
  · change lift (embed 1) = 1
    simp
  · change lift (embed 0) = 0
    simp
  · change lift (embed ((1 : Matrix ι ι F) ij.1 ij.2)) = (1 : Matrix ι ι K) ij.1 ij.2
    by_cases h : ij.1 = ij.2 <;> simp [Matrix.one_apply,h]

theorem modelGridJet (B : Type) [Field B] [CharZero B] [Algebra B F]
    (x : QuantitativeInput r u E z) (n : ℕ) (e : Fin d ≃ Letter ι)
    (embed : F →+* Kv) (point : ι → Kv) (lift : Kv →+* K)
    (isom : ∀ y, ‖lift y‖ = ‖y‖) (hp : ∀ i, lift (point i) = z i)
    {δ : ℝ}
    (pair : ∀ w : Fin (Fintype.card ι * r) → Letter ι,
      localPair 1 δ (pureCoordinates _ (jetDirection ι K) w)
        (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
          (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) :
    let k := Fintype.card ι * r
    let h₀ := fun j => pureCoordinates k (jetDirection ι F) (wordEquiv k e j)
    let w := fun j => MvPolynomial.map (algebraMap B F) (gridJets B x n e j)
    (∀ i, ‖embed (h₀ i)‖ ≤ 1) ∧
    (∀ i, ‖eval₂Hom embed point (w i)‖ ≤ 1) ∧
    (∀ i, ‖embed (h₀ i) - eval₂Hom embed point (w i)‖ ≤ δ) := by
  intro k h₀ w
  have h (i : Fin k → Fin d) : localPair 1 δ (embed (h₀ i)) (eval₂Hom embed point (w i)) := by
    have ht : lift (embed (h₀ i)) = pureCoordinates k (jetDirection ι K) (wordEquiv k e i) := by
      simp only [h₀, pureCoordinates, map_prod, direction_lift]
    unfold localPair
    rw [← isom (embed _), ← isom (eval₂Hom _ _ _), ← isom (_ - _), map_sub, ht]
    unfold w gridJets
    rw [eval_lift B embed point lift hp]
    exact pair (wordEquiv k e i)
  exact ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩

end Q484.QuantTheta
