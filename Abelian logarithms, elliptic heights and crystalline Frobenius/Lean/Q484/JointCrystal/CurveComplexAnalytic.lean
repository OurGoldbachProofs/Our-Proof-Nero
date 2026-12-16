import Q484.JointCrystal.CurveComplexTower
import Q484.JointCrystal.CurveComplexFiber

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
  (b : A.pointsOver L ≃+ Point (W.baseChange L))
  (c : A.pointsOver ℂ ≃+ Point ((W.baseChange L).baseChange ℂ))
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)

include hexp hinj exactness in
theorem curveComplexAnalyticDescends (m : ℕ) (hm : m ≠ 0)
    (z : Point ((W.baseChange L).baseChange ℂ)) (p : Point (W.baseChange L))
    (hz : m • z = curveComplexMap W A b c p) :
    ∃ q, curveComplexMap W A b c q = z := by
  have hc := complexTorsion_card_of_basis m (periodBasis exp Λ hexp hinj exactness m hm) hm
  have : Finite (killedBy m (Point ((W.baseChange L).baseChange ℂ))) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hm)
  let translate (x : {x : A.pointsOver L // m • x = b.symm p}) :
      killedBy m (Point ((W.baseChange L).baseChange ℂ)) :=
    ⟨c (towerPoints K L ℂ A.variety x.val) - z, by
      change (nsmulAddMonoidHom m) (c (towerPoints K L ℂ A.variety x.val) - z) = 0
      rw [map_sub, sub_eq_zero]
      change m • c (towerPoints K L ℂ A.variety x.val) = m • z
      rw [← map_nsmul, ← map_nsmul, x.property]
      exact hz.symm⟩
  have hf : Finite {x : A.pointsOver L // m • x = b.symm p} := by
    apply Finite.of_injective translate
    intro x y h
    apply Subtype.ext
    apply towerPoints_injective K L ℂ A.variety
    apply c.injective
    have he : c (towerPoints K L ℂ A.variety x.val) - z =
      c (towerPoints K L ℂ A.variety y.val) - z := congrArg Subtype.val h
    rw [sub_eq_add_neg, sub_eq_add_neg] at he
    exact add_right_cancel he
  change m • z = c (towerPoints K L ℂ A.variety (b.symm p)) at hz
  obtain ⟨t, ht⟩ := curveComplexFiniteDivision A (c.symm z) (b.symm p)
    (m := m) (by rw [← map_nsmul, hz, c.symm_apply_apply]) hf
  refine ⟨b t, ?_⟩
  change c (towerPoints K L ℂ A.variety (b.symm (b t))) = z
  rw [b.symm_apply_apply, ht, c.apply_symm_apply]

def curveAnalyticBetti (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
    (b : A.pointsOver L ≃+ Point (W.baseChange L))
    (c : A.pointsOver ℂ ≃+ Point ((W.baseChange L).baseChange ℂ))
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) : CurveBetti W L where
  exp := exp
  Λ := Λ
  hexp := hexp
  hinj := hinj
  exactness := exactness
  ha m hm := by
    have h := curveComplexTorsion _ (curveComplexMap_injective W A b c) m
      (curveComplexAnalyticDescends W A b c exp Λ hexp hinj exactness m hm)
    exact (Nat.card_congr (Equiv.ofBijective _ h)).trans
      (complexTorsion_card_of_basis m (periodBasis exp Λ hexp hinj exactness m hm) hm)

include b c hexp hinj exactness in
theorem curveAnalyticTower {I : Type} [DecidableEq K] (P : I → W.Point) :
    ∃ tower : Nat.Primes → ℕ → I → Point (W.baseChange L),
      (∀ l i, l.val • tower l 0 i = weierstrassBasePoint W L (P i)) ∧
      (∀ l n i, l.val • tower l (n+1) i = tower l n i) ∧
      (∀ m : ℕ, 0 < m → Function.Surjective (fun a : Point (W.baseChange L) => m • a)) := by
  have h := curveComplexAnalyticDescends W A b c exp Λ hexp hinj exactness
  obtain ⟨tower, start, step⟩ := curveComplexLifts _ (curveComplexMap_injective W A b c)
    h exp hexp (fun i => weierstrassBasePoint W L (P i))
  exact ⟨tower, start, step, fun m hm =>
    curveComplexDivision _ (curveComplexMap_injective W A b c) m (h m hm.ne') hm.ne' exp hexp⟩

end
end Q484.JointCrystal



