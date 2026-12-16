import Q484.JointCrystal.CurvePureReduce
import Q484.Height.ColumnGalois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout
noncomputable section

variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K L] [Algebra K M]
  [Algebra M L] [IsScalarTower K M L] [Normal K M] [DecidableEq L] [Algebra L ℂ]

structure CurveBetti (W : WeierstrassCurve.Affine K) (L : Type) [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] where
  exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)
  Λ : ℤ × ℤ →+ ℂ
  hexp : Function.Surjective exp
  hinj : Function.Injective Λ
  exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v
  ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2

variable {W : WeierstrassCurve.Affine K}

def CurveBetti.basis (d : CurveBetti W L) (n : ℕ) (hn : n ≠ 0) :=
  algebraicBettiBasis W L d.exp d.Λ d.hexp d.hinj d.exactness n hn (d.ha n hn)

theorem CurveBetti.compatible (d : CurveBetti W L) {N p : ℕ}
    (hn : N ≠ 0) (hp : p ≠ 0) (h : p ∣ N) :
    pureCompatible h (d.basis N hn) (d.basis p hp) := by
  intro x
  let z := (d.basis N hn).symm x
  let y : killedBy p (Point (W.baseChange L)) := ⟨(N/p) • z.val, by
    change p • ((N/p) • z.val) = 0
    rw [← mul_smul, Nat.mul_div_cancel' h]
    exact z.property⟩
  have hy : d.basis p hp y =
      (ZMod.castHom h (ZMod p) (d.basis N hn z).1,ZMod.castHom h (ZMod p) (d.basis N hn z).2) :=
    algebraicBettiBasis_reduce W L d.exp d.Λ d.hexp d.hinj d.exactness N hn (d.ha _ hn)
      p hp (d.ha _ hp) h z y rfl
  unfold z at hy
  rw [AddEquiv.apply_symm_apply] at hy
  rw [← hy, AddEquiv.symm_apply_apply]

theorem curveTowerBasis (M : Type) [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M]
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (N : ℕ) (hn : N ≠ 0) (d : CurveBetti W L)
    (onto : Function.Surjective (torsionProjection N (towerPoints K M L B)))
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y) :
    letI := weierstrassAction W L
    ∃ β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N,
      (∀ z, β z = d.basis N hn (torsionProjection N (b.toAddMonoidHom.comp (towerPoints K M L B)) z)) ∧
      ∀ (g : L ≃ₐ[K] L) X, pureBlock N β (g.restrictNormal M) X =
        pureBlock N (d.basis N hn) g X := by
  letI := weierstrassAction W L
  let j := b.toAddMonoidHom.comp (towerPoints K M L B)
  have hj : Function.Injective j := b.injective.comp (towerPoints_injective K M L B)
  have onto' : Function.Surjective (torsionProjection N j) := by
    intro z
    obtain ⟨w,hw⟩ := onto ⟨b.symm z.val,by
      change N • b.symm z.val = 0
      rw [← map_nsmul,show N • z.val = 0 from z.property,map_zero]⟩
    refine ⟨w,Subtype.ext ?_⟩
    change b (towerPoints K M L B w.val) = z.val
    exact (congrArg b (congrArg Subtype.val hw)).trans (b.apply_symm_apply _)
  let t := AddEquiv.ofBijective (torsionProjection N j)
    ⟨fun _ _ eq => Subtype.ext (hj (congrArg Subtype.val eq)),onto'⟩
  let β := t.trans (d.basis N hn)
  refine ⟨β,fun _ => rfl,?_⟩
  intro g X
  have eq (v : ZMod N × ZMod N) :
      Q484.Height.pureColumn N β (g.restrictNormal M) v =
        Q484.Height.pureColumn N (d.basis N hn) g v := by
    change d.basis N hn (t (torsionTranslate N (g.restrictNormal M) (β.symm v))) =
      d.basis N hn (torsionTranslate N g ((d.basis N hn).symm v))
    apply congrArg (d.basis N hn)
    have he : t (β.symm v) = (d.basis N hn).symm v :=
      t.apply_symm_apply _
    rw [← he]
    apply Subtype.ext
    exact (congrArg b (towerPoints_commutes K M L B g (β.symm v).val)).trans (hb g _)
  ext i a
  simp only [pureBlock, eq]

end
end Q484.JointCrystal
