import Q484.Curve.PointNorms
import Q484.Curve.KummerNatural
import Q484.Curve.KummerRank

namespace Q484.Curve
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

theorem normFiveEmbeddings (ι : DescentField →+* F) (σ : F →+* F)
    (hinj : Function.Injective (fun i : Fin 5 => σ^[i.val] (ι descentTheta)))
    (x : DescentField) :
    ι x * σ (ι x) * σ (σ (ι x)) * σ (σ (σ (ι x))) * σ (σ (σ (σ (ι x)))) =
      algebraMap ℚ F (Algebra.norm ℚ x) := by
  classical
  let e := algebraMap F (AlgebraicClosure F)
  let f : Fin 5 → (DescentField →ₐ[ℚ] AlgebraicClosure F) := fun i =>
    (e.comp ((σ ^ i.val).comp ι)).toRatAlgHom
  have hf : Function.Injective f := by
    intro i j h
    apply hinj
    apply e.injective
    exact DFunLike.congr_fun h descentTheta
  have hc : Fintype.card (Fin 5) = Fintype.card (DescentField →ₐ[ℚ] AlgebraicClosure F) := by
    rw [Fintype.card_fin, AlgHom.card, descentFieldDegree]
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
  have hprod := Fintype.prod_equiv E (fun i => f i x)
    (fun g : DescentField →ₐ[ℚ] AlgebraicClosure F => g x) (fun _ => rfl)
  rw [← Algebra.norm_eq_prod_embeddings ℚ (AlgebraicClosure F) x] at hprod
  apply e.injective
  simp only [map_mul, show e (algebraMap ℚ F (Algebra.norm ℚ x)) =
    algebraMap ℚ (AlgebraicClosure F) (Algebra.norm ℚ x) by simp [e]]
  rw [← hprod, Fin.prod_univ_five]
  simp only [mul_assoc]
  rfl

theorem classNormFive (ι : DescentField →+* F) (σ : F →+* F)
    (hinj : Function.Injective (fun i : Fin 5 => σ^[i.val] (ι descentTheta)))
    (u : UnitClasses DescentField) :
    normFive (unitClassMap σ) (unitClassMap ι u) =
      unitClassMap (algebraMap ℚ F) (classNorm u) := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective u
  let a := Units.map ι.toMonoidHom v.toMul
  let s := Units.map σ.toMonoidHom
  have eq : a * s a * s (s a) * s (s (s a)) * s (s (s (s a))) =
      Units.map (algebraMap ℚ F).toMonoidHom
        (Units.map (Algebra.norm ℚ : DescentField →* ℚ) v.toMul) :=
    Units.ext (normFiveEmbeddings ι σ hinj v.toMul)
  exact congrArg (fun z : Fˣ => (unitProjection F z).toAdd) eq

end
end Q484.Curve
