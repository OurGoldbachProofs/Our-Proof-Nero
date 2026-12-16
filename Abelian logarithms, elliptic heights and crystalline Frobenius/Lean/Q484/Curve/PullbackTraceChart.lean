import Q484.Curve.TraceCharts
import Q484.Rank.PowerBaseObject
import Q484.Geometry.Adapted

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ

section
variable {K : Type} [Field K] (X Y : Over (Spec (.of K)))
    (a : fieldSource K ⟶ X) (b : fieldSource K ⟶ Y)
    (q : Y ⟶ X) (hq : b ≫ q = a)

theorem traceProjectionEval (v : lieSpace Y b) (r : Lie.localRing X a) :
    Lie.eval X a (TraceTangent.tangentProjection X Y a b q hq v) r =
      Lie.eval Y b v (localPull (X := X) (Y := Y) (e := a) (d := b)
        q.left (TraceTangent.tangentProjection_origin X Y a b q hq) r) := by
  have h := (TraceTangent.projected_exists X Y a b q hq v).choose_spec.trans
    (tangentPoint_proj (X := X) (Y := Y) (e := a) (d := b)
      q.left (TraceTangent.tangentProjection_origin X Y a b q hq) v)
  have he := Spec.map_injective
    ((cancel_mono (X.left.fromSpecStalk (pointSupport X a))).mp h)
  exact congrArg (fun f : Lie.localRing X a ⟶ CommRingCat.of (DualNumber K) =>
    (f r).snd) he

end

variable (E A : AbelianVariety ℚ)


variable (π : Fin 4 → ((powerBaseObject A).variety ⟶ (powerBaseObject E).variety)) [∀ i, IsMonHom (π i)]
    (C : (powerBaseObject E).parameters (Fin 1))

private theorem traceProjectionOrigin (i : Fin 4) : (powerBaseObject A).origin ≫ π i = (powerBaseObject E).origin :=
  MonObj.one_comp (X := fieldSource Ω) (π i)

def tracePullbackOpen : (powerBaseObject A).variety.left.Opens :=
  ⟨⋂ i, (((π i).left ⁻¹ᵁ C.U) : Set (powerBaseObject A).variety.left),
    isOpen_iInter_of_finite (fun i => ((π i).left ⁻¹ᵁ C.U).isOpen)⟩

theorem tracePullbackOpen_le (i : Fin 4) :
    tracePullbackOpen E A π C ≤ (π i).left ⁻¹ᵁ C.U :=
  fun _ hx => Set.mem_iInter.mp hx i

def tracePullbackChart : (powerBaseObject A).parameters (Fin 4) where
  U := tracePullbackOpen E A π C
  he := by
    apply Set.mem_iInter.mpr
    intro i
    change pointSupport (powerBaseObject E).variety ((powerBaseObject A).origin ≫ π i) ∈ C.U
    rw [traceProjectionOrigin]
    exact C.he
  coord i := (π i).left.appLE C.U (tracePullbackOpen E A π C)
    (tracePullbackOpen_le E A π C i) (C.coord 0)

theorem tracePullbackMem (x : (powerBaseObject A).points)
    (hx : pointSupport (powerBaseObject A).variety x.toMul ∈ (tracePullbackChart E A π C).U) (j : Fin 4) :
    pointSupport (powerBaseObject E).variety (x.toMul ≫ π j) ∈ C.U :=
  tracePullbackOpen_le E A π C j hx

theorem tracePullbackEval (x : (powerBaseObject A).points)
    (hx : pointSupport (powerBaseObject A).variety x.toMul ∈ (tracePullbackChart E A π C).U) (j : Fin 4) :
    (tracePullbackChart E A π C).evalK x.toMul hx j =
      C.evalK (x.toMul ≫ π j) (tracePullbackMem E A π C x hx j) 0 :=
  sectionValue_pullLE (π j).left C.U (tracePullbackOpen E A π C)
    (tracePullbackOpen_le E A π C j) (C.coord 0) x.toMul.left hx

theorem tracePullbackGerm (j : Fin 4) :
    (tracePullbackChart E A π C).germ j =
      localPull (X := (powerBaseObject E).variety) (Y := (powerBaseObject A).variety) (e := (powerBaseObject E).origin) (d := (powerBaseObject A).origin)
        (π j).left (TraceTangent.tangentProjection_origin _ _ _ _ (π j)
          (traceProjectionOrigin E A π j)) (C.germ 0) := by
  rw [localPull_germ C]
  exact (powerBaseObject A).variety.left.presheaf.germ_res_apply
    (homOfLE (tracePullbackOpen_le E A π C j)) (pointSupport (powerBaseObject A).variety (powerBaseObject A).origin)
    (tracePullbackChart E A π C).he ((π j).left.app C.U (C.coord 0))

set_option maxHeartbeats 1600000 in
theorem tracePullbackGood
    (hπ : IsLimit (Fan.mk (f := fun _ : Fin 4 => (powerBaseObject E).variety) (powerBaseObject A).variety π))
    (good : (powerBaseObject E).goodParameters C) : (powerBaseObject A).goodParameters (tracePullbackChart E A π C) := by
  constructor
  · intro j
    have hz (y : fieldSource Ω ⟶ (powerBaseObject E).variety) (hy : y = (powerBaseObject E).origin)
        (hm : pointSupport (powerBaseObject E).variety y ∈ C.U) : C.evalK y hm 0 = 0 := by
      subst y
      exact good.1 0
    exact (tracePullbackEval E A π C 0 (tracePullbackChart E A π C).he j).trans
      (hz _ (traceProjectionOrigin E A π j) _)
  · let d := fun i => TraceTangent.tangentProjection _ _ _ _ (π i)
      (traceProjectionOrigin E A π i)
    have bij := TraceTangent.liePower_bijective _ _ _ _ π (traceProjectionOrigin E A π) hπ d
      (fun i v => (TraceTangent.projected_exists _ _ _ _ (π i)
        (traceProjectionOrigin E A π i) v).choose_spec)
    have ht (v : lieSpace (powerBaseObject A).variety (powerBaseObject A).origin) (j : Fin 4) :
        Lie.eval (powerBaseObject A).variety (powerBaseObject A).origin v ((tracePullbackChart E A π C).germ j) =
        Lie.eval (powerBaseObject E).variety (powerBaseObject E).origin (d j v) (C.germ 0) := by
      rw [tracePullbackGerm]
      exact (traceProjectionEval _ _ _ _ (π j) (traceProjectionOrigin E A π j) v _).symm
    constructor
    · intro v w he
      apply bij.1
      funext j
      apply good.2.1
      funext i
      fin_cases i
      exact (ht v j).symm.trans ((congrFun he j).trans (ht w j))
    · intro y
      choose u hu using fun j : Fin 4 => good.2.2 (fun _ => y j)
      obtain ⟨v,hv⟩ := bij.2 u
      refine ⟨v,funext fun j => ?_⟩
      have hd : d j v = u j := congrFun hv j
      apply (ht v j).trans
      rw [hd]
      exact congrFun (hu j) 0

end
end Q484.Curve


