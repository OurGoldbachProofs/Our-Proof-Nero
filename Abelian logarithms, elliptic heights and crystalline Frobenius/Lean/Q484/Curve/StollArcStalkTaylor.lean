import Q484.Curve.StollArcTaylor
import Q484.Curve.ArcFieldContinuous
import Q484.Main.EvalNonzero
import Q484.Local.AnalyticPull

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Filter Topology
attribute [local instance] sectionAlgebra Lie.localAlgebra fieldPointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {k K : Type} [Field k] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K]

private theorem stollArcEvalCongr {Y : Scheme.{0}} (V : Y.Opens) (s : Γ(Y,V))
    {w w' : Spec (.of K) ⟶ Y} (h : w = w')
    (hw : w (⊥ : PrimeSpectrum K) ∈ V) (hw' : w' (⊥ : PrimeSpectrum K) ∈ V) :
    sectionValue V s w hw = sectionValue V s w' hw' := by subst w'; rfl

theorem stollArcStalkTaylor (C : Over (Spec (.of k))) [IsIntegral C.left]
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (U : C.left.Opens) (hU : IsAffineOpen U) (hx : pointSupport C x ∈ U)
    (y : K → (Over.mk (fieldSpecMap k K) ⟶ C))
    (hy : ∀ z, (y z).left (⊥ : PrimeSpectrum K) ∈ U)
    (h0 : y 0 = fieldPointArrow k K ≫ x)
    (analytic : ∀ a, AnalyticAt K (fun z => sectionValue U a (y z).left (hy z)) 0)
    (t : Γ(C.left,U)) (ht : (fun z => sectionValue U t (y z).left (hy z)) =ᶠ[𝓝 0] fun z => z)
    (π : stollStalk C x) (irr : Irreducible π)
    (expand : stollStalk C x →ₐ[k] PowerSeries k) (param : expand π = PowerSeries.X)
    (htπ : C.left.presheaf.germ U (pointSupport C x) hx t = π)
    (u : stollStalk C x) :
    ∃ (V : C.left.Opens) (hxV : pointSupport C x ∈ V) (r : Γ(C.left,V)) (g : K → K),
      C.left.presheaf.germ V (pointSupport C x) hxV r = u ∧ AnalyticAt K g 0 ∧
      (∀ᶠ z in 𝓝 0, ∃ hV : (y z).left (⊥ : PrimeSpectrum K) ∈ V,
        g z = sectionValue V r (y z).left hV) ∧
      ∀ n, localIntegralTaylor g n = algebraMap k K (PowerSeries.coeff n (expand u)) := by
  classical
  obtain ⟨W,hw,s,hs⟩ := C.left.presheaf.exists_germ_eq (x := pointSupport C x) u
  have both : pointSupport C x ∈ U ⊓ W := ⟨hx,hw⟩
  obtain ⟨_,⟨V : C.left.Opens,hV,rfl⟩,hv,sub⟩ :=
    C.left.isBasis_affineOpens.exists_subset_of_mem_open both (U ⊓ W : C.left.Opens).isOpen
  have hVU : V ≤ U := le_trans (show V ≤ U ⊓ W from sub) inf_le_left
  have hVW : V ≤ W := le_trans (show V ≤ U ⊓ W from sub) inf_le_right
  let r := C.left.presheaf.map (homOfLE hVW).op s
  let t' := C.left.presheaf.map (homOfLE hVU).op t
  have hr : C.left.presheaf.germ V (pointSupport C x) hv r = u :=
    (C.left.presheaf.germ_res_apply (homOfLE hVW) _ hv s).trans hs
  have ht' : C.left.presheaf.germ V (pointSupport C x) hv t' = π :=
    (C.left.presheaf.germ_res_apply (homOfLE hVU) _ hv t).trans htπ
  have hz : (y 0).left (⊥ : PrimeSpectrum K) ∈ V := by
    rw [h0]
    change x.left (fieldSpecMap k K (⊥ : PrimeSpectrum K)) ∈ V
    rw [Subsingleton.elim (fieldSpecMap k K (⊥ : PrimeSpectrum K)) (⊥ : PrimeSpectrum k)]
    exact hv
  have near : ∀ᶠ z in 𝓝 0, (y z).left (⊥ : PrimeSpectrum K) ∈ V :=
    (arc_field_continuous U hU y hy analytic).eventually
      ((fieldPoint_domain_open (A := C) (L := K) V).mem_nhds hz)
  let w := fun z => if (y z).left (⊥ : PrimeSpectrum K) ∈ V then y z else y 0
  have hwV (z : K) : (w z).left (⊥ : PrimeSpectrum K) ∈ V := by
    unfold w
    split
    · assumption
    · exact hz
  have hw0 : w 0 = fieldPointArrow k K ≫ x := (ite_eq_left hz).trans h0
  have ew : w =ᶠ[𝓝 0] y := near.mono fun z h => ite_eq_left h
  let ev := fun z => (ambientEval U (w z) (hVU (hwV z))).toRingHom
  have e (z : K) : Spec.map (CommRingCat.ofHom (ev z)) ≫ hU.fromSpec = (w z).left :=
    ambientEval_fromSpec U (w z) (hVU (hwV z)) hU
  have ha (a) : AnalyticAt K (fun z => ev z a) 0 := by
    apply (analytic a).congr
    filter_upwards [ew] with z he
    exact stollArcEvalCongr U a (congrArg (fun a : Over.mk (fieldSpecMap k K) ⟶ C => a.left) he.symm)
      (hy z) (hVU (hwV z))
  have hav (a) : AnalyticAt K (fun z => sectionValue V a (w z).left (hwV z)) 0 := by
    refine analyticPull hU.fromSpec V a ev ha (by rw [e]; exact hwV 0) _ ?_
    intro z h
    exact stollArcEvalCongr V a (e z).symm (hwV z) h
  have htv : (fun z => sectionValue V t' (w z).left (hwV z)) =ᶠ[𝓝 0] fun z => z := by
    filter_upwards [ew,ht] with z he h
    unfold t'
    rw [Q484.Main.eval_restrict]
    exact (stollArcEvalCongr U t (congrArg (fun a : Over.mk (fieldSpecMap k K) ⟶ C => a.left) he)
      (hVU (hwV z)) (hy z)).trans h
  refine ⟨V,hv,r,_,hr,hav r,?_,?_⟩
  · filter_upwards [near,ew] with z hm he
    exact ⟨hm,stollArcEvalCongr V r (congrArg (fun a : Over.mk (fieldSpecMap k K) ⟶ C => a.left) he)
      (hwV z) hm⟩
  · intro n
    rw [← hr]
    exact stollArcTaylor C x V hV hv w hwV hw0 hav t' htv π irr expand param ht' r n

end Q484.Curve
