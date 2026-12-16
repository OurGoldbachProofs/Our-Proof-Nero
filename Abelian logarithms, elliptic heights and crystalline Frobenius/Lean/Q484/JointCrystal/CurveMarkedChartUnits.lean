import Q484.JointCrystal.CurveMarkUnits
import Q484.JointCrystal.CurveMixedChart

open NumberField
namespace Q484.JointCrystal

theorem curve_marked_chart_units {K L J X Y Z : Type}
    [Field K] [NumberField K] [Field L] [Algebra K L] [Finite J]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (base : X →+ Z) (incK : Additive Kˣ →+ X)
    (exactK : base.ker ≤ incK.range)
    (incL : Additive Lˣ →+ Y) (ext : X →+ Y)
    (natInc : ∀ t, ext (incK t) = incL (curveUnitsHom (algebraMap K L) t))
    (m : X) (lift : J → X) (proj : ∀ j, base (lift j) = base m) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (M : IntermediateField K L) [NumberField M]
          (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
          ∀ j : J, ∃ t : Additive (Localization.AtPrime w)ˣ,
            ext m = ext (lift j) + incL (curveUnitsHom
              ((algebraMap M L).comp (curveFrameInclusion w).toRingHom) t) := by
  have h : ∀ j, ∃ t, incK t = m - lift j := by
    intro j
    apply exactK
    rw [AddMonoidHom.mem_ker,map_sub,proj,sub_self]
  choose t ht using h
  obtain ⟨S,hS,units⟩ := curve_mark_units (fun j => (t j).toMul)
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq M nM w hw hwv j
  obtain ⟨u,hu⟩ := units q hq hn v hv hvq M w j
  refine ⟨Additive.ofMul u,?_⟩
  have e : curveUnitsHom (algebraMap K L) (t j) =
      curveUnitsHom ((algebraMap M L).comp (curveFrameInclusion w).toRingHom)
        (Additive.ofMul u) := by
    apply Additive.toMul.injective
    apply Units.ext
    change algebraMap K L ((t j).toMul : K) = algebraMap M L (curveFrameInclusion w u)
    rw [← hu,IsScalarTower.algebraMap_apply K M L]
  rw [← e,← natInc,ht,map_sub,add_comm,sub_add_cancel]

end Q484.JointCrystal
