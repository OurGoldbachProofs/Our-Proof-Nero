import Q484.Signed.KummerTowerRestriction
import Q484.Signed.KummerLayerSurj
import Q484.Signed.KummerCocycles

namespace Q484.Signed

theorem kummerTowerRestriction_add_zero (p : ℕ) {D : Type*} [Group D]
    [TopologicalSpace D] [CompactSpace D] [ContinuousMul D] [T2Space D]
    [TotallyDisconnectedSpace D] (tower : ℕ → Subgroup D)
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
    (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))
    {G E : Type*} [Group G] [TopologicalSpace G] [AddCommGroup E] [DistribMulAction G E]
    [TopologicalSpace E] [DiscreteTopology E] [IsTopologicalAddGroup E]
    (N : Subgroup G) (res : D →* G) (inc : E →+ L)
    (hres : ∀ g : kummerInfinityGroup tower, res g.val ∈ N)
    (hcont : Continuous res) (equiv : ∀ g x, inc (res g • x) = g • inc x) :
    letI := galoisPrimaryAction p E G
    let loc := kummerTowerRestriction p tower L hd N res inc hres
    (∀ a b, a ∈ signedCocycles N (galoisPrimary p E) →
      b ∈ signedCocycles N (galoisPrimary p E) → loc (a + b) = loc a + loc b) ∧
    ∀ m, loc (signedCoboundary N (galoisPrimary p E) m) = 0 := by
  letI := galoisPrimaryAction p E G
  letI := galoisPrimaryAction p L D
  let loc := kummerTowerRestriction p tower L hd N res inc hres
  let r : kummerInfinityGroup tower →* N :=
    { toFun := fun g => ⟨res g.val,hres g⟩
      map_one' := Subtype.ext (map_one res)
      map_mul' := fun g k => Subtype.ext (map_mul res g.val k.val) }
  have cr : Continuous r := (hcont.comp continuous_subtype_val).subtype_mk hres
  let pull : (N → galoisPrimary p E) →+
      (kummerInfinityGroup tower → galoisPrimary p L) :=
    { toFun := fun b g => primaryPlaceMap p inc (b (r g))
      map_zero' := funext fun _ => map_zero _
      map_add' := fun a b => funext fun g => map_add _ (a (r g)) (b (r g)) }
  let q := QuotientAddGroup.mk'
    (signedCoboundary (kummerInfinityGroup tower) (galoisPrimary p L)).range
  have eval (b : N → galoisPrimary p E) (hb : b ∈ signedCocycles N (galoisPrimary p E)) :
      kummerLayerInfinity p tower L hd (loc b) = q (pull b) := by
    have cont : Continuous (pull b) :=
      (show Continuous (primaryPlaceMap p inc) from continuous_of_discreteTopology).comp
        (hb.1.comp cr)
    have coc (g k : kummerInfinityGroup tower) :
        (pull b (g*k)).val = (pull b g).val + g.val • (pull b k).val := by
      change inc (b (r (g*k))).val = inc (b (r g)).val + g.val • inc (b (r k)).val
      rw [map_mul,hb.2]
      change inc ((b (r g)).val + res g.val • (b (r k)).val) = _
      rw [map_add,equiv]
    obtain ⟨x,hx⟩ := kummerLayerSurj_of_continuous p tower L hd hc (pull b) cont coc
    change kummerLayerInfinity p tower L hd
      (Function.invFun (kummerLayerInfinity p tower L hd) (q (pull b))) = q (pull b)
    change kummerLayerInfinity p tower L hd x = q (pull b) at hx
    rw [← hx,Function.leftInverse_invFun (kummerLayerInfinity_injective p tower L hd hc)]
  constructor
  · intro a b ha hb
    apply kummerLayerInfinity_injective p tower L hd hc
    change kummerLayerInfinity p tower L hd (loc (a + b)) =
      kummerLayerInfinity p tower L hd (loc a + loc b)
    rw [eval _ ((signedCocycles N (galoisPrimary p E)).add_mem ha hb),
      map_add (kummerLayerInfinity p tower L hd),eval a ha,eval b hb,map_add pull,map_add q]
  · intro m
    have zero : q (pull (signedCoboundary N (galoisPrimary p E) m)) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨primaryPlaceMap p inc m, ?_⟩
      funext g
      apply Subtype.ext
      change g.val • inc m.val - inc m.val = inc (res g.val • m.val - m.val)
      rw [map_sub,equiv]
    change Function.invFun (kummerLayerInfinity p tower L hd)
      (q (pull (signedCoboundary N (galoisPrimary p E) m))) = 0
    rw [zero,← map_zero (kummerLayerInfinity p tower L hd)]
    exact Function.leftInverse_invFun (kummerLayerInfinity_injective p tower L hd hc) _

end Q484.Signed
