import Q484.Signed.KummerLayerInjective
import Q484.Signed.KummerLocalRestriction

namespace Q484.Signed
noncomputable section

variable (p : ℕ) {D : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]
  (tower : ℕ → Subgroup D) (L : Type*) [AddCommGroup L] [DistribMulAction D L]
  [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
  (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))

def kummerLayerClass (c : kummerInfinityGroup tower → galoisPrimary p L) :
    DirectLimit (kummerLayer p tower L) (kummerLayerUp p tower L hd) :=
  Function.invFun (kummerLayerInfinity p tower L hd) (QuotientAddGroup.mk c)

include hc in
theorem kummerLayerClass_repr (n : ℕ) (c : D → L)
    (h : (fun g : tower n => c g.val) ∈ kummerLayerZ p tower L n)
    (d : kummerInfinityGroup tower → ↥(galoisPrimary p L))
    (he : ∀ g, (d g).val = c g.val) :
    kummerLayerClass p tower L hd d =
      tateInc (kummerLayerUp p tower L hd) n (kummerLayerRepr p tower L n c) := by
  unfold kummerLayerClass
  rw [← kummerLayerInfinity_repr p tower L hd n c h d he]
  exact Function.leftInverse_invFun (kummerLayerInfinity_injective p tower L hd hc) _

variable {G E : Type*} [Group G] [AddCommGroup E] (N : Subgroup G)
  (res : D →* G) (inc : E →+ L)
  (hres : ∀ g : kummerInfinityGroup tower, res g.val ∈ N)

def kummerTowerRestriction (b : N → galoisPrimary p E) :
    DirectLimit (kummerLayer p tower L) (kummerLayerUp p tower L hd) :=
  kummerLayerClass p tower L hd
    (fun g => primaryPlaceMap p inc (b ⟨res g.val,hres g⟩))

include hc in
theorem kummerTowerRestriction_on_division (c : G → galoisPrimary p E)
    (y : L) (eqn : ∀ g : D, inc (c (res g)).val = g • y - y)
    (n : ℕ) (kill : ∀ g : D, p^n • inc (c (res g)).val = 0) :
    kummerTowerRestriction p tower L hd N res inc hres (fun g => c g.val) =
      tateInc (kummerLayerUp p tower L hd) n
        (kummerLayerRepr p tower L n (fun g => inc (c (res g)).val)) := by
  let v := fun g : D => inc (c (res g)).val
  have cont : Continuous v := by
    rw [show v = fun g : D => g • y - y from funext eqn]
    exact (continuous_id.smul continuous_const).sub continuous_const
  have hz (g k : D) : v (g*k) = v g + g • v k := by
    simp only [v,eqn,mul_smul,smul_sub]
    abel
  exact kummerLayerClass_repr p tower L hd hc n v
    ⟨fun g => kill g.val, fun g k => hz g.val k.val,cont.comp continuous_subtype_val⟩
    (fun g => primaryPlaceMap p inc (c (res g.val))) (fun _ => rfl)

end
end Q484.Signed
