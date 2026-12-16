import Mathlib

namespace Q484.Readout

variable {N : ℕ} {I G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
  (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
  (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)

include honto in
private theorem torsionAction_exists (g : G) (v : I → ZMod N) :
    ∃ w, label w = g • label v := by
  apply honto
  have hv : N • v = 0 := by
    funext i
    simp [Pi.smul_apply, nsmul_eq_mul]
  rw [← smul_comm g N, ← map_nsmul, hv, map_zero, smul_zero]

noncomputable def torsionAction (g : G) : (I → ZMod N) →+ (I → ZMod N) where
  toFun v := (torsionAction_exists label honto g v).choose
  map_zero' := by
    apply hinj
    rw [(torsionAction_exists label honto g 0).choose_spec, map_zero, smul_zero]
  map_add' v w := by
    apply hinj
    rw [(torsionAction_exists label honto g (v+w)).choose_spec, map_add, smul_add,
      map_add, (torsionAction_exists label honto g v).choose_spec,
      (torsionAction_exists label honto g w).choose_spec]

theorem label_torsionAction (g : G) (v : I → ZMod N) :
    label (torsionAction label hinj honto g v) = g • label v :=
  (torsionAction_exists label honto g v).choose_spec

variable (Q : E) (hQ : ∀ g : G, g • (N • Q) = N • Q)

include honto hQ in
private theorem shiftLabel_exists (g : G) :
    ∃ w, label w = g • Q - Q := by
  apply honto
  rw [smul_sub, ← smul_comm g N, hQ g, sub_self]

noncomputable def shiftLabel (g : G) : I → ZMod N :=
  (shiftLabel_exists label honto Q hQ g).choose

theorem label_shiftLabel (g : G) :
    label (shiftLabel label honto Q hQ g) = g • Q - Q :=
  (shiftLabel_exists label honto Q hQ g).choose_spec

end Q484.Readout

