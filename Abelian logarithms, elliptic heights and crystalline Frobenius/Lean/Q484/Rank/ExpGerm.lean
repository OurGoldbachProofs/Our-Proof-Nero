import Q484.Rank.PadicGerm
import Q484.Rank.PadicValues

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj Classical
noncomputable section

attribute [local instance] AbelianVariety.ambientTopology

variable (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime] {ρ : Type} [Fintype ρ]
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)

include he h0 in
theorem exp_zero_tendsto : Tendsto exp (𝓝 0) (𝓝 0) := by
  simpa only [ContinuousAt, h0] using he

def expPullGerm :
    Germ (𝓝 (0 : A.pointsOver ℚ_[p])) ℚ_[p] →+* Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p] where
  toFun g := g.compTendsto exp (exp_zero_tendsto A p exp he h0)
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def expGerm :
    Lie.localRing A.variety A.origin →+* Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p] :=
  (expPullGerm A p exp he h0).comp (padicGerm A p)

theorem expGerm_apply (a : Lie.localRing A.variety A.origin) :
    expGerm A p exp he h0 a =
      (padicGerm A p a).compTendsto exp (exp_zero_tendsto A p exp he h0) := rfl

theorem expGerm_section (D : A.parameters ρ) (i : ρ) :
    expGerm A p exp he h0 (D.germ i) =
      ↑(fun v => padicValues A p D (exp v) i) := by
  rw [expGerm_apply, RegularChart.germ, padicGerm_section, Germ.coe_compTendsto]
  apply Germ.coe_eq.mpr
  filter_upwards [(exp_zero_tendsto A p exp he h0).eventually
    (padicSection_mem A p D.U D.he)] with v hv
  unfold Function.comp padicSection padicValues
  rw [dite_eq_left hv, dite_eq_left hv]
  rfl

end
end Q484.Rank
