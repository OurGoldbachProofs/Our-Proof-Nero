import Mathlib

namespace Q484.FourierCut
open Topology
noncomputable section
variable {d : ℕ}

def torusProj (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i => (x i : UnitAddCircle)

theorem torusProj_openQuotient :
    IsOpenQuotientMap (torusProj (d := d)) := by
  change IsOpenQuotientMap (Pi.map (fun _ : Fin d => fun t : ℝ => (t : UnitAddCircle)))
  exact IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem torusProj_surjective (y : UnitAddTorus (Fin d)) :
    ∃ x : Fin d → ℝ, torusProj x = y :=
  torusProj_openQuotient.surjective y

theorem torusProj_add_single (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    torusProj (x + Pi.single i t) = torusProj x + Pi.single i (t : UnitAddCircle) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [torusProj, Pi.add_apply, Pi.single_eq_same, AddCircle.coe_add]
  · simp only [torusProj, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem exists_torus_descent {f : (Fin d → ℝ) → ℂ} (hf : Continuous f)
    (hp : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ), f (x + fun j => (n j : ℝ)) = f x) :
    ∃ g : C(UnitAddTorus (Fin d), ℂ), ∀ x, g (torusProj x) = f x := by
  choose lift hlift using (torusProj_surjective (d := d))
  have he : f ∘ lift ∘ torusProj = f := by
    funext x
    have hh : ∀ j, ∃ n : ℤ, n • (1 : ℝ) = lift (torusProj x) j - x j := by
      intro j
      rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, sub_eq_zero]
      exact congrFun (hlift (torusProj x)) j
    choose n hn using hh
    have hx : x + (fun j => (n j : ℝ)) = lift (torusProj x) := by
      funext j
      have hj := hn j
      rw [zsmul_eq_mul, mul_one] at hj
      rw [Pi.add_apply, hj]
      ring
    simpa only [hx, Function.comp_apply] using hp x n
  have hc : Continuous (f ∘ lift) := by
    apply torusProj_openQuotient.continuous_comp_iff.mp
    rw [Function.comp_assoc, he]
    exact hf
  exact ⟨⟨f ∘ lift, hc⟩, fun x => congrFun he x⟩

end
end Q484.FourierCut
