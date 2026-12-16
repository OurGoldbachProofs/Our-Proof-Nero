import Q473Plus.Surface.PairCurve

namespace Q473Plus.Surface
open Q473Plus.Cad Matrix Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem rational_pair (X Y : Fin 4 → ℤ_[p]) :
    standardPair (rationalVector p X) (rationalVector p Y) =
      algebraMap ℤ_[p] ℚ_[p] (standardPair X Y) := by
  simp only [standardPair,map_sub,map_mul,map_add]
  rfl

theorem unframed_action (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (g : G) (X : Fin 4 → ℤ_[p]) :
    (dualFrame G 1 g).val (rationalVector p X) =
      rationalVector p ((g.val⁻¹).valᵀ *ᵥ X) := by
  change ((1 : SurfaceEnd p) * rationalOperator p (g.val⁻¹).valᵀ *
    ((1 : (SurfaceEnd p)ˣ)⁻¹).val) _ = _
  rw [inv_one,Units.val_one,one_mul,mul_one,rationalOperator_apply]

theorem integral_tangent (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (sim : ∀ g : G, ∃ μ : ℤ_[p], ∀ X Y, standardPair ((g.val⁻¹).valᵀ *ᵥ X)
      ((g.val⁻¹).valᵀ *ᵥ Y) = μ * standardPair X Y)
    (N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]))
    (ht : rationalOperator p (Matrix.toLin'.symm N) ∈ curveSpace ℚ_[p] (dualFrame G 1) ⊤) :
    standardSimLie N := by
  obtain ⟨c,hc,_,_,dc⟩ := ht
  let A : Fin 4 → ℤ_[p] := ![1,0,0,0]
  let B : Fin 4 → ℤ_[p] := ![0,0,1,0]
  have unit : standardPair A B = 1 := by simp [standardPair,A,B]
  refine ⟨standardPair (N A) B + standardPair A (N B),?_⟩
  intro X Y
  have h0 : (dualFrame G 1 (c 0)).val = 1 := by rw [hc,map_one,Units.val_one]
  have eq := pair_curve_lie dc h0 (rationalVector p X) (rationalVector p Y)
    (rationalVector p A) (rationalVector p B) (by
      apply Eventually.of_forall
      intro t
      obtain ⟨μ,hμ⟩ := sim (c t)
      simp only [unframed_action,rational_pair,hμ,unit,mul_one,map_mul])
  have act (Z : Fin 4 → ℤ_[p]) : rationalOperator p (Matrix.toLin'.symm N)
      (rationalVector p Z) = rationalVector p (N Z) := by
    rw [rationalOperator_apply,← Matrix.toLin'_apply,LinearEquiv.apply_symm_apply]
  simp only [act,rational_pair,← map_add,← map_mul] at eq
  exact Subtype.ext eq

end Q473Plus.Surface
