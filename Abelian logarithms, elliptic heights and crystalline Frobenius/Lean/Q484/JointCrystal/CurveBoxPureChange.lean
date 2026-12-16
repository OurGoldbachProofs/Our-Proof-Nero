import Q484.JointCrystal.CurveBoxAuxRelabel

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper
noncomputable section
set_option maxHeartbeats 1700000

variable {N : ℕ}
def curveBoxColumnChange (e : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N)) :
    Matrix (Fin 2) (Fin 2) (ZMod N) ≃ₗ[ZMod N] Matrix (Fin 2) (Fin 2) (ZMod N) :=
  let f (a : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N))
      (X : Matrix (Fin 2) (Fin 2) (ZMod N)) :=
    Matrix.of fun i j : Fin 2 => if i = 0 then (a (X 0 j,X 1 j)).1 else (a (X 0 j,X 1 j)).2
  let g := AddMonoidHom.mk' (f e) (by
    intro X Y
    ext i j
    simp only [f, Matrix.of_apply, Matrix.add_apply]
    rw [show (X 0 j + Y 0 j, X 1 j + Y 1 j) = (X 0 j,X 1 j) + (Y 0 j,Y 1 j) from rfl, map_add]
    split <;> rfl)
  { toFun := f e
    invFun := f e.symm
    left_inv := by intro X; ext i j; fin_cases i <;> simp [f]
    right_inv := by intro X; ext i j; fin_cases i <;> simp [f]
    map_add' := g.map_add
    map_smul' := (g.toZModLinearMap N).map_smul }

theorem curveBoxColumnChange_spec (e : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N))
    (X : Matrix (Fin 2) (Fin 2) (ZMod N)) (j : Fin 2) :
    (curveBoxColumnChange e X 0 j, curveBoxColumnChange e X 1 j) = e (X 0 j, X 1 j) := by
  change ((e (X 0 j,X 1 j)).1, (e (X 0 j,X 1 j)).2) = _
  rfl

variable {A D Y : Type} [AddCommGroup A] [AddCommGroup D] [AddCommGroup Y]
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
  (s : killedBy N D ≃+ killedBy N Y) (t : killedBy N A ≃+ killedBy N Y)
  (δ : killedBy N Y ≃+ ZMod N × ZMod N)
include β₀ β s t δ in
theorem curveBoxPureChange :
    ∃ u : PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N),
      ∀ X j, δ.symm ((u X).1 0 j,(u X).1 1 j) = s (β₀.symm (X.1 0 j,X.1 1 j)) ∧
        δ.symm ((u X).2 0 j,(u X).2 1 j) = t (β.symm (X.2 0 j,X.2 1 j)) := by
  refine ⟨(curveBoxColumnChange ((β₀.symm.trans s).trans δ)).prodCongr
    (curveBoxColumnChange ((β.symm.trans t).trans δ)), ?_⟩
  intro X j
  change δ.symm (curveBoxColumnChange _ X.1 0 j, curveBoxColumnChange _ X.1 1 j) = _ ∧
    δ.symm (curveBoxColumnChange _ X.2 0 j, curveBoxColumnChange _ X.2 1 j) = _
  simp only [curveBoxColumnChange_spec, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, and_self]

end
end Q484.JointCrystal

