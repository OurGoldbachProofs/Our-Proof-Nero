import Q484.JointCrystal.CurveBoxMatrix
import Q484.JointCrystal.CurveBoxDual
import Q484.JointCrystal.CurveStableData

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Upper Matrix
noncomputable section
set_option maxHeartbeats 1800000

variable {I J Γ : Type} [Group Γ] {d N : ℕ}
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem curveBoxTransport_col (h : Fin d ≃ Col I J)
    (ρ : Γ →* CoordinateAut (Col I J) N) (g : Γ) (x : Col I J → ZMod N) :
    curveBoxTransport (curveBoxMatrix h ρ g).val (curveBoxMatrix h ρ g).isUnit (x ∘ h) =
      (ρ g x) ∘ h := by
  rw [curveBoxTransport_apply]
  funext i
  refine (Equiv.sum_comp h (fun j => LinearMap.toMatrix' (ρ g).toLinearMap (h i) j *
    x j)).trans ?_
  change (LinearMap.toMatrix' (ρ g).toLinearMap *ᵥ x) (h i) = (ρ g x) (h i)
  rw [LinearMap.toMatrix'_mulVec]
  rfl

variable [LinearOrder I] [NeZero N]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {Y E D : Type} [AddCommGroup Y] [AddCommGroup E] [AddCommGroup D]
  [DistribMulAction Γ Y] [DistribMulAction Γ E] [DistribMulAction Γ D]
  (h : Fin d ≃ Col I (PairIndex I))
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (b₀ : killedBy N D ≃+ ZMod N × ZMod N) (b₁ : killedBy N E ≃+ ZMod N × ZMod N)

theorem curveBoxTransport_parts (g : Γ) (x : Fin d → ZMod N) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N b₀ b₁)
    let perm := curveBoxTransport (curveBoxMatrix h ρ g).val (curveBoxMatrix h ρ g).isUnit
    let a := columnSplit I N (x ∘ h.symm)
    columnSplit I N (perm x ∘ h.symm) =
      ((a.1.1, b (torsionTranslate N g (b.symm a.1.2)) +
          a.1.1 • b (divisionCocycle N P Q hQ fixed g)),
        (pureBlock N b₀ g a.2.1, pureBlock N b₁ g a.2.2)) := by
  intro ρ perm a
  have he : perm x ∘ h.symm = ρ g (x ∘ h.symm) := by
    have he' := curveBoxTransport_col h ρ g (x ∘ h.symm)
    have hx : (x ∘ h.symm) ∘ h = x := funext fun i => congrArg x (h.symm_apply_apply i)
    rw [hx] at he'
    funext i
    exact (congrFun he' (h.symm i)).trans (congrArg (ρ g (x ∘ h.symm)) (h.apply_symm_apply i))
  rw [he, show ρ = columnProduct (columnLinear N P Q hQ fixed b) (doublePure N b₀ b₁) from rfl,
    columnProduct_split, columnLinear_apply, column_formula, doublePure_apply]

end
end Q484.JointCrystal
