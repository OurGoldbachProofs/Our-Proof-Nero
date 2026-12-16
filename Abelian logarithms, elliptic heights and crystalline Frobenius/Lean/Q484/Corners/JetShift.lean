import Q484.Corners.JetBoxes

noncomputable section
namespace Q484.Corners
open Q484.Smooth
open scoped Classical

variable {α β G : Type} {d N k J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d)

/-- In the row convention the column frequency differs from the row by b. -/
def jetShift (J : ℕ) (b : Fin k → ℤ) :
    Matrix (α × β → JetIndex d J × G) (α × β → JetIndex d J × G) ℂ :=
  Matrix.of fun x y => if fullJetLift q y = fullJetLift q x + b ∘ e.symm then 1 else 0

theorem jetShift_reindex (J : ℕ) (b : Fin k → ℤ) :
    (jetShift q e J b).submatrix (jetBoxEquiv q hq e J) (jetBoxEquiv q hq e J) =
      globalMatrix N (jetOrigin (J := J) N e) (-b) 1 := by
  ext x y
  have he : fullJetLift q (jetBoxEquiv q hq e J y) =
        fullJetLift q (jetBoxEquiv q hq e J x) + b ∘ e.symm ↔
      boxPosition (jetOrigin N e) x = boxPosition (jetOrigin N e) y + -b := by
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
    constructor
    · intro h
      funext i
      simpa only [Pi.add_apply, Function.comp_apply, e.symm_apply_apply,
        jetBox_lift] using (congrFun h (e i)).symm
    · intro h
      funext t
      obtain ⟨i,rfl⟩ := e.surjective t
      simpa only [Pi.add_apply, Function.comp_apply, e.symm_apply_apply,
        jetBox_lift] using (congrFun h i).symm
  simp only [jetShift, globalMatrix, Matrix.submatrix_apply, Matrix.of_apply, he]

include hq e in
theorem jetShift_lift_injective (J : ℕ) :
    Function.Injective (fullJetLift (J := J) q) := by
  intro x y h
  obtain ⟨u,rfl⟩ := (jetBoxEquiv q hq e J).surjective x
  obtain ⟨v,rfl⟩ := (jetBoxEquiv q hq e J).surjective y
  apply congrArg (jetBoxEquiv q hq e J)
  apply jetBox_injective (N := N) (J := J) e
  funext i
  simpa only [jetBox_lift] using congrFun h (e i)

end Q484.Corners
