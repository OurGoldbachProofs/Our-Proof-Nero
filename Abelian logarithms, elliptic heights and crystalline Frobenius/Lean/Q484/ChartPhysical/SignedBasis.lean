import Q484.ChartPhysical.SignedMode
import Q484.FourierCut.GridPhysical
import Q484.Stopping.TargetSimplexLoss
import Q484.Arch.Frequency

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.Stopping
set_option maxHeartbeats 1500000

theorem signedBasis {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {d N : ℕ} [NeZero N] (J : ℕ) (point : G → Fin d → ℝ)
    (χ : G → G →* ℂˣ) (q : G ≃ (Fin d → Fin N)) (hχ : Function.Injective χ)
    (hphase : ∀ x g (a : Fin d → ℕ), (χ x g : ℂ) =
      realPhase (point g) (fun i => ((q x i).val : ℤ) + (N : ℤ) * a i))
    (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B)
    (hH : 0 ≤ H) (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (h₁ : (J:ℝ)+d+1+J ≤ Real.exp H) (h₂ : (d:ℝ)*B+B+1 ≤ Real.exp H) :
    let V := signedColumns J point (symbolDirections M)
      (frequency (N := N) (fun a : JetIndex d J => a.val))
    ∃ U : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × G) ℂ,
      U * V = 1 ∧ V * U = 1 ∧ (∀ i j, ‖U i j‖ ≤ Real.exp (3*J*H)) ∧
        ∀ i j, ‖V i j‖ ≤ Real.exp (J*H) := by
  intro V
  let r := fun x : G => fun i : Fin d => ((q x i).val : ZMod N)
  let e := Equiv.prodCongr (Equiv.refl (JetIndex d J)) q.symm
  let A := simplexSampleU (RingHom.id ℂ) χ J M r
  let C := simplexSampleD (RingHom.id ℂ) χ J D r
  obtain ⟨hCA,hAC,hA,hC,hcol⟩ :=
    simplexSamplePair (RingHom.id ℂ) χ J M D r hχ hDM hB hM hD hH hr
  have hv : V = A.submatrix id e := by
    apply Matrix.ext
    rintro ⟨a,g⟩ ⟨b,x⟩
    change _ = simplexSampleU (RingHom.id ℂ) χ J M r (a,g) (b,q.symm x)
    rw [hcol]
    have hp : simplexP (RingHom.id ℂ) χ g (q.symm x) =
        realPhase (point g) (frequency (fun a : JetIndex d J => a.val) (b,x)) := by
      change (χ (q.symm x) g : ℂ) = _
      rw [hphase (q.symm x) g b.val, q.apply_symm_apply]
      apply congrArg (realPhase (point g))
      funext i
      simp only [frequency, Nat.cast_mul]
    have hz : complexSymbol (symbolDirections M) axisFrequency
        (frequency (fun a : JetIndex d J => a.val) (b,x)) =
        simplexNode M (r (q.symm x)) b := by
      rw [symbolDirections_mulVec, simplexNode]
      congr 1
      funext i
      simp [frequency, r, ZMod.val_natCast, Nat.mod_eq_of_lt (x i).isLt]
    simp only [V, signedColumns, Matrix.of_apply, hp, hz, multiJetColumn, jetCoeff]
  rw [hv]
  refine ⟨C.submatrix e id, ?_, ?_, fun i j =>
    (hC (e i) j).trans (target_simplex_loss hB hH h₁ h₂), fun i j => hA i (e j)⟩
  · change C.submatrix e (Equiv.refl _) * A.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv]
    exact (congrArg (fun W => W.submatrix e e) hCA).trans (Matrix.submatrix_one_equiv e)
  · rw [Matrix.submatrix_mul_equiv]
    exact congrArg (fun W => W.submatrix id id) hAC

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.signedBasis
