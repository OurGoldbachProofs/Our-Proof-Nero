import Q484.JointCrystal.CurveConclusion
import Q484.Height.PairGrid
import Q484.Signed.Frobenius
import Q484.JointCrystal.CurveFullWindow
import Q484.JointCrystal.CurveUnscale

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I


open Q484.Signed

theorem curve_fine_height [IsAlgClosed K] (n : ℤ) (hn : n ≠ 0)
    (q t : I → K) (g : J → K) (h : Sym2 I → K)
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (a b : matrixField F T) (ha : a ≠ 0)
    (formula : ∀ p : J, algebraMap (matrixField F T) K (a^2) * h (pairIndexEquiv I p) =
      g p - t p.val.1 * (algebraMap (matrixField F T) K a * q p.val.2) -
      algebraMap (matrixField F T) K b * (algebraMap (matrixField F T) K a * q p.val.1) *
        (algebraMap (matrixField F T) K a * q p.val.2))
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then algebraMap (matrixField F T) K a * q i else t i) g)
      B U (rawFrame U D m)) :
    AlgebraicIndependent (matrixField F T) (Sum.elim q h) := by
  have hm := (curve_conclusion n hn _ g A B T hb ht hsep e₀ U D m hu hd data).2.2
  let e := (pairIndexEquiv I).symm
  let f : (I ⊕ I) ⊕ Sym2 I → MarkIndex I (PairIndex I) :=
    Sum.elim (Sum.elim (fun k => Sum.inl (k,0)) (fun k => Sum.inl (k,1)))
      (fun p => Sum.inr (e p))
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  apply unscale_joint q h a ha
  refine fine_joint _ t (g ∘ e) _ (fun z => (e z).val.1) (fun z => (e z).val.2) b ?_ ?_
  · intro z
    simpa only [e, Equiv.apply_symm_apply, Function.comp_apply] using formula (e z)
  · have he : Sum.elim
        (fun p : I × Fin 2 => if p.2 = 0 then algebraMap (matrixField F T) K a * q p.1 else t p.1) g ∘ f =
        Sum.elim (Sum.elim (fun k => algebraMap (matrixField F T) K a * q k) t) (g ∘ e) := by
      funext z
      rcases z with (k | k) | k <;> simp [f]
    rw [← he]
    exact hm.comp f hf
end Q484.JointCrystal
