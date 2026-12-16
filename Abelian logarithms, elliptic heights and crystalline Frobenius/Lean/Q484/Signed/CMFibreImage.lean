import Q484.Signed.CMFibreEval
import Q484.Signed.CMActualFibre

namespace Q484.Signed
open Q484.Crystal Q484.Height Filter WeierstrassCurve.Affine
open scoped Classical

variable {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (V : WeierstrassCurve K) [V.IsElliptic] (F : Subfield K) [IsAlgClosed F]

theorem cm_fibre_many
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0) (ha : V.a₂ ∈ F) (hb : V.a₄ ∈ F) (hc : V.a₆ ∈ F)
    {R : V.toAffine.Point → Prop} (hr : ∀ᶠ Q in cofinite, R Q) :
    ∃ Q, R Q ∧ ∀ b, affineCoords V.toAffine Q b ∈ F := by
  have many (a : F) : ∃ Q : V.toAffine.Point,
      affineCoords V.toAffine Q false = (a : K) ∧ affineCoords V.toAffine Q true ∈ F := by
    let c : F := ⟨(a : K)^3 + V.a₂*(a : K)^2 + V.a₄*(a : K) + V.a₆,
      F.add_mem (F.add_mem (F.add_mem (F.pow_mem a.property 3)
        (F.mul_mem ha (F.pow_mem a.property 2))) (F.mul_mem hb a.property)) hc⟩
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < (2 : ℕ))
    have hn : V.toAffine.Nonsingular (a : K) (y : K) := by
      rw [← equation_iff_nonsingular,equation_iff]
      simp only [show V.toAffine.a₁ = 0 from h1,show V.toAffine.a₃ = 0 from h3,
        zero_mul,add_zero]
      exact (map_pow F.subtype y 2).symm.trans (congrArg F.subtype hy)
    exact ⟨.some _ _ hn,rfl,y.property⟩
  choose Q hq hmem using many
  have inj : Function.Injective Q := by
    intro a b e
    apply Subtype.ext
    rw [← hq,← hq,e]
  obtain ⟨a,ha⟩ := (inj.tendsto_cofinite.eventually hr).exists
  refine ⟨Q a,ha,?_⟩
  rintro (_|_)
  · rw [hq]
    exact a.property
  · exact hmem a

set_option maxHeartbeats 2400000 in
theorem cm_fibre_image (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0) (ha : V.a₂ ∈ F) (hb : V.a₄ ∈ F) (hc : V.a₆ ∈ F)
    (h1' : E.a₁ = 0) (h3' : E.a₃ = 0) (ha' : E.a₂ ∈ F)
    (f : SigmaBernardiIsogeny V E F) (P : V.toAffine.Point)
    (hp : ∀ b, affineCoords V.toAffine P b ∈ F) :
    ∀ b, affineCoords E.toAffine (f.φ P) b ∈ F := by
  letI := f.kernel
  let A := Classical.choice (trace_atlas V.toAffine)
  have ev : ∀ᶠ Q in cofinite,
      (A.F Q f.x).coeff 0 = affineCoords E.toAffine (f.φ Q) false ∧
      (A.F Q f.y).coeff 0 = affineCoords E.toAffine (f.φ Q) true := f.ev inferInstance
  have hg : ∀ᶠ Q in cofinite, (∀ b, affineCoords V.toAffine Q b ∈ F) →
      ∀ b, affineCoords E.toAffine (f.φ Q) b ∈ F := by
    filter_upwards [ev,cm_fibre_eval V.toAffine F A f.x f.definedOver.1,
      cm_fibre_eval V.toAffine F A f.y f.definedOver.2] with Q h mx my hQ
    rintro (_|_)
    · rw [← h.1]
      exact mx hQ
    · rw [← h.2]
      exact my hQ
  by_cases nz : f.φ P = 0
  · rw [nz]
    exact fun _ => F.zero_mem
  have inj : Function.Injective (fun Q : V.toAffine.Point => P-Q) := by
    intro u v h
    exact sub_right_inj.mp h
  have good := hg.and ((trace_kernel_cofinite f.φ).eventually (trace_no_two_torsion E.toAffine 0))
  obtain ⟨Q,⟨⟨mq,nq,_⟩,⟨mr,nr,_⟩,⟨nzQ,off,_⟩,avoid⟩,hQ⟩ :=
    cm_fibre_many V F h1 h3 ha hb hc (good.and ((inj.tendsto_cofinite.eventually good).and
      ((trace_no_two_torsion V.toAffine (affineCoords V.toAffine P false)).and
        ((trace_kernel_cofinite f.φ).eventually (cm_fibre_avoid_double E.toAffine (f.φ P))))))
  have negX : affineCoords V.toAffine (-Q) false = affineCoords V.toAffine Q false ∧
      affineCoords V.toAffine (-Q) true = -affineCoords V.toAffine Q true := by
    cases Q with
    | zero => exact (nzQ rfl).elim
    | some x y h =>
      rw [Point.neg_some]
      change x = x ∧ V.toAffine.negY x y = -y
      simp [negY,show V.toAffine.a₁ = 0 from h1,show V.toAffine.a₃ = 0 from h3]
  have mn : ∀ b, affineCoords V.toAffine (-Q) b ∈ F := by
    rintro (_|_)
    · rw [negX.1]; exact hQ false
    · rw [negX.2]; exact F.neg_mem (hQ true)
  have ms := cm_fibre_sum_mem V F ha h1 h3 P (-Q) hp mn (by rw [negX.1]; exact off.symm)
  have eq : f.φ Q + f.φ (P-Q) = f.φ P := by rw [map_sub,add_sub_cancel]
  have ne : f.φ (P-Q) ≠ f.φ Q := by
    intro h
    rw [h] at eq
    exact avoid eq
  have nneg : f.φ (P-Q) ≠ -f.φ Q := by
    intro h
    rw [h,add_neg_cancel] at eq
    exact nz eq.symm
  have ab := cm_fibre_sum_mem E F ha' h1' h3' _ _ (mq hQ) (mr ms)
    (trace_slope_coordinate E.toAffine _ _ nq nr ne nneg)
  rw [eq] at ab
  exact ab

end Q484.Signed
