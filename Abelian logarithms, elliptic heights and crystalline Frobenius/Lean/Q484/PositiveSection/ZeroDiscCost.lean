import Q484.PositiveSection.ZeroDiscEval
import Q484.PositiveSection.ZeroJetConvolution

namespace Q484.PositiveSection
open Q484.Local MvPolynomial NumberField
set_option maxHeartbeats 2000000
noncomputable section

theorem zeroDiscCost {n l : ℕ} {I F U : Type} [Field F] [NumberField F] [Fintype I]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (A J : ℕ)
    (i : Unit → I) (P : U → ↥(discIndices l (A+J)) → MvPolynomial I F)
    (d : ℕ) (H G : ℝ)
    (hd : ∀ u k, (P u k).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ u k a, (P u k).coeff a = z) H)
    (W : ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)) →
      (↥(discIndices l (A+J)) × ↥(discIndices n A)) → MvPolynomial I F)
    (hw : ∀ t r, W t r = rename i
      ((discWeight h (X () : MvPolynomial Unit F) r.1.val t.1 r.2.val).coeff t.2))
    (hwdeg : ∀ t r, (W t r).totalDegree ≤ A+J)
    (hwcost : jointEnvelope (K := F) (fun z => ∃ t r a, (W t r).coeff a = z) G) :
    let R := fun t : U × ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)) =>
      zeroDiscPoly h A J i (P t.1) t.2.1 t.2.2
    (∀ t, (R t).totalDegree ≤ A+J+d) ∧
    jointEnvelope (K := F) (fun z => ∃ t a, (R t).coeff a = z)
      (G + H + Real.log (((Fintype.card (↥(discIndices l (A+J)) × ↥(discIndices n A)) : ℝ) + 1) *
        (((A+J : ℕ) : ℝ) + 1)^Fintype.card I)) := by
  classical
  intro R
  let T := U × ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ))
  let V := fun t : T => W t.2
  let Q := fun (t : T) (r : ↥(discIndices l (A+J)) × ↥(discIndices n A)) => P t.1 r.1
  have eq : R = fun t : T => ∑ r, V t r * Q t r := by
    funext t
    simp only [R,zeroDiscPoly,V,Q,hw]
  rw [eq]
  refine zeroJetJointConvolution V Q (A+J) d G H (fun t => hwdeg t.2)
    (fun t r => hd t.1 r.1) ?_ ?_
  · obtain ⟨f,a,hf,ha,hv,hw',cc⟩ := hwcost
    refine ⟨f,a,hf,ha,?_,?_,cc⟩
    · rintro v _ ⟨t,r,m,rfl⟩
      exact hv v _ ⟨t.2,r,m,rfl⟩
    · rintro v _ ⟨t,r,m,rfl⟩
      exact hw' v _ ⟨t.2,r,m,rfl⟩
  · obtain ⟨f,a,hf,ha,hv,hw',cc⟩ := hc
    refine ⟨f,a,hf,ha,?_,?_,cc⟩
    · rintro v _ ⟨t,r,m,rfl⟩
      exact hv v _ ⟨t.1,r.1,m,rfl⟩
    · rintro v _ ⟨t,r,m,rfl⟩
      exact hw' v _ ⟨t.1,r.1,m,rfl⟩

#print axioms zeroDiscCost
end
end Q484.PositiveSection
