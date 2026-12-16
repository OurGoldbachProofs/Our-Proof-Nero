import Q484.Projection.ShiftRelation
import Q484.Projection.ShiftZero
import Q484.Local.IncidenceCertificate

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Projection
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
variable {I T K : Type} [Field K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (k l : T → I)



theorem shiftIdentity [IsClosedImmersion e] [IsClosedImmersion j.left]
    (cut : HyperplaneCut e i j.left)
    {G : Ideal (MvPolynomial ((T ⊕ T) × I) K)} (hg : ShiftRelation (A := A) e k l G)
    {m : ℕ} {H : Fin m → MvPolynomial (T × I) K} (hh : ShiftParameterTest (A := A) e j l H) :
    ShiftCertificate (A := A) e i j k l := by
  classical
  let Y : T → MvPolynomial ((T ⊕ T) × I) K := fun r => X (Sum.inl r,i)
  let P : Fin m → MvPolynomial ((T ⊕ T) × I) K := fun b =>
    rename (fun a : T × I => (Sum.inr a.1,a.2)) (H b)
  have vanish : ∀ w : (T ⊕ T) × I → AlgebraicClosure K,
      (∀ p ∈ G, aeval w p = 0) → (∀ r, aeval w (Y r) = 0) →
      ∀ b, aeval w (P b) = 0 := by
    intro w hw hy b
    obtain ⟨t,x,ht,hx,he⟩ := (hg _ w).mp hw
    dsimp only at he
    rw [he] at hy ⊢
    unfold P
    rw [shift_param]
    apply (hh _ t ht).mp _ b
    apply shiftZero_support j e i cut t x
    intro r
    refine ⟨k r,hx r,?_⟩
    have hv := hy r
    rw [show Y r = X (Sum.inl r,i) from rfl, aeval_X] at hv
    exact hv
  obtain ⟨d,_,a,ha⟩ := incidence_certificate (AlgebraicClosure K) G Y P vanish
  refine ⟨m,fun b => H b ^ d,fun b r => rename shiftSplit (a b r),?_⟩
  intro F _ _ t ht hav
  have hnot := mt (hh F t ht).mpr hav
  obtain ⟨b,hb⟩ := not_forall.mp hnot
  refine ⟨b,by rw [map_pow]; exact pow_ne_zero _ hb,?_⟩
  intro x hy
  let z := fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2
  let y := fun p : T × I => pivotRatios e (k p.1) (t p.1+x) (hy p.1) p.2
  have hv := (hg F ((Sum.elim y z) ∘ shiftSplit)).mpr ⟨t,x,ht,hy,rfl⟩ _ (ha b)
  rw [map_sub, sub_eq_zero, map_pow, map_sum] at hv
  unfold P at hv
  rw [shift_param] at hv
  change aeval z (H b ^ d) =
    ∑ r, aeval (Sum.elim y z) (rename shiftSplit (a b r)) * y (r,i)
  rw [map_pow,hv]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, shift_rename, show Y r = X (Sum.inl r,i) from rfl, aeval_X]
  rfl

end Q484.Projection
