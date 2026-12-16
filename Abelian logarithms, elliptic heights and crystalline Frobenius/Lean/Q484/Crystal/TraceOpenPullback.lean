import Q484.Crystal.TraceCommonFormula

namespace Q484.Crystal
open Filter MvPolynomial

variable {B A L : Type*} [CommRing B] [CommRing A] [Algebra B A] [Field L]
    (S : Bool → A) (i : B →+* L)

theorem trace_eval_chart (f : A →+* L) (hf : ∀ z, f (algebraMap B A z) = i z)
    (P : MvPolynomial Bool B) :
    f (aeval S P) = eval₂Hom i (f ∘ S) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C,hf,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p b hp => simp only [map_mul,hp,aeval_X,eval₂Hom_X',Function.comp_apply]

def TraceOpenPullback (Y : Bool → A) (E V : WeierstrassCurve L)
    (q : E.toAffine.Point → V.toAffine.Point) : Prop :=
  ∀ᶠ x in cofinite, x ≠ 0 ∧ q x ≠ 0 ∧ ∃ f : A →+* L,
    (∀ z, f (algebraMap B A z) = i z) ∧ f ∘ S = affineCoords E.toAffine x ∧
      f ∘ Y = affineCoords V.toAffine (q x)

theorem trace_formula_of_pullback (Y : Bool → A) (E V : WeierstrassCurve L)
    (q : E.toAffine.Point → V.toAffine.Point) (h : TraceOpenPullback S i Y E V q)
    (P Q : Bool → MvPolynomial Bool B)
    (rep : ∀ b, IsUnit (aeval S (Q b)) ∧ Y b * aeval S (Q b) = aeval S (P b)) :
    TraceCommonFormula i E V q P Q := by
  filter_upwards [h] with x hx
  obtain ⟨ne,nq,f,hf,hs,hy⟩ := hx
  refine ⟨ne,nq,?_⟩
  intro b
  have hn := ((rep b).1.map f).ne_zero
  have he := congrArg f (rep b).2
  rw [map_mul,trace_eval_chart S i f hf,trace_eval_chart S i f hf,hs] at he
  rw [trace_eval_chart S i f hf,hs] at hn
  rw [← hy]
  exact ⟨hn,(eq_div_iff hn).mpr he⟩

end Q484.Crystal


