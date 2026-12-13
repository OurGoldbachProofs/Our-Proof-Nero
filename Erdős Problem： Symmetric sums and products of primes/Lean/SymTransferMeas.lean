import Mathlib
open MeasureTheory
namespace SymTransfer
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℤ → ℝ} {T : ℤ → X → X} {G : Set X}
open scoped Classical in
private noncomputable def lower (F : X → ℤ → ℝ) (T : ℤ → X → X) (G : Set X) (x : X) : EReal :=
  ⨅ n : ℤ, if T n x ∈ G then (F x n : EReal) else ⊤

private theorem lower_iff (x : X) (c : ℝ) :
    (c : EReal) ≤ lower F T G x ↔ ∀ n, T n x ∈ G → c ≤ F x n := by
  classical
  rw [lower, le_iInf_iff]
  apply forall_congr'
  intro n
  by_cases hn : T n x ∈ G <;> simp [hn]

private theorem lower_eq (x : X) {b : ℝ}
    (hne : (F x '' {n|T n x ∈ G}).Nonempty)
    (hl : ∀ n, T n x ∈ G → b ≤ F x n) :
    ((lower F T G x).toReal : EReal) = lower F T G x := by
  obtain ⟨_,n,hn,rfl⟩ := hne
  apply EReal.coe_toReal
  · intro he
    have h : ((F x n + 1 : ℝ) : EReal) ≤ lower F T G x := he.symm ▸ le_top
    linarith [(lower_iff x _).mp h n hn]
  · exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe b) ((lower_iff x _).mpr hl))

theorem transfer_meas (hF : ∀ n, Measurable (fun x => F x n))
    (hT : ∀ n, Measurable (T n)) (hG : MeasurableSet G)
    (hc : ∀ᵐ x ∂μ, ∀ n j, F (T j x) n = F x (j+n)-F x j)
    (ht : ∀ᵐ x ∂μ, ∀ n j, T n (T j x)=T (j+n) x)
    (hne : ∀ᵐ x ∂μ, (F x '' {n|T n x ∈ G}).Nonempty)
    (hb : ∀ᵐ x ∂μ, BddBelow (F x '' {n|T n x ∈ G})) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ᵐ x ∂μ, ∀ n, F x n = f (T n x) - f x := by
  classical
  have hm : Measurable (lower F T G) := by
    unfold lower
    exact Measurable.iInf fun n => Measurable.ite (hG.preimage (hT n))
      (measurable_coe_real_ereal.comp (hF n)) measurable_const
  refine ⟨fun x => -(lower F T G x).toReal, (measurable_ereal_toReal.comp hm).neg, ?_⟩
  filter_upwards [hc,ht,hne,hb] with x c t ne bd
  have rep : ((lower F T G x).toReal : EReal) = lower F T G x := by
    obtain ⟨b,hb⟩ := bd
    exact lower_eq x ne (b := b) (fun n hn => hb ⟨n,hn,rfl⟩)
  intro j
  have low : ∀ n, T n (T j x) ∈ G →
      (lower F T G x).toReal - F x j ≤ F (T j x) n := by
    intro n hn
    rw [t] at hn
    rw [c]
    exact sub_le_sub_right ((lower_iff x _).mp rep.le (j+n) hn) _
  have ne' : (F (T j x) '' {n | T n (T j x) ∈ G}).Nonempty := by
    obtain ⟨_,n,hn,rfl⟩ := ne
    refine ⟨_,n-j,?_,rfl⟩
    change T (n-j) (T j x) ∈ G
    rw [t,show j + (n-j) = n by omega]
    exact hn
  have rep' := lower_eq _ ne' low
  have left := (lower_iff _ _).mpr low
  rw [← rep'] at left
  have left' := EReal.coe_le_coe_iff.mp left
  have right : (((lower F T G (T j x)).toReal + F x j : ℝ) : EReal) ≤ lower F T G x := by
    apply (lower_iff x _).mpr
    intro n hn
    have hn' : T (n-j) (T j x) ∈ G := by rw [t,show j + (n-j) = n by omega]; exact hn
    have h := (lower_iff _ _).mp rep'.le (n-j) hn'
    rw [c,show j + (n-j) = n by omega] at h
    linarith
  rw [← rep] at right
  have right' := EReal.coe_le_coe_iff.mp right
  linarith
#print axioms transfer_meas
end SymTransfer

