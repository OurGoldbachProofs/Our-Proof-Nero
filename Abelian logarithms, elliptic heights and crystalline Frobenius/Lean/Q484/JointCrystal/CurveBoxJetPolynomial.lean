import Q484.JointCrystal.CurveBoxRegularLimit

namespace Q484.JointCrystal
open MvPolynomial Filter Topology
noncomputable section

def curveBoxJetPolynomial (K : Type*) [Field K] : MvPolynomial Bool K →ₐ[K] DualNumber K :=
  aeval (fun j : Bool => if j then 0 else TrivSqZeroExt.inr (1 : K))

@[simp] theorem curveBoxJetPolynomial_fst {K : Type*} [Field K] (f : MvPolynomial Bool K) :
    (curveBoxJetPolynomial K f).fst = eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [curveBoxJetPolynomial,aeval_C,eval_C]
    rfl
  | add f g hf hg =>
    rw [map_add,map_add,TrivSqZeroExt.fst_add,hf,hg]
  | mul_X f j _ =>
    rw [map_mul,map_mul,eval_X,Pi.zero_apply,mul_zero,curveBoxJetPolynomial,aeval_X]
    cases j <;> simp

theorem curveBoxJetPolynomialLimit {K ι : Type*} [NormedField K] {l : Filter ι} {t w : ι → K}
    (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ i in l, t i ≠ 0)
    (hw : Tendsto (fun i => w i / t i) l (𝓝 0)) (f : MvPolynomial Bool K) :
    Tendsto (fun i => (eval (curveBoxOriginPair (t i) (w i)) f - eval 0 f) / t i)
      l (𝓝 (curveBoxJetPolynomial K f).snd) := by
  have hw' : Tendsto w l (𝓝 0) := by
    have h := hw.mul ht
    rw [zero_mul] at h
    exact h.congr' (hn.mono fun i hi => div_mul_cancel₀ _ hi)
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,sub_self,zero_div,curveBoxJetPolynomial,aeval_C]
    exact tendsto_const_nhds (x := (0 : K))
  | add f g hf hg =>
    simp only [map_add,TrivSqZeroExt.snd_add,add_sub_add_comm,add_div]
    exact hf.add hg
  | mul_X f j _ =>
    have h := curveBoxPolynomialLimit ht hw' f
    simp only [map_mul,eval_X,Pi.zero_apply,mul_zero,sub_zero,mul_div_assoc]
    have hj : curveBoxJetPolynomial K (X j) =
        (if j then 0 else TrivSqZeroExt.inr (1 : K)) := by
      rw [curveBoxJetPolynomial,aeval_X]
    rw [hj]
    cases j
    · have he : (curveBoxJetPolynomial K f * TrivSqZeroExt.inr (1 : K)).snd = eval 0 f := by
        change (curveBoxJetPolynomial K f).fst * 1 + (curveBoxJetPolynomial K f).snd * 0 = _
        simp
      rw [if_neg (by decide : ¬ false = true),he]
      apply h.congr'
      filter_upwards [hn] with i hi
      simp [curveBoxOriginPair,div_self hi]
    · simpa [curveBoxOriginPair] using h.mul hw

end
end Q484.JointCrystal

