import SymMidpointInterface
import SymMidpointGraph
import SymAverageConditionalCore
open MeasureTheory Filter Set
open scoped Topology
namespace Sym.Midpoint
open Sym.Average
variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] {P : Measure Ω} {μ : Measure K}
    [IsFiniteMeasure P] [IsFiniteMeasure μ]
    {f : Ω → ℝ} {E : Set Ω} {z : Ω → K} {M : ℝ}

theorem support_of_pullback (hz : MeasurePreserving z P μ)
    {E A : Set Ω} {T : Set K} (he : MeasurableSet E) (ha : MeasurableSet A)
    (ht : MeasurableSet T) (sub : E ∩ z ⁻¹' T ⊆ A) :
    ∀ᵐ x ∂μ, 0 < proj P z E x → x ∈ T → 0 < proj P z A x := by
  let V := {x | 0 < proj P z A x}
  have mv : MeasurableSet V := measurableSet_lt measurable_const (proj_measurable P z A)
  have nul : μ ({x | 0 < proj P z E x} ∩ (T ∩ Vᶜ)) = 0 := by
    by_contra hn
    have h := (proj_pos_iff P hz he (ht.inter mv.compl)).mpr (pos_of_ne_zero hn)
    have pos : 0 < P (A ∩ z ⁻¹' Vᶜ) := h.trans_le (measure_mono (by
      intro ω hω
      exact ⟨sub ⟨hω.1,hω.2.1⟩,hω.2.2⟩))
    have bad : 0 < μ (V ∩ Vᶜ) := (proj_pos_iff P hz ha mv.compl).mp pos
    simp at bad
  filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ {x | 0 < proj P z E x} ∩ (T ∩ Vᶜ)} = 0 by
    simp only [not_not]; exact nul)] with x hx h1 h2
  by_contra h3
  exact hx ⟨h1,h2,h3⟩

variable [AddCommGroup K] [TopologicalSpace K] [MeasurableAdd K] [μ.IsAddRightInvariant]

theorem descend (hf : Measurable f) (he : MeasurableSet E) (hp : 0 < P E)
    (hz : MeasurePreserving z P μ) (hm : ∀ x ∈ E, |f x| ≤ M)
    {W : Set K} (hw : W ∈ 𝓝 (0:K))
    (test : ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      B ⊆ E → (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, 2*f y < f x + f z) →
      ∀ h ∈ W, ∀ᵐ x ∂μ, proj P z A (x-h) * proj P z B x * proj P z C (x+h) = 0) :
    ∃ (S : Set K) (φ : K → ℝ), MeasurableSet S ∧ 0 < μ S ∧ Measurable φ ∧
      (∀ x ∈ S, |φ x| ≤ M) ∧
      (∀ h ∈ W, ∀ᵐ x ∂μ, x ∈ S → x-h ∈ S → x+h ∈ S → φ (x-h) + φ (x+h) ≤ 2 * φ x) ∧
      (∀ B, MeasurableSet B → B ⊆ S → 0 < μ B →
        ∃ E' : Set Ω, MeasurableSet E' ∧ E' ⊆ E ∧ 0 < P E' ∧ ∀ ω ∈ E', z ω ∈ B ∧ f ω = φ (z ω)) := by
  let high (c : ℚ) := E ∩ {ω | (c:ℝ) < f ω}
  let low (c : ℚ) := E ∩ {ω | f ω < (c:ℝ)}
  have mh (c : ℚ) : MeasurableSet (high c) := he.inter (measurableSet_lt measurable_const hf)
  have ml (c : ℚ) : MeasurableSet (low c) := he.inter (measurableSet_lt hf measurable_const)
  have sep (c : ℚ) : ∀ᵐ x ∂μ, proj P z (high c) x * proj P z (low c) x = 0 := by
    have t := test _ _ _ (mh c) (ml c) (mh c) inter_subset_left (by
      intro x hx y hy u hu
      exact by linarith [show (c:ℝ) < f x from hx.2,show f y < (c:ℝ) from hy.2,show (c:ℝ) < f u from hu.2])
      0 (mem_of_mem_nhds hw)
    filter_upwards [t] with x hx
    rw [sub_zero,add_zero] at hx
    exact (mul_eq_zero.mp hx).elim id (fun eq => by rw [eq,zero_mul])
  obtain ⟨φ,mφ,eq⟩ := graph hf he hz (fun A _ => proj_measurable P z A) hm
    (fun _ h => proj_ae_pos P hz h) sep
  obtain ⟨D,md,sub,aeD,point⟩ := graph_set he hf hz.measurable mφ eq
  let S := {x | 0 < proj P z D x} ∩ {x | |φ x| ≤ M}
  have mb : MeasurableSet {x | |φ x| ≤ M} := measurableSet_le mφ.abs measurable_const
  have ms : MeasurableSet S := (measurableSet_lt measurable_const (proj_measurable P z D)).inter mb
  have ps : 0 < μ S := by
    apply (proj_pos_iff P hz md mb).mp
    have pos : 0 < P D := by rwa [measure_congr aeD]
    apply pos.trans_le
    exact measure_mono fun ω h => ⟨h,show |φ (z ω)| ≤ M by rw [← point ω h]; exact hm ω (sub h)⟩
  refine ⟨S,φ,ms,ps,mφ,fun _ h => h.2,?_,?_⟩
  · have up (c : ℚ) : ∀ᵐ x ∂μ, x ∈ S → (c:ℝ) < φ x → 0 < proj P z (high c) x := by
      have hu := support_of_pullback hz md (mh c)
        (measurableSet_lt (measurable_const (a := (c:ℝ))) mφ) (by
          intro ω h; exact ⟨sub h.1,show (c:ℝ) < f ω by rw [point ω h.1]; exact h.2⟩)
      filter_upwards [hu] with x hx xs
      exact hx xs.1
    have down (c : ℚ) : ∀ᵐ x ∂μ, x ∈ S → φ x < (c:ℝ) → 0 < proj P z (low c) x := by
      have hd := support_of_pullback hz md (ml c)
        (measurableSet_lt mφ (measurable_const (a := (c:ℝ)))) (by
          intro ω h; exact ⟨sub h.1,show f ω < (c:ℝ) by rw [point ω h.1]; exact h.2⟩)
      filter_upwards [hd] with x hx xs
      exact hx xs.1
    intro h hh
    have zero (a b c : ℚ) : ∀ᵐ x ∂μ, 2*(b:ℝ) < (a:ℝ) + (c:ℝ) →
        proj P z (high a) (x-h) * proj P z (low b) x * proj P z (high c) (x+h) = 0 := by
      by_cases lt : 2*(b:ℝ) < (a:ℝ) + (c:ℝ)
      · have ht := test _ _ _ (mh a) (ml b) (mh c) inter_subset_left (by
          intro x hx y hy u hu
          linarith [show (a:ℝ) < f x from hx.2,show f y < (b:ℝ) from hy.2,show (c:ℝ) < f u from hu.2]) h hh
        exact ht.mono (fun _ hx _ => hx)
      · exact Eventually.of_forall fun _ g => (lt g).elim
    filter_upwards [(measurePreserving_sub_right μ h).quasiMeasurePreserving.ae (ae_all_iff.mpr up),
      (measurePreserving_add_right μ h).quasiMeasurePreserving.ae (ae_all_iff.mpr up),
      ae_all_iff.mpr down,ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => ae_all_iff.mpr (zero a b)))]
      with x left right mid forbidden xs xl xr
    by_contra! viol
    obtain ⟨b,bl,br⟩ := exists_rat_btwn (show φ x < (φ (x-h) + φ (x+h))/2 by linarith)
    obtain ⟨a,al,ar⟩ := exists_rat_btwn (show 2*(b:ℝ)-φ (x+h) < φ (x-h) by linarith)
    obtain ⟨c,cl,cr⟩ := exists_rat_btwn (show 2*(b:ℝ)-(a:ℝ) < φ (x+h) by linarith)
    exact (mul_pos (mul_pos (left a xl ar) (mid b xs bl)) (right c xr cr)).ne'
      (forbidden a b c (by linarith))
  · intro B mb' subB posB
    have eqB : {x | 0 < proj P z D x} ∩ B = B := inter_eq_right.mpr (fun _ h => (subB h).1)
    exact ⟨D ∩ z ⁻¹' B,md.inter (mb'.preimage hz.measurable),
      fun _ h => sub h.1,(proj_pos_iff P hz md mb').mpr (by rwa [eqB]),
      fun _ h => ⟨h.2,point _ h.1⟩⟩
#print axioms descend
end Sym.Midpoint
