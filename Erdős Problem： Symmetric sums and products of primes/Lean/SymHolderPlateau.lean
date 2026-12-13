import SymHolderPlateauBase
import SymHolderPlateauFiber
open MeasureTheory MeasureTheory.Measure Filter
namespace SymHolder
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [CompactSpace K] [T2Space K] {H : AddSubgroup K} [CompactSpace H] {μ : Measure K} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
  {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
  {S : Set K} {φ : K → ℝ}

theorem plateau (hs : MeasurableSet S) (hf : Measurable φ)
    (bound : ∃ B : ℝ, ∀ x ∈ S, B ≤ φ x)
    (mid : ∀ h : H, ∀ᵐ x ∂μ, x ∈ S → x - (h:K) ∈ S → x + (h:K) ∈ S →
      φ (x - (h:K)) + φ (x + (h:K)) ≤ 2 * φ x)
    (big : μ {x | 0.99 < ν.real {h : H | x + (h:K) ∈ S}} ≠ 0) :
    ∃ A : Set K, MeasurableSet A ∧ A ⊆ S ∧ μ A ≠ 0 ∧
      ∀ x ∈ A, 0.98 ≤ ν.real {h : H | x + (h:K) ∈ S ∧ φ (x + (h:K)) = φ x} := by
  letI : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let Q (x : K) (h : H) := x ∈ S → x - (h:K) ∈ S → x + (h:K) ∈ S →
      φ (x - (h:K)) + φ (x + (h:K)) ≤ 2 * φ x
  have m : MeasurableSet {p : H × K | Q p.2 p.1} := by
    have a : Measurable (fun p : H × K => p.2 - (p.1:K)) := by fun_prop
    have b : Measurable (fun p : H × K => p.2 + (p.1:K)) := by fun_prop
    simp only [Q, imp_iff_not_or]
    exact (hs.preimage measurable_snd).compl.union ((hs.preimage a).compl.union
      ((hs.preimage b).compl.union (measurableSet_le ((hf.comp a).add (hf.comp b))
        (measurable_const.mul (hf.comp measurable_snd)))))
  have qb : ∀ᵐ x ∂μ, ∀ᵐ h : H ∂ν, Q x h :=
    (ae_ae_comm (p := fun h : H => fun x => Q x h) m).mp (Eventually.of_forall mid)
  have mc : MeasurableSet {x | ∀ᵐ h : H ∂ν, Q x h} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left
      (m.compl.preimage measurable_swap)) measurable_const
  have p := plateau_meas (H := H) (ν := ν) hs hf
  refine ⟨_,p,fun _ h => h.1,?_,fun _ h => h.2⟩
  intro null
  have bad : ∀ᵐ x ∂μ, x ∉ plateauSet H ν S φ := by simpa [ae_iff] using null
  apply big
  have res : ∀ᵐ x ∂μ, ¬ 0.99 < ν.real {h : H | x + (h:K) ∈ S} := by
    filter_upwards [fiber_ae (ν := ν) mc qb, fiber_ae (ν := ν) p.compl bad] with x hx hb
    intro lt
    have mx : Measurable (fun h : H => x + (h:K)) := by fun_prop
    obtain ⟨B,hB⟩ := bound
    obtain ⟨b,h⟩ := fiber (hs.preimage mx) lt (hf.comp mx)
      ⟨B,fun y hy => hB _ hy⟩ (by
        filter_upwards [hx] with y hy
        filter_upwards [hy] with h hh
        simpa [Q,Function.comp_def,Set.mem_preimage,add_assoc,sub_eq_add_neg] using hh)
    let T := {y : H | x + (y:K) ∈ S ∧ φ (x + (y:K)) = b}
    have zero : ν T = 0 := measure_mono_null
      (show T ⊆ {y : H | ¬ x + (y:K) ∉ plateauSet H ν S φ} from
        fun y hy hn => hn (plateau_transport x b y hy.1 hy.2 h)) (ae_iff.mp hb)
    change 0.98 ≤ ν.real T at h
    rw [measureReal_def,zero] at h
    norm_num at h
  simpa [ae_iff] using res
#print axioms plateau
end SymHolder
