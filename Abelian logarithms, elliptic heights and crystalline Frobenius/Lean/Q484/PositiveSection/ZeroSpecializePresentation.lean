import Q484.PositiveSection.ZeroSpecializeSum
import Q484.PositiveSection.ZeroSpecialize
import Q484.PositiveSection.ZeroDiscArch

namespace Q484.PositiveSection
open MvPolynomial NumberField Q484.Local
open scoped Classical
set_option maxHeartbeats 2000000

theorem zeroSpecializePresentation {I X U J F : Type} [Field F] [NumberField F] {n : ℕ}
    (jet : U → X → J → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (coord : X → I → F)
    (P : U × J × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) → MvPolynomial I F)
    (d degree : ℕ) (H : ℝ)
    (hd : ∀ t, (P t).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ t a, (P t).coeff a = z) H)
    (ha : ∀ (ψ : F →+* ℂ) t m, ‖ψ ((P t).coeff m)‖ ≤ Real.exp H)
    (he : ∀ x z, (∃ u j m, (jet u x j).coeff m = z) → z = 0 ∨
      ∃ t, eval (coord x) (P t) = z)
    (hdeg : ∀ u x j, (jet u x j).totalDegree ≤ degree) :
    let H' := H + Real.log (((degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n)) : ℕ) : ℝ)
    ∃ R : X × U × J × (Fin n →₀ ℕ) → MvPolynomial I F,
      (∀ t, (R t).totalDegree ≤ d) ∧
      jointEnvelope (K := F) (fun z => ∃ t a, (R t).coeff a = z) H' ∧
      (∀ (ψ : F →+* ℂ) t m, ‖ψ ((R t).coeff m)‖ ≤ Real.exp H') ∧
      ∀ x z, (∃ u j m, (zeroSpecialize (jet u x j)).coeff m = z) →
        z = 0 ∨ ∃ t, eval (coord x) (R t) = z := by
  intro H'
  let T := X × U × J × (Fin n →₀ ℕ)
  let M := (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ
  let f := fun t : T => jet t.2.1 t.1 t.2.2.1
  let S := fun t : T => (f t).support.filter (fun m => zeroSpecializeKeep m t.2.2.2)
  have hh (t : T) (m : M) : ∃ a, m ∈ S t → eval (coord t.1) (P a) = (f t).coeff m := by
    by_cases hm : m ∈ S t
    · have hn := mem_support_iff.mp (Finset.mem_filter.mp hm).1
      obtain ⟨a,ha'⟩ := (he t.1 _ ⟨t.2.1,t.2.2.1,m,rfl⟩).resolve_left hn
      exact ⟨a,fun _ => ha'⟩
    · exact ⟨(t.2.1,t.2.2.1,m),fun h => (hm h).elim⟩
  choose a ha' using hh
  let L := (degree+1)^Fintype.card (Fin n ⊕ (Fin n × Fin n))
  have hs (t : T) : (S t).card ≤ L :=
    (Finset.card_filter_le _ _).trans (Q484.Tensor.joint_support_card (f t)
      (hdeg t.2.1 t.1 t.2.2.1))
  have hc' : jointEnvelope (K := F) (fun z => ∃ t m k, (P (a t m)).coeff k = z) H := by
    obtain ⟨b,w,hb,hw,hv,hi,cc⟩ := hc
    refine ⟨b,w,hb,hw,?_,?_,cc⟩
    · rintro v _ ⟨t,m,k,rfl⟩
      exact hv v _ ⟨_,k,rfl⟩
    · rintro v _ ⟨t,m,k,rfl⟩
      exact hi v _ ⟨_,k,rfl⟩
  obtain ⟨hd',hc'',ha''⟩ := zeroSpecializeSum (fun t m => P (a t m)) S d L H
    (Nat.one_le_iff_ne_zero.mpr (by unfold L; positivity)) hs
    (fun t m => hd _) hc' (fun ψ t m => ha ψ _)
  refine ⟨fun t => ∑ m ∈ S t, P (a t m),hd',hc'',ha'',?_⟩
  rintro x _ ⟨u,j,k,rfl⟩
  right
  refine ⟨(x,u,j,k),?_⟩
  rw [map_sum,zeroSpecialize_coeff,← Finset.sum_filter]
  exact Finset.sum_congr rfl (fun m hm => ha' (x,u,j,k) m hm)

#print axioms zeroSpecializePresentation
end Q484.PositiveSection
