import Q484.Tensor.ProbeMergedNormal
import Q484.Tensor.ProbeSingleNormal

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

variable (T : ImageTarget)
    (normal : ∀ (R : Type) [Fintype R] [Nontrivial R] (y : R → T.Y),
      Function.Injective y → ∃ (H : OrdinarySystem R) (t : ℝ), 0 ≤ t ∧
      ∀ (I : Type) [Fintype I] (g : I → R) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (y ∘ g) D V = t * (log (H.placed g D V) / log 2))
    (collapse : ∀ (I : Type) [Fintype I] (y : T.Y)
      (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → T.cost I (fun _ => y) D V = 0)

include normal collapse in
theorem probeEveryNormal (seed : Nonempty (OrdinarySystem Bool))
    (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y) :
    ∃ (Q : OrdinarySystem S) (t : ℝ), 0 ≤ t ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost S x D V = t * (log (Q.value D V) / log 2)) ∧
      ∀ (I : Type) [Fintype I] (g : I → S) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (x ∘ g) D V = t * (log (Q.placed g D V) / log 2) := by
  by_cases h : (Set.range x).Subsingleton
  · obtain ⟨B⟩ := seed
    exact probeSingleNormalExists (T := T) collapse (probeOrdinarySupply B S) x h
  · letI : Fintype ↥(Set.range x) := (Set.finite_range x).fintype
    haveI : Nontrivial ↥(Set.range x) := by
      by_contra hn
      haveI : Subsingleton ↥(Set.range x) := not_nontrivial_iff_subsingleton.mp hn
      apply h
      intro a ha b hb
      exact congrArg Subtype.val (Subsingleton.elim (⟨a,ha⟩ : ↥(Set.range x)) ⟨b,hb⟩)
    obtain ⟨H,t,ht,placed⟩ := normal ↥(Set.range x) Subtype.val Subtype.val_injective
    exact probeRangeNormal T x H t ht placed

include normal collapse in
theorem probeEveryNormalNontrivial [Nontrivial T.Y]
    (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y) :
    ∃ Q t, ProbeTargetNormal (T := T) x Q t := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne T.Y
  have hinj : Function.Injective (fun i : Bool => if i then b else a) := by
    intro i j
    cases i <;> cases j <;> simp [hab,hab.symm]
  obtain ⟨B,_,_⟩ := normal Bool _ hinj
  exact probeEveryNormal T normal collapse ⟨B⟩ S x

end Q484.Tensor
