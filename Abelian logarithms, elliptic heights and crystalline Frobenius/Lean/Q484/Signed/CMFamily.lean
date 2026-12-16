import Mathlib

namespace Q484.Signed

open MvPolynomial

/-- Lines 3904–3909. The finite deficit bound is given in independent
subfamily form. A first relation restricts the possible deletions to its
support. One further relation per candidate rules out all of them at once. -/
theorem cmFamily {ι K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : ι × Bool → L)
    (h : ∀ b : Finset ι, ∃ d : Option (ι × Bool),
      AlgebraicIndependent K
        (fun i : {i : ι × Bool // i.1 ∈ b ∧ some i ≠ d} => x i.val)) :
    ∃ d : Option (ι × Bool), AlgebraicIndependent K
      (fun i : {i : ι × Bool // some i ≠ d} => x i.val) := by
  classical
  by_contra hn
  have bad : ∀ d : Option (ι × Bool), ∃ p : MvPolynomial (ι × Bool) K,
      (∀ i ∈ p.vars, some i ≠ d) ∧ aeval x p = 0 ∧ p ≠ 0 := by
    intro d
    by_contra hbad
    apply hn
    refine ⟨d, (algebraicIndependent_comp_subtype
      (x := x) (s := {i | some i ≠ d})).mpr ?_⟩
    intro p hp hz
    by_contra hne
    exact hbad ⟨p, fun _ hi => (mem_supported.mp hp) hi, hz, hne⟩
  choose p hp using bad
  let indices := (p none).vars ∪
    (p none).vars.biUnion (fun i => (p (some i)).vars)
  obtain ⟨d, hd⟩ := h (indices.image Prod.fst)
  have mustHit (e : Option (ι × Bool)) (he : (p e).vars ⊆ indices) :
      ∃ i ∈ (p e).vars, some i = d := by
    by_contra hmiss
    apply (hp e).2.2
    refine (algebraicIndependent_comp_subtype (x := x)
      (s := {i | i.1 ∈ indices.image Prod.fst ∧ some i ≠ d})).mp hd
        (p e) (mem_supported.mpr ?_) (hp e).2.1
    intro i hi
    exact ⟨Finset.mem_image_of_mem _ (he hi), fun eq => hmiss ⟨i, hi, eq⟩⟩
  obtain ⟨i, hi, rfl⟩ := mustHit none (fun _ hj => Finset.mem_union_left _ hj)
  obtain ⟨j, hj, hji⟩ := mustHit (some i) (fun _ hk =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩))
  exact (hp (some i)).1 j hj hji

end Q484.Signed
