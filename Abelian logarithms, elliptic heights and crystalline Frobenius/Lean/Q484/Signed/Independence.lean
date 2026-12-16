import Mathlib

namespace Q484.Signed

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {a b : L}

/-- §8, lines 3506–3519. Both slopes and the common normalization belong
to the coefficient field. The inverse substitution recovers the original pair. -/
theorem signed_independent {c d t : K}
    (hi : AlgebraicIndependent K (fun s : Bool => if s then b else a))
    (hcd : c ≠ d) (ht : t ≠ 0) :
    AlgebraicIndependent K (fun s : Bool =>
      if s then algebraMap K L t * (a + algebraMap K L d * b)
      else algebraMap K L t * (a + algebraMap K L c * b)) := by
  let f : Bool → MvPolynomial Bool K := fun s =>
    C t * (X false + C (if s then d else c) * X true)
  let z : Bool → L := fun s => if s then
    (b - a) / (algebraMap K L d - algebraMap K L c) / algebraMap K L t
    else (a - algebraMap K L c * (b - a) / (algebraMap K L d - algebraMap K L c)) /
      algebraMap K L t
  have ht' : algebraMap K L t ≠ 0 := by simpa using ht
  have hd' : algebraMap K L d - algebraMap K L c ≠ 0 :=
    sub_ne_zero.mpr (fun h => hcd ((algebraMap K L).injective h.symm))
  have hf : AlgebraicIndependent K f := by
    apply AlgebraicIndependent.of_aeval (x := z)
    have he : (fun s => aeval z (f s)) = (fun s : Bool => if s then b else a) := by
      funext s
      cases s <;> simp [f, z] <;> field_simp <;> ring
    rw [he]
    exact hi
  have he : (fun s => aeval (fun i : Bool => if i then b else a) (f s)) =
      (fun s : Bool => if s then algebraMap K L t * (a + algebraMap K L d * b)
        else algebraMap K L t * (a + algebraMap K L c * b)) := by
    funext s
    cases s <;> simp [f]
  rw [← he]
  exact hi.aeval_of_algebraicIndependent hf

/-- §8, lines 3592–3600. Adjoining the denominator coordinate leaves
the numerator coordinate transcendental. -/
theorem weighted_ratio_transcendental {u v : K}
    (hi : AlgebraicIndependent K (fun s : Bool => if s then b else a))
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Transcendental K (algebraMap K L u * a / (algebraMap K L v * b)) := by
  have ha : Transcendental (Algebra.adjoin K ({b} : Set L)) a := by
    have h := hi.transcendental_adjoin (s := {true}) (i := false) (by simp)
    rw [Set.image_singleton] at h
    exact h
  have hb : b ≠ 0 := by
    intro h
    apply hi.transcendental true
    simpa [h] using (isAlgebraic_algebraMap (A := L) (0 : K))
  have hu' : algebraMap K L u ≠ 0 := by simpa using hu
  have hv' : algebraMap K L v ≠ 0 := by simpa using hv
  let S := Algebra.adjoin K ({b} : Set L)
  have hmem : algebraMap K L (v / u) * b ∈ S :=
    S.mul_mem (S.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_singleton b))
  have hm : IsAlgebraic S (algebraMap K L (v / u) * b) :=
    isAlgebraic_algebraMap (⟨_, hmem⟩ : S)
  intro h
  apply ha
  have he : algebraMap K L u * a / (algebraMap K L v * b) *
      (algebraMap K L (v / u) * b) = a := by
    rw [map_div₀]
    field_simp
  have hh := (h.extendScalars (algebraMap K S).injective).mul hm
  rwa [he] at hh

end Q484.Signed
