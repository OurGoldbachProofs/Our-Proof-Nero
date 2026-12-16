import Q484.Signed.CMFrobenius
import Q484.Signed.CMSignedRegulators
import Q484.Signed.Frobenius
import Q484.Signed.CMFiniteBlocks

namespace Q484.Signed
open Q484.Crystal

variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- Lines 3876–3935. The signed quantities are considered over the matrix field
for an arbitrary family of finite blocks. -/
theorem cm_signed_of_frobenius {I F : Type*} {ι : I → Type*}
    [Field F] [Algebra F L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (J P Q T : M₂) {a b : L} (hab : a ≠ b)
    (act : J * !![a,0;0,b] = !![a,0;0,b] * J ∨ J * !![a,0;0,b] = !![b,0;0,a] * J)
    (htr : J.trace ∈ (⊥ : IntermediateField F L))
    (hd : J.det ∈ (⊥ : IntermediateField F L)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (ht : T = Q * J * P)
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (marks : ∀ s : Finset I, AlgebraicIndependent F
      (fun z : Σ i : ↥s, ι i.val ⊕ Sym2 (ι i.val) =>
        Sum.elim (q z.1.val) (H z.1.val) z.2))
    (l m A B u v w z : I → matrixField F T)
    (hl : ∀ i, l i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hw : ∀ i, w i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (hdet : ∀ i, u i * z i - v i * w i ≠ 0) :
    let y := fun j : I × Bool =>
      let i := j.1
      let c := if j.2 then signedSlope (A i) (B i) (w i) (z i)
        else signedSlope (A i) (B i) (u i) (v i)
      ((l i : L) • ((Matrix.of fun a b => H i s(a,b)) +
        (c : L) • Matrix.vecMulVec (q i) (q i))).det / (m i : L) ^ 2
    (∃ r : Option (I × Bool), AlgebraicIndependent (matrixField F T)
      (fun j : {j : I × Bool // some j ≠ r} => y j.val)) ∧
    Set.Subsingleton {j | y j = 0} := by
  intro y
  have hk := cm_frobenius_trdeg F J P Q T hab act htr hd hne hp hq ht
  have hx := cm_finite_blocks (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2) marks
  obtain ⟨r,hr⟩ := cm_signed_regulators q H hx hk l m
    (fun i => signedSlope (A i) (B i) (u i) (v i))
    (fun i => signedSlope (A i) (B i) (w i) (z i)) hl hm
    (fun i => signedSlope_ne _ _ _ _ _ _ (hu i) (hw i) (hB i) (hdet i))
  refine ⟨⟨r,hr⟩, ?_⟩
  have hz (j : I × Bool) (hj : y j = 0) : some j = r := by
    by_contra hn
    have hh : Transcendental (matrixField F T) (y j) := hr.transcendental ⟨j,hn⟩
    rw [hj] at hh
    exact hh isAlgebraic_zero
  intro i hi j hj
  exact Option.some.inj ((hz i hi).trans (hz j hj).symm)

end Q484.Signed
