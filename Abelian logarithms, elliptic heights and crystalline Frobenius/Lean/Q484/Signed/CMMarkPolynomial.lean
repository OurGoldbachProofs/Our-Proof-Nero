import Q484.Local.WeightedLetterIdentity
import Q484.Signed.CMMarkConvolution

namespace Q484.Signed
open Q484.Local Q484.Readout MvPolynomial
open scoped Classical

variable {F V : Type} [Field F] {d : ℕ}

noncomputable def cmLetterList (m : V →₀ ℕ) : List V :=
  m.support.toList.flatMap (fun i => List.replicate (m i) i)

theorem cmLetterList_length (q : MvPolynomial V F) (m : V →₀ ℕ) (hm : m ∈ q.support) :
    (cmLetterList m).length ≤ q.totalDegree := by
  have len (l : List V) :
      (l.flatMap (fun i => List.replicate (m i) i)).length = (l.map (fun i => m i)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        ih, List.map_cons, List.sum_cons]
  rw [cmLetterList, len, Finset.sum_map_toList]
  exact le_totalDegree hm

variable (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S)

include hS in
private theorem cmJetMatrix_power (a : (Fin d → ℕ) → F) (n : ℕ) :
    cmJetMatrix S (letterPower a n) = (cmJetMatrix S a)^n := by
  induction n with
  | zero => rw [letterPower, cmJetMatrix_one, pow_zero]
  | succ n ih => rw [letterPower, cmJetMatrix_mul S hS, ih, pow_succ]

include hS in
private theorem cmJetMatrix_product (a : V → (Fin d → ℕ) → F) (m : V →₀ ℕ) (l : List V) :
    cmJetMatrix S (letterProduct a m l) =
      ((l.flatMap (fun i => List.replicate (m i) i)).map (fun i => cmJetMatrix S (a i))).prod := by
  induction l with
  | nil => rw [letterProduct, cmJetMatrix_one] <;> rfl
  | cons i l ih =>
    rw [letterProduct, cmJetMatrix_mul S hS, cmJetMatrix_power S hS, ih,
      List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]

include hS in
theorem cmJetMatrix_letterCoeff (q : MvPolynomial V F) (a : V → (Fin d → ℕ) → F) :
    cmJetMatrix S (letterCoeff q a) =
      ∑ m ∈ q.support, q.coeff m • ((cmLetterList m).map (fun i => cmJetMatrix S (a i))).prod := by
  let T : ((Fin d → ℕ) → F) →+ Matrix (↥S) (↥S) F :=
    { toFun := cmJetMatrix S
      map_zero' := cmJetMatrix_zero (K := F) S
      map_add' := cmJetMatrix_add S }
  have e : letterCoeff q a = ∑ m ∈ q.support, q.coeff m • letterProduct a m m.support.toList := by
    funext k
    simp only [letterCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change T (letterCoeff q a) = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  change cmJetMatrix S (q.coeff m • letterProduct a m m.support.toList) = _
  rw [cmJetMatrix_smul, cmJetMatrix_product S hS] <;> rfl

end Q484.Signed
