import Q484.Signed.GenericDet
import Q484.Signed.Rename
import Q484.Signed.CMTranslate
import Q484.Signed.CMChange

namespace Q484.Signed
open MvPolynomial

variable {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

/- §8, lines 3910–3924. Choose a basis B of the ambient space
whose columns indexed by e are a basis of the subspace. Translation
is applied after the congruence substitution on the polynomial ring. -/
noncomputable def restrictedDet (B D : Matrix ι ι K) (h : B * D = 1)
    (h' : D * B = 1) (e : κ ↪ ι) (c : K) : MvPolynomial (ι ⊕ Sym2 ι) K :=
  cmTranslate ι c (cmChange B D h h' (Matrix.det (Matrix.of fun i j : κ =>
    X (Sum.inr s(e i, e j)))))

theorem restrictedDet_irreducible (B D : Matrix ι ι K) (h : B * D = 1)
    (h' : D * B = 1) (e : κ ↪ ι) (c : K) :
    Irreducible (restrictedDet B D h h' e c) := by
  unfold restrictedDet
  rw [cmTranslate_irreducible_iff, MulEquiv.irreducible_iff (cmChange B D h h')]
  let E : Sym2 κ ↪ ι ⊕ Sym2 ι :=
    ⟨fun z => Sum.inr (Sym2.map e z), Sum.inr_injective.comp (Sym2.map.injective e.injective)⟩
  obtain ⟨k⟩ := ‹Nonempty κ›
  let _ : Nonempty (Sym2 κ) := ⟨s(k,k)⟩
  have hr := irreducible_rename_of_embedding E (genericSymmDetIrreducible κ K)
  rw [AlgHom.map_det] at hr
  convert hr using 2

  apply Matrix.ext
  intro i j
  change X (Sum.inr s(e i, e j)) = rename (R := K) E (X s(i,j))
  rw [rename_X]
  rfl

end Q484.Signed



