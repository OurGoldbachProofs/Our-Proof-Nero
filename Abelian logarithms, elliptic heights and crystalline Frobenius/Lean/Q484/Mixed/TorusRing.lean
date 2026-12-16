import Mathlib

namespace Q484.Mixed
open MvPolynomial
noncomputable section

variable (K ι : Type) [Field K]

def torusRelations : Ideal (MvPolynomial (ι × Bool) K) :=
  Ideal.span (Set.range fun i : ι =>
    X (i, true) * X (i, false) - (1 : MvPolynomial (ι × Bool) K))

abbrev torusRing := MvPolynomial (ι × Bool) K ⧸ torusRelations K ι

variable {K ι} {L : Type} [CommRing L] [Algebra K L]

def torusPoint (x : ι → Lˣ) : torusRing K ι →ₐ[K] L :=
  Ideal.Quotient.liftₐ (torusRelations K ι)
    (aeval (R := K) (fun p : ι × Bool =>
      if p.2 then (x p.1 : L) else (↑(x p.1)⁻¹ : L))) (by
        change torusRelations K ι ≤ RingHom.ker
          (aeval (R := K) (fun p : ι × Bool =>
            if p.2 then (x p.1 : L) else (↑(x p.1)⁻¹ : L))).toRingHom
        unfold torusRelations
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply RingHom.mem_ker.mpr
        simp)

def torusVariable (p : ι × Bool) : torusRing K ι :=
  Ideal.Quotient.mk (torusRelations K ι) (X p)

theorem torusVariable_mul (i : ι) :
    torusVariable (K := K) (i,true) * torusVariable (i,false) = 1 := by
  apply sub_eq_zero.mp
  unfold torusVariable
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (torusRelations K ι)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

def torusCoordinates (f : torusRing K ι →ₐ[K] L) (i : ι) : Lˣ :=
  ⟨f (torusVariable (i,true)), f (torusVariable (i,false)),
    by rw [← map_mul, torusVariable_mul, map_one],
    by rw [mul_comm, ← map_mul, torusVariable_mul, map_one]⟩

theorem torusPoint_var (x : ι → Lˣ) (p : ι × Bool) :
    torusPoint (K := K) x (torusVariable p) =
      if p.2 then (x p.1 : L) else (↑(x p.1)⁻¹ : L) := by
  exact aeval_X (R := K) (fun q : ι × Bool =>
    if q.2 then (x q.1 : L) else (↑(x q.1)⁻¹ : L)) p

/-- The affine coordinate algebra represents the split torus on all K-algebras. -/
def torusRepresentable : (ι → Lˣ) ≃ (torusRing K ι →ₐ[K] L) where
  toFun := torusPoint
  invFun := torusCoordinates
  left_inv x := by
    funext i
    apply Units.ext
    exact torusPoint_var (K := K) x (i, true)
  right_inv f := by
    let q := Ideal.Quotient.mkₐ K (torusRelations K ι)
    have h : (torusPoint (torusCoordinates f)).comp q = f.comp q := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, b⟩
      change torusPoint (torusCoordinates f) (torusVariable (K := K) (i,b)) =
        f (torusVariable (i,b))
      rw [torusPoint_var]
      cases b <;> rfl
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun h a

end
end Q484.Mixed
