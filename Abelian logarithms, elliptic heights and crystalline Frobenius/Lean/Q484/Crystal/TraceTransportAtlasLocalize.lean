import Q484.Crystal.TraceTransportPathAtlas
import Q484.Crystal.TraceTransportTruncEval

namespace Q484.Crystal.TracePathAtlas
open Polynomial
noncomputable section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}
  (P : TracePathAtlas R A B I N J)

theorem path_isUnit (i : J) (y : B) (hy : IsUnit (P.f i y)) : IsUnit (P.path i y) := by
  let T := AdjoinRoot (X^N : A[X])
  let q := Ideal.Quotient.mkₐ A (nilradical T)
  have eq : q = (Algebra.ofId A (T ⧸ nilradical T)).comp (P.ev i i) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, P.zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_nilradical.mpr ⟨N, trace_trunc_root_pow A N⟩)
  have hn : IsNilpotent (P.path i y - algebraMap A T (P.f i y)) := by
    apply mem_nilradical.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (P.path i y - algebraMap A T (P.f i y)) = 0
    rw [eq, AlgHom.comp_apply, map_sub, P.target, AlgHom.commutes,
      Algebra.algebraMap_self_apply, sub_self, map_zero]
  have hu := hn.isUnit_add_left_of_commute (hy.map (algebraMap A T)) (Commute.all _ _)
  rwa [add_comm, sub_add_cancel] at hu

variable (C : Type*) [CommRing C] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    (y : B) [IsLocalization.Away y C] (hy : ∀ i, IsUnit (P.f i y))

def localize : TracePathAtlas R A C I N J where
  f i := IsLocalization.Away.liftAlgHom y (hy i)
  path i := IsLocalization.Away.liftAlgHom y (P.path_isUnit i y (hy i))
  ev := P.ev
  mem := P.mem
  zero := P.zero
  target i j := by
    let u : C →ₐ[R] AdjoinRoot (X^N : A[X]) :=
      IsLocalization.Away.liftAlgHom y (P.path_isUnit i y (hy i))
    let v : C →ₐ[R] A := IsLocalization.Away.liftAlgHom y (hy j)
    have e : ((P.ev i j).restrictScalars R).comp u = v := by
      apply IsLocalization.algHom_ext (Submonoid.powers y)
      apply AlgHom.ext
      intro b
      change P.ev i j (u (algebraMap B C b)) = v (algebraMap B C b)
      have hu : u (algebraMap B C b) = P.path i b := by simp [u]
      have hv : v (algebraMap B C b) = P.f j b := by simp [v]
      rw [hu, hv, P.target]
    exact fun x => DFunLike.congr_fun e x
  shift := P.shift
  change i j := by
    apply IsLocalization.algHom_ext (Submonoid.powers y)
    apply AlgHom.ext
    intro b
    have lift (k : J) :
        (IsLocalization.Away.liftAlgHom y (P.path_isUnit k y (hy k)) :
          C →ₐ[R] AdjoinRoot (X^N : A[X])) (algebraMap B C b) = P.path k b := by simp
    change P.shift i j ((IsLocalization.Away.liftAlgHom y (P.path_isUnit j y (hy j)) :
      C →ₐ[R] AdjoinRoot (X^N : A[X])) (algebraMap B C b)) =
      (IsLocalization.Away.liftAlgHom y (P.path_isUnit i y (hy i)) :
        C →ₐ[R] AdjoinRoot (X^N : A[X])) (algebraMap B C b)
    rw [lift j, lift i]
    exact DFunLike.congr_fun (P.change i j) b
  coord := P.coord

@[simp] theorem localize_f (i : J) (b : B) :
    (P.localize C y hy).f i (algebraMap B C b) = P.f i b := by simp [localize]

@[simp] theorem localize_path (i : J) (b : B) :
    (P.localize C y hy).path i (algebraMap B C b) = P.path i b := by simp [localize]

end
end Q484.Crystal.TracePathAtlas
